//! Runs a language: interprets its functions on one stack, compiles what is hot, goes over to machine code, and puts the frames back where that leaves.

use core::cell::{Cell, RefCell, UnsafeCell};
use core::mem::offset_of;
use std::collections::BTreeMap;
use std::sync::Arc;

use functable::{Executor, Scope, SingleThreadExecutor};

use crate::build::Here;
use crate::code::Code;
use crate::expand::Cursor;
use crate::graph::{Graph, Language, Slot};
use crate::inbox::Inbox;
use crate::lower::{Context, Host};
use crate::native::{Backend, Compiled};
use crate::op::{Access, Compare, Convert, Memory, Op, Rep, V};
use crate::source::Source;
use crate::stack::{Kind, Layout, Stack};

/// Why an interpreter gives the control back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event<T, A> {
    /// Calls this function with what is in [`Running::args`]; the result goes to the register. The frame is at the call.
    Call(u32, usize),
    /// Returns what is in the register.
    Return(usize),
    /// Ends, unless something catches it. The frame is at what did it.
    Trap(T),
    /// [`Running::back`] said so; the frame is where the jump goes.
    Back,
    /// What machine code may have taken for granted holds no more. The frame is after what did it.
    Broken(A),
}

type Assumption<I> = <<I as Interpreter>::Language as Language>::Assumption;

/// Where what was thrown is caught.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Caught {
    pub pc: u32,
    pub register: usize,
    pub word: u64,
}

/// The frame an interpreter runs.
#[derive(Debug)]
pub struct Running<'e> {
    pub func: u32,
    pub pc: u32,
    pub registers: &'e mut [u64],
    /// The arguments of a call.
    pub args: &'e mut Vec<u64>,
    fuel: i64,
    /// The fuel at which the engine is to be asked.
    floor: i64,
}

impl Running<'_> {
    /// Takes the price of a jump to the same or an earlier instruction. Whether to go on: else the interpreter gives back [`Event::Back`].
    #[inline]
    pub fn back(&mut self) -> bool {
        self.fuel -= 1;
        self.fuel > self.floor
    }
}

/// How a language runs. Functions have numbers.
pub trait Interpreter: Sized {
    type Language: Language<Func = u32>;
    type Layout: Layout;
    /// Why a run ends without a result.
    type Trap: Clone;
    type Source<'s>: Source<Language = Self::Language>
    where
        Self: 's;

    /// How many functions there are.
    fn functions(&self) -> usize;

    /// How many arguments the function takes.
    fn arguments(&self, f: u32) -> usize;

    fn layout(&self, f: u32) -> Self::Layout;

    /// The function as a graph is built from it; `link` makes its calls.
    fn source(&self, f: u32, link: Link) -> Self::Source<'_>;

    /// What stands for a node of the language in the graph ([`Graph::expand`]).
    fn expand(&self, node: &<Self::Language as Language>::Node, cursor: &mut Cursor<'_, Self::Language>) -> Option<V>;

    /// Runs a frame until something is for the engine to do.
    fn run(&self, frame: &mut Running<'_>) -> Event<Self::Trap, Assumption<Self>>;

    /// Machine code has gone back at the instruction `pc` of `f` as often as [`Policy::patience`] says. What it had taken for granted there, when a graph
    /// built from now on does without: code that did is thrown away.
    fn left(&self, _f: u32, _pc: u32) -> Option<Assumption<Self>> {
        None
    }

    /// Whether, and where, the function catches what comes from its instruction `pc`.
    fn catch(&self, f: u32, pc: u32, trap: &Self::Trap) -> Option<Caught>;

    /// Makes an object machine code did without.
    fn make(&self, object: &<Self::Language as Language>::Object, _fields: &[u64]) -> u64 {
        unreachable!("{object:?} is not made")
    }

    /// Does a store machine code put off.
    fn write(&self, _address: u64, offset: i32, _word: u64) {
        unreachable!("nothing is written at {offset}")
    }

    /// Whether the function may be run from outside with these words.
    fn accepts(&self, f: u32, args: &[u64]) -> bool {
        args.len() == self.arguments(f)
    }

    fn out_of_fuel(&self) -> Self::Trap;

    fn too_deep(&self) -> Self::Trap;
}

/// When functions are compiled.
pub trait Policy {
    /// How often a function is entered or jumps back in the interpreter before it is; `None` for never by itself.
    fn heat(&self) -> Option<u32>;

    /// How often machine code goes back at one place before that was no exception ([`Interpreter::left`]).
    fn patience(&self) -> Option<u32> {
        None
    }
}

/// Where machine code is made while the interpreter goes on: a [`Scope`] of an executor with threads.
pub trait Background<'s> {
    /// Has the task run, now or later, on any thread.
    fn run(&'s self, task: Box<dyn FnOnce() + Send + 's>);
}

impl<'s> Background<'s> for Scope<'s, '_> {
    fn run(&'s self, task: Box<dyn FnOnce() + Send + 's>) {
        self.execute(task, None);
    }
}

/// Only what [`Engine::compile`] is asked for.
#[derive(Clone, Copy, Debug)]
pub struct Never;

impl Policy for Never {
    fn heat(&self) -> Option<u32> {
        None
    }
}

/// After so many, and again when it goes back too often.
#[derive(Clone, Copy, Debug)]
pub struct After(pub u32);

impl Policy for After {
    fn heat(&self) -> Option<u32> {
        Some(self.0)
    }

    fn patience(&self) -> Option<u32> {
        Some(16)
    }
}

/// What machine code finds at its first parameter.
#[repr(C)]
struct Shared {
    cx: Context,
    /// Not 0 when machine code is not to go on after a call: what it called has trapped, or it is outdated.
    leave: u64,
    /// The functions that run.
    depth: u64,
    engine: *const (),
}

/// Calls between functions in machine code: words by way of the context.
#[derive(Clone, Copy, Debug)]
pub struct Link {
    /// Of `native_fn!(fn(*mut Shared, function, level) -> word)`.
    call: usize,
}

impl Link {
    fn field(offset: usize) -> i32 {
        i32::try_from(offset).expect("a small struct")
    }

    /// Where the `i`-th argument is given, or the `i`-th register where a loop is entered.
    fn value(i: usize) -> Result<i32, String> {
        if i < <Context>::VALUES { Ok(Self::field(offset_of!(Context, values) + 8 * i)) } else { Err("too many registers to enter with".into()) }
    }

    /// The `i`-th word a function or loop is entered with, as a value of type `rep`.
    pub fn given<S: Source>(self, h: &mut Here<'_, S>, i: usize, rep: Rep) -> Result<V, String> {
        let cx = h.push(Op::Param(0), Rep::I64);
        let word = h.push(Op::Load(Access::WORD, cx, Self::value(i)?), Rep::I64);
        Ok(if rep == Rep::I64 { word } else { h.push(Op::Convert(Convert::Bits, word), rep) })
    }

    /// Calls the function `f`; its result, of type `rep`, for the register `ret`, which is not set yet. The arguments are real. The code goes back after it
    /// when it traps, or when something this code relies on holds no more.
    pub fn call<S: Source>(self, h: &mut Here<'_, S>, f: u32, args: &[V], ret: usize, rep: Rep) -> Result<V, String> {
        h.flush()?;
        let after = h.state_called(ret);
        let cx = h.push(Op::Param(0), Rep::I64);
        for (i, &a) in args.iter().enumerate() {
            let word = if h.graph().inst(a).rep == Rep::I64 { a } else { h.push(Op::Convert(Convert::Bits, a), Rep::I64) };
            h.push(Op::Store(Access::WORD, cx, Self::value(i)?, word), Rep::None);
        }
        let [code, f, level] = [self.call as u64, f.into(), h.level().into()].map(|x| h.push(Op::Bits(x), Rep::I64));
        let x = h.push(Op::Call(code, vec![cx, f, level], Memory::ALL), rep);
        let leave = h.push(Op::Load(Access::WORD, cx, Self::field(offset_of!(Shared, leave))), Rep::I64);
        let none = h.push(Op::Bits(0), Rep::I64);
        let fine = h.push(Op::Compare(Compare::Eq, leave, none), Rep::Bool);
        h.push(Op::Check(fine, true, after), Rep::None);
        Ok(x)
    }

    /// Goes back when there is no room for one more function: before a call that is gone into.
    pub fn room<S: Source>(self, h: &mut Here<'_, S>) {
        let fs = h.state();
        let cx = h.push(Op::Param(0), Rep::I64);
        let depth = h.push(Op::Load(Access::WORD, cx, Self::field(offset_of!(Shared, depth))), Rep::I64);
        let last = h.push(Op::Bits(MAX_DEPTH - u64::from(h.level())), Rep::I64);
        let fits = h.push(Op::Compare(Compare::LtU, depth, last), Rep::Bool);
        h.push(Op::Check(fits, true, fs), Rep::None);
    }
}

/// More functions running at a time are too deep.
const MAX_DEPTH: u64 = 1000;

/// The code of a frame: a function by its number, and its layout.
struct Activation<L> {
    f: u32,
    layout: L,
}

impl<L: Layout> Layout for Activation<L> {
    fn registers(&self) -> usize {
        self.layout.registers()
    }

    fn blank(&self) -> u64 {
        self.layout.blank()
    }

    fn kind(&self, pc: u32, register: usize) -> Kind {
        self.layout.kind(pc, register)
    }
}

/// The number of its first exit: names machine code, and is never used again.
type Number = u64;

/// Machine code to enter.
#[derive(Clone, Copy)]
struct Entry {
    run: native_fn!(fn(*mut Shared) -> u64),
    number: Number,
}

/// Machine code on its way: of the function `f`, entered at `pc`.
struct Job<L: Language> {
    f: u32,
    pc: u32,
    graph: Graph<L>,
    host: Host,
    code: Result<Compiled, String>,
}

impl<L: Language> Job<L> {
    fn work(&mut self, backend: &Backend) {
        self.code = backend.compile(&self.graph, &format!("f{}@{}", self.f, self.pc), 1, &self.host);
    }
}

/// Machine code that may run.
struct Made<L: Language> {
    f: u32,
    /// It knows the frames to go back to.
    graph: Graph<L>,
    /// By exit: how often it has left there.
    left: BTreeMap<u64, u32>,
}

/// What the engine has of a function.
#[derive(Default)]
struct Unit {
    /// How often it was entered or jumped back in the interpreter.
    heat: u32,
    /// By instruction: 0 where it is entered, else where a loop comes round.
    places: BTreeMap<u32, Place>,
}

/// What there is of the machine code to enter somewhere.
#[derive(Clone, Copy)]
enum Place {
    Ready(Entry),
    /// It is being made.
    Waits,
    /// It could not be made.
    Refused,
}

impl Unit {
    fn entry(&self, pc: u32) -> Option<Entry> {
        if let Some(Place::Ready(entry)) = self.places.get(&pc) { Some(*entry) } else { None }
    }
}

/// So much fuel goes by before a loop asks again whether its machine code is there.
const ASK: i64 = 1000;

/// Runs the functions of `I`.
///
/// A run ends the same way, with the same fuel left, whatever of it is compiled, and when.
pub struct Engine<'b, I: Interpreter, P> {
    interpreter: I,
    backend: &'b Backend,
    policy: P,
    background: Option<&'b dyn Background<'b>>,
    done: Arc<Inbox<Job<I::Language>>>,
    /// Machine code reads and writes it as well, so it stays where it is.
    shared: Box<UnsafeCell<Shared>>,
    stack: RefCell<Stack<Activation<I::Layout>>>,
    /// The arguments of a call on their way.
    args: Cell<Vec<u64>>,
    units: RefCell<Vec<Unit>>,
    code: RefCell<Code>,
    /// The number for the next machine code.
    next: Cell<Number>,
    made: RefCell<BTreeMap<Number, Made<I::Language>>>,
    /// The machine code, also what is on its way, that is right only as long as something holds.
    relying: RefCell<BTreeMap<Assumption<I>, Vec<Number>>>,
    /// The machine code that has not returned yet, the innermost last, and whether it is outdated.
    running: RefCell<Vec<(Number, bool)>>,
    /// Why `Shared::leave` is not 0: the trap, or else what the call has given.
    trap: Cell<Option<I::Trap>>,
    result: Cell<u64>,
    exits: Cell<u64>,
}

/// A trap on its way up, from the instruction of the running frame it is.
type Raised<T> = (T, u32);

impl<'b, I: Interpreter, P: Policy> Engine<'b, I, P>
where
    I::Language: 'b,
{
    pub fn new(interpreter: I, backend: &'b Backend, policy: P) -> Result<Self, String> {
        Ok(Self {
            units: RefCell::new((0..interpreter.functions()).map(|_| Unit::default()).collect()),
            interpreter,
            backend,
            policy,
            background: None,
            done: Arc::new(Inbox::new()),
            shared: Box::new(UnsafeCell::new(Shared { cx: Context::new(0), leave: 0, depth: 0, engine: core::ptr::null() })),
            stack: RefCell::new(Stack::new(usize::MAX, usize::MAX)),
            args: Cell::default(),
            code: RefCell::new(Code::new()?),
            next: Cell::new(0),
            made: RefCell::default(),
            relying: RefCell::default(),
            running: RefCell::default(),
            trap: Cell::new(None),
            result: Cell::new(0),
            exits: Cell::new(0),
        })
    }

    /// Has what is hot compiled there from now on; it is interpreted until the machine code is made.
    #[must_use]
    pub fn behind(mut self, background: &'b dyn Background<'b>) -> Self {
        self.background = Some(background);
        self
    }

    pub fn interpreter(&self) -> &I {
        &self.interpreter
    }

    /// How often machine code went back to the interpreter.
    pub fn exits(&self) -> u64 {
        self.exits.get()
    }

    /// The fuel the last run left.
    pub fn fuel(&self) -> i64 {
        self.shared(|s| s.cx.budget)
    }

    /// How many functions and loops there is machine code of.
    pub fn compiled(&self) -> usize {
        self.units.borrow().iter().flat_map(|u| u.places.values()).filter(|p| matches!(p, Place::Ready(_))).count()
    }

    /// Has functions run as machine code: each from its start where its `pc` is 0, else from where a jump back goes to that instruction. An error says what
    /// there is no code for; it is interpreted then. Several are compiled at the same time.
    pub fn compile(&self, exec: &impl Executor, what: &[(u32, u32)]) -> Vec<Result<(), String>> {
        let mut jobs: Vec<_> = what.iter().map(|&(f, pc)| self.job(f, pc)).collect();
        let backend = self.backend;
        exec.scope(|s| {
            for job in jobs.iter_mut().flatten() {
                s.execute(move || job.work(backend), None);
            }
        });
        jobs.into_iter().map(|job| self.install(job?)).collect()
    }

    /// The machine code of `f`, entered at `pc`, that is to be made.
    fn job(&self, f: u32, pc: u32) -> Result<Job<I::Language>, String> {
        let graph = self.graph(f, pc).inspect_err(|_| self.refuse(f, pc))?;
        let number = self.next.get();
        // An instruction leaves at one place
        self.next.set(number + graph.insts.len() as u64);
        self.relies(&graph, number, true);
        let host = Host { resume: resume::<'b, I, P> as *const () as usize, poll: poll as *const () as usize, first: number, values: <Context>::AT };
        Ok(Job { f, pc, graph, host, code: Err("it was not compiled".into()) })
    }

    /// Has it run from now on, unless it is wrong by now.
    fn install(&self, job: Job<I::Language>) -> Result<(), String> {
        let Job { f, pc, graph, host: Host { first: number, .. }, code } = job;
        let old = self.units.borrow()[f as usize].entry(pc);
        if let Some(old) = old {
            self.outdate(old.number);
        }
        let entry = code.and_then(|code| self.code.borrow_mut().install(code)).inspect_err(|_| {
            self.relies(&graph, number, false);
            self.refuse(f, pc);
        })?;
        self.made.borrow_mut().insert(number, Made { f, graph, left: BTreeMap::new() });
        // SAFETY: that is how it was compiled
        let entry = Entry { run: unsafe { core::mem::transmute::<*const u8, native_fn!(fn(*mut Shared) -> u64)>(entry) }, number };
        self.units.borrow_mut()[f as usize].places.insert(pc, Place::Ready(entry));
        Ok(())
    }

    fn refuse(&self, f: u32, pc: u32) {
        self.units.borrow_mut()[f as usize].places.entry(pc).or_insert(Place::Refused);
    }

    /// Whether the code of this number is there to rely on what its graph does.
    fn relies(&self, g: &Graph<I::Language>, number: Number, yes: bool) {
        let mut relying = self.relying.borrow_mut();
        for a in g.assumed() {
            let numbers = relying.entry(a.clone()).or_default();
            numbers.retain(|&n| n != number);
            numbers.extend(yes.then_some(number));
            if numbers.is_empty() {
                relying.remove(a);
            }
        }
    }

    /// Takes over what was made in the background.
    fn take_over(&self) {
        for job in self.done.empty() {
            let number = job.host.first;
            self.units.borrow_mut()[job.f as usize].places.retain(|&pc, p| pc != job.pc || !matches!(p, Place::Waits));
            // One there is no code for is interpreted; one that relied on what holds no more is asked for again
            if job.graph.assumed().iter().all(|a| self.relying.borrow().get(a).is_some_and(|all| all.contains(&number))) {
                let _ = self.install(job);
            } else {
                self.relies(&job.graph, number, false);
            }
        }
    }

    /// Throws away the machine code that relies on `a`, which holds no more. Code that waits for a call goes back when that returns.
    pub fn invalidate(&self, a: &Assumption<I>) {
        let numbers = self.relying.borrow_mut().remove(a).unwrap_or_default();
        for number in numbers {
            self.outdate(number);
        }
    }

    /// Nothing enters the code any more, when it is made already.
    fn outdate(&self, number: Number) {
        let Some(f) = self.made.borrow().get(&number).map(|made| made.f) else { return };
        self.units.borrow_mut()[f as usize].places.retain(|_, p| !matches!(p, Place::Ready(e) if e.number == number));
        let mut runs = false;
        for x in self.running.borrow_mut().iter_mut().filter(|x| x.0 == number) {
            x.1 = true;
            runs = true;
        }
        if !runs {
            self.free(number);
        }
    }

    /// Nothing runs the code any more.
    fn free(&self, number: Number) {
        self.code.borrow_mut().remove(number);
        let made = self.made.borrow_mut().remove(&number).expect("it is there");
        self.relies(&made.graph, number, false);
    }

    fn graph(&self, f: u32, pc: u32) -> Result<Graph<I::Language>, String> {
        let source = self.interpreter.source(f, Link { call: call::<'b, I, P> as *const () as usize });
        if pc as usize >= source.instructions() {
            return Err(format!("there is no instruction {pc}"));
        }
        let mut g = Graph::build(&source, pc)?;
        g.verify().map_err(|e| format!("not a graph: {e:?}\n{}", g.dump()))?;
        g.optimize();
        g.expand(|n, cursor| self.interpreter.expand(n, cursor));
        Ok(g)
    }

    /// Runs the function `f`. Entering a function, jumping to the same or an earlier instruction, and catching take 1 of the fuel; the run ends when none is
    /// left.
    pub fn run(&mut self, f: u32, args: &[u64], fuel: i64) -> Result<u64, I::Trap> {
        assert!(self.interpreter.accepts(f, args), "function {f} does not take {args:x?}");
        let this = core::ptr::from_ref(self).cast();
        self.shared(|s| (s.cx.budget, s.leave, s.depth, s.engine) = (fuel, 0, 0, this));
        self.invoke(f, args)
    }

    /// Machine code never runs while `f` does.
    fn shared<T>(&self, f: impl FnOnce(&mut Shared) -> T) -> T {
        // SAFETY: every use is in such an `f`, and none is in another
        f(unsafe { &mut *self.shared.get() })
    }

    fn charge(&self) -> Result<(), I::Trap> {
        self.shared(|s| {
            s.cx.budget -= 1;
            if s.cx.budget > 0 { Ok(()) } else { Err(self.interpreter.out_of_fuel()) }
        })
    }

    fn deeper(&self) -> Result<(), I::Trap> {
        self.shared(|s| {
            if s.depth >= MAX_DEPTH {
                return Err(self.interpreter.too_deep());
            }
            s.depth += 1;
            Ok(())
        })
    }

    fn back_up(&self) {
        self.shared(|s| s.depth -= 1);
    }

    fn frame_of(&self, f: u32) -> Activation<I::Layout> {
        Activation { f, layout: self.interpreter.layout(f) }
    }

    /// The machine code of a function that is entered or, with a `pc` that is not 0, comes back to an instruction; it is compiled when it is time.
    fn hot(&self, f: u32, pc: u32) -> Option<Entry> {
        if self.background.is_some() {
            self.take_over();
        }
        {
            let unit = &mut self.units.borrow_mut()[f as usize];
            if let Some(entry) = unit.entry(pc) {
                return Some(entry);
            }
            unit.heat = unit.heat.saturating_add(u32::from(pc == 0));
            if self.policy.heat().is_none_or(|n| unit.heat < n) || unit.places.contains_key(&pc) {
                return None;
            }
        }
        if let Some(background) = self.background {
            let mut job = self.job(f, pc).ok()?;
            self.units.borrow_mut()[f as usize].places.insert(pc, Place::Waits);
            let (backend, done) = (self.backend, Arc::clone(&self.done));
            background.run(Box::new(move || {
                job.work(backend);
                done.put(job);
            }));
            self.take_over();
        } else {
            self.compile(&SingleThreadExecutor, &[(f, pc)]);
        }
        self.units.borrow()[f as usize].entry(pc)
    }

    /// Goes one function deeper, and has machine code run it if there is some: its result then.
    fn ready(&self, f: u32, args: &[u64]) -> Result<Option<u64>, I::Trap> {
        self.deeper()?;
        let Some(entry) = self.hot(f, 0) else { return Ok(None) };
        let x = self.native(entry, args);
        self.back_up();
        x.map(Some)
    }

    /// Calls a function from outside or from machine code.
    fn invoke(&self, f: u32, args: &[u64]) -> Result<u64, I::Trap> {
        if let Some(x) = self.ready(f, args)? {
            return Ok(x);
        }
        let mut stack = self.stack.borrow_mut();
        let level = stack.depth();
        stack.enter(self.frame_of(f), args).expect("a stack without bounds");
        drop(stack);
        self.interpret(level, self.charge().err().map(|t| (t, 0)))
    }

    /// Runs machine code to the end of its function.
    fn native(&self, entry: Entry, values: &[u64]) -> Result<u64, I::Trap> {
        // Compiled code that reads one past them is refused
        self.shared(|s| s.cx.values.iter_mut().zip(values).for_each(|(to, x)| *to = *x));
        self.running.borrow_mut().push((entry.number, false));
        let x = (entry.run)(self.shared.get());
        let (number, outdated) = self.running.borrow_mut().pop().expect("what ran");
        if outdated && self.running.borrow().iter().all(|x| x.0 != number) {
            self.free(number);
        }
        self.trapped().map_or(Ok(x), Err)
    }

    /// The trap of the call that machine code or `native` waited for.
    fn trapped(&self) -> Option<I::Trap> {
        self.shared(|s| s.leave = 0);
        self.trap.take()
    }

    /// Runs the frames above `level` until the lowest of them returns.
    fn interpret(&self, level: usize, mut raised: Option<Raised<I::Trap>>) -> Result<u64, I::Trap> {
        loop {
            if let Some((trap, at)) = raised.take() {
                self.catch(level, trap, at)?;
            }
            let mut stack = self.stack.borrow_mut();
            let frame = stack.frame().expect("a frame runs");
            let (f, pc) = (frame.func.f, frame.pc);
            let fuel = self.shared(|s| s.cx.budget);
            let floor = self.floor(f, fuel);
            let mut args = self.args.take();
            args.clear();
            let mut running = Running { func: f, pc, registers: stack.registers(), args: &mut args, fuel, floor };
            let event = self.interpreter.run(&mut running);
            let (pc, left) = (running.pc, running.fuel);
            stack.set_pc(pc);
            self.shared(|s| s.cx.budget = left);
            self.heat(f, fuel - left);
            match event {
                Event::Return(r) => {
                    if let Some(x) = self.leave(&mut stack, level, r) {
                        return Ok(x);
                    }
                }
                Event::Call(g, ret) => {
                    drop(stack);
                    raised = self.call(g, &args, ret, pc).err();
                }
                Event::Trap(t) => raised = Some((t, pc)),
                Event::Broken(a) => self.invalidate(&a),
                Event::Back => {
                    drop(stack);
                    if left <= 0 {
                        raised = Some((self.interpreter.out_of_fuel(), pc));
                    } else if let Some(entry) = (pc != 0).then(|| self.hot(f, pc)).flatten() {
                        match self.replace(entry, level) {
                            Ok(Some(x)) => return Ok(x),
                            Ok(None) => {}
                            Err(t) => raised = Some(self.pass_on(level, t)?),
                        }
                    }
                }
            }
            self.args.set(args);
        }
    }

    /// The fuel at which the frame of `f` that runs with `fuel` has something to ask.
    fn floor(&self, f: u32, fuel: i64) -> i64 {
        let unit = &self.units.borrow()[f as usize];
        let mut ask = 0;
        let mut heat = self.policy.heat();
        for (&pc, place) in &unit.places {
            match place {
                Place::Ready(_) if pc == 0 => {}
                Place::Ready(_) => return fuel,
                Place::Waits => ask = ASK,
                // It is not asked for again and again
                Place::Refused => heat = None,
            }
        }
        heat.map_or(0, |n| fuel - ask.max(n.saturating_sub(unit.heat).into())).max(0)
    }

    fn heat(&self, f: u32, by: i64) {
        let unit = &mut self.units.borrow_mut()[f as usize];
        unit.heat = unit.heat.saturating_add(u32::try_from(by).unwrap_or(u32::MAX));
    }

    /// The running frame, at its instruction `pc`, calls `f`.
    fn call(&self, f: u32, args: &[u64], ret: usize, pc: u32) -> Result<(), Raised<I::Trap>> {
        let done = self.ready(f, args).map_err(|t| (t, pc))?;
        let mut stack = self.stack.borrow_mut();
        stack.set_pc(pc + 1);
        if let Some(x) = done {
            stack.registers()[ret] = x;
            return Ok(());
        }
        stack.call_with(self.frame_of(f), args, ret).expect("a stack without bounds");
        self.charge().map_err(|t| (t, 0))
    }

    /// The running frame goes on as machine code from the head of a loop; the result when it was the lowest above `level`.
    fn replace(&self, entry: Entry, level: usize) -> Result<Option<u64>, I::Trap> {
        let registers = self.stack.borrow_mut().registers().to_vec();
        // Entering it is charged, and the jump there was already
        self.shared(|s| s.cx.budget += 1);
        let x = self.native(entry, &registers)?;
        let mut stack = self.stack.borrow_mut();
        stack.registers()[0] = x;
        Ok(self.leave(&mut stack, level, 0))
    }

    /// The running frame returns what is in register `r`; that, when it was the lowest above `level`.
    fn leave(&self, stack: &mut Stack<Activation<I::Layout>>, level: usize, r: usize) -> Option<u64> {
        let last = stack.depth() == level + 1;
        stack.leave(r, 1);
        self.back_up();
        last.then(|| stack.take(1).next().expect("the result"))
    }

    /// Drops the running frame, through which a trap goes; where it is in the next one, when that is above `level`.
    fn pass_on(&self, level: usize, trap: I::Trap) -> Result<Raised<I::Trap>, I::Trap> {
        let mut stack = self.stack.borrow_mut();
        stack.unwind();
        self.back_up();
        match stack.frame() {
            // It goes on after its call
            Some(f) if stack.depth() > level => Ok((trap, f.pc - 1)),
            _ => Err(trap),
        }
    }

    /// Has the frame above `level` that catches the trap go on where it does.
    fn catch(&self, level: usize, mut trap: I::Trap, mut at: u32) -> Result<(), I::Trap> {
        loop {
            let f = self.stack.borrow().frame().expect("a frame that trapped").func.f;
            if let Some(caught) = self.interpreter.catch(f, at, &trap) {
                match self.charge() {
                    Ok(()) => {
                        let mut stack = self.stack.borrow_mut();
                        stack.registers()[caught.register] = caught.word;
                        stack.set_pc(caught.pc);
                        return Ok(());
                    }
                    Err(t) => trap = t,
                }
            } else {
                (trap, at) = self.pass_on(level, trap)?;
            }
        }
    }

    /// The result of what machine code asked for, as it takes it.
    fn answer(&self, x: Result<u64, I::Trap>) -> u64 {
        x.unwrap_or_else(|t| {
            self.trap.set(Some(t));
            self.shared(|s| s.leave = 1);
            0
        })
    }

    /// Goes on where machine code left.
    fn resume(&self) -> Result<u64, I::Trap> {
        self.exits.set(self.exits.get() + 1);
        let trap = self.trapped();
        let mut stack = self.stack.borrow_mut();
        let level = stack.depth();
        let often = self.shared(|s| {
            let (code, mut made) = (self.code.borrow(), self.made.borrow_mut());
            let left = code.left(&s.cx).expect("an exit of the engine's code");
            let number = self.running.borrow().last().expect("the code that left").0;
            let Made { graph: g, left: counts, .. } = made.get_mut(&number).expect("it is there as long as it runs");
            let state = g.state(left.exit.state);
            s.cx.budget -= i64::from(left.exit.owed);
            // The outermost was counted when the machine code was entered
            s.depth += state.frames.len() as u64 - 1;
            let value = |v: V| left.word(&s.cx, v).expect("a value of the state").0;
            let word = |slot: &Slot, objects: &[u64], blank: u64| match *slot {
                Slot::Value(v) => value(v),
                Slot::Object(i) => objects[i as usize],
                Slot::Dead => blank,
            };
            let mut objects: Vec<u64> = Vec::with_capacity(state.objects.len());
            for o in &state.objects {
                let fields: Vec<u64> = o.fields.iter().map(|x| word(x, &objects, 0)).collect();
                objects.push(self.interpreter.make(&o.kind, &fields));
            }
            for (address, offset, x) in &state.writes {
                self.interpreter.write(value(*address), *offset, word(x, &objects, 0));
            }
            for frame in &state.frames {
                let blank = self.interpreter.layout(frame.func).blank();
                let word = |slot: &Slot| word(slot, &objects, blank);
                let registers: Vec<u64> = frame.slots.iter().map(word).collect();
                let code = self.frame_of(frame.func);
                match frame.ret {
                    None => stack.enter(code, &registers),
                    Some(ret) => stack.call_with(code, &registers, ret as usize),
                }
                .expect("a stack without bounds");
                stack.set_pc(frame.pc);
            }
            if let Some(ret) = state.awaits {
                if trap.is_none() {
                    stack.registers()[ret as usize] = self.result.get();
                }
                return None;
            }
            let count = counts.entry(s.cx.exit).or_default();
            *count += 1;
            let place = g.state(left.exit.was.unwrap_or(left.exit.state)).frames.last()?;
            (s.cx.budget > 0 && self.policy.patience() == Some(*count)).then_some((place.func, place.pc))
        });
        if let Some(a) = often.and_then(|(f, pc)| self.interpreter.left(f, pc)) {
            self.invalidate(&a);
        }
        let pc = stack.frame().expect("a state has a frame").pc;
        drop(stack);
        let raised = match trap {
            // The frame goes on after the call that trapped
            Some(t) => Some((t, pc - 1)),
            None => (self.fuel() <= 0).then(|| (self.interpreter.out_of_fuel(), pc)),
        };
        let x = self.interpret(level, raised);
        // The outermost is counted until its machine code returns
        self.shared(|s| s.depth += 1);
        x
    }
}

/// # Safety
/// `shared` is an engine's of this type, in a run.
unsafe fn engine<'e, 'b: 'e, I: Interpreter + 'e, P: 'e>(shared: *mut Shared) -> &'e Engine<'b, I, P>
where
    I::Language: 'b,
{
    unsafe { &*(*shared).engine.cast() }
}

native_fn! {
    fn resume<'b, I: Interpreter, P: Policy>(shared: *mut Shared) -> u64
    where
        I::Language: 'b,
    {
        let e: &Engine<'b, I, P> = unsafe { engine(shared) };
        e.answer(e.resume())
    }
}

// Only fuel is polled for, and it is spent
native_fn! {
    fn poll(_: *mut Shared) -> u64 {
        1
    }
}

native_fn! {
    fn call<'b, I: Interpreter, P: Policy>(shared: *mut Shared, f: u32, level: u64) -> u64
    where
        I::Language: 'b,
    {
        let e: &Engine<'b, I, P> = unsafe { engine(shared) };
        let n = e.interpreter.arguments(f);
        let args: Vec<u64> = e.shared(|s| {
            s.depth += level;
            s.cx.values[..n].to_vec()
        });
        let x = e.invoke(f, &args);
        e.shared(|s| s.depth -= level);
        if let (Ok(x), Some((_, true))) = (&x, e.running.borrow().last()) {
            e.result.set(*x);
            e.shared(|s| s.leave = 1);
        }
        e.answer(x)
    }
}
