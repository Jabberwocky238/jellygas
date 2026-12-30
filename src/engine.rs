//! Runs a language: interprets its functions on one stack, compiles what is hot, goes over to machine code, and puts the frames back where that leaves.

use core::cell::{Cell, RefCell, UnsafeCell};
use core::mem::offset_of;
use std::collections::{BTreeMap, BTreeSet};

use functable::{Executor, SingleThreadExecutor};

use crate::build::Here;
use crate::code::Code;
use crate::expand::Cursor;
use crate::graph::{Graph, Language, Slot};
use crate::lower::{Context, Host};
use crate::native::Backend;
use crate::op::{Access, Compare, Convert, Op, Rep, V};
use crate::source::Source;
use crate::stack::{Kind, Layout, Stack};

/// Why an interpreter gives the control back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event<T> {
    /// Calls this function with what is in [`Running::args`]; the result goes to the register. The frame is at the call.
    Call(u32, usize),
    /// Returns what is in the register.
    Return(usize),
    /// Ends, unless something catches it. The frame is at what did it.
    Trap(T),
    /// [`Running::back`] said so; the frame is where the jump goes.
    Back,
}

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
    fn run(&self, frame: &mut Running<'_>) -> Event<Self::Trap>;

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
}

/// Only what [`Engine::compile`] is asked for.
#[derive(Clone, Copy, Debug)]
pub struct Never;

impl Policy for Never {
    fn heat(&self) -> Option<u32> {
        None
    }
}

/// After so many.
#[derive(Clone, Copy, Debug)]
pub struct After(pub u32);

impl Policy for After {
    fn heat(&self) -> Option<u32> {
        Some(self.0)
    }
}

/// What machine code finds at its first parameter.
#[repr(C)]
struct Shared {
    cx: Context,
    /// Not 0 when what was called has not returned but trapped.
    trapped: u64,
    /// The functions that run.
    depth: u64,
    engine: *const (),
}

const WORD: Access = Access { bytes: 8, signed: false, anywhere: false };

/// Calls between functions in machine code: words by way of the context.
#[derive(Clone, Copy, Debug)]
pub struct Link {
    /// Of `extern "C" fn(*mut Shared, function, level) -> word`.
    call: usize,
}

impl Link {
    fn field(offset: usize) -> i32 {
        i32::try_from(offset).expect("a small struct")
    }

    /// Where the `i`-th argument is given, or the `i`-th register where a loop is entered.
    fn value(i: usize) -> Result<i32, String> {
        if i < Context::VALUES { Ok(Self::field(offset_of!(Context, values) + 8 * i)) } else { Err("too many registers to enter with".into()) }
    }

    /// The `i`-th word a function or loop is entered with, as a value of type `rep`.
    pub fn given<S: Source>(self, h: &mut Here<'_, S>, i: usize, rep: Rep) -> Result<V, String> {
        let cx = h.push(Op::Param(0), Rep::I64);
        let word = h.push(Op::Load(WORD, cx, Self::value(i)?), Rep::I64);
        Ok(if rep == Rep::I64 { word } else { h.push(Op::Convert(Convert::Bits, word), rep) })
    }

    /// Calls the function `f`; its result, of type `rep`. The arguments are real. When it traps the code goes back, so no register is set before this.
    pub fn call<S: Source>(self, h: &mut Here<'_, S>, f: u32, args: &[V], rep: Rep) -> Result<V, String> {
        h.flush()?;
        let thrown = h.state_thrown();
        let cx = h.push(Op::Param(0), Rep::I64);
        for (i, &a) in args.iter().enumerate() {
            let word = if h.graph().inst(a).rep == Rep::I64 { a } else { h.push(Op::Convert(Convert::Bits, a), Rep::I64) };
            h.push(Op::Store(WORD, cx, Self::value(i)?, word), Rep::None);
        }
        let [code, f, level] = [self.call as u64, f.into(), h.level().into()].map(|x| h.push(Op::Bits(x), Rep::I64));
        let x = h.push(Op::Call(code, vec![cx, f, level]), rep);
        let trapped = h.push(Op::Load(WORD, cx, Self::field(offset_of!(Shared, trapped))), Rep::I64);
        let none = h.push(Op::Bits(0), Rep::I64);
        let fine = h.push(Op::Compare(Compare::Eq, trapped, none), Rep::Bool);
        h.push(Op::Check(fine, true, thrown), Rep::None);
        Ok(x)
    }

    /// Goes back when there is no room for one more function: before a call that is gone into.
    pub fn room<S: Source>(self, h: &mut Here<'_, S>) {
        let fs = h.state();
        let cx = h.push(Op::Param(0), Rep::I64);
        let depth = h.push(Op::Load(WORD, cx, Self::field(offset_of!(Shared, depth))), Rep::I64);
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

type Entry = extern "C" fn(*mut Shared) -> u64;

/// What the engine has of a function.
#[derive(Default)]
struct Unit {
    /// How often it was entered or jumped back in the interpreter.
    heat: u32,
    entry: Option<Entry>,
    /// By instruction: machine code to go over to where a loop comes round.
    loops: BTreeMap<u32, Entry>,
    /// Where it could not be compiled to be entered.
    refused: BTreeSet<u32>,
}

/// Runs the functions of `I`.
///
/// A run ends the same way, with the same fuel left, whatever of it is compiled.
pub struct Engine<'b, I: Interpreter, P> {
    interpreter: I,
    backend: &'b Backend,
    policy: P,
    /// Machine code reads and writes it as well, so it stays where it is.
    shared: Box<UnsafeCell<Shared>>,
    stack: RefCell<Stack<Activation<I::Layout>>>,
    /// The arguments of a call on their way.
    args: Cell<Vec<u64>>,
    units: RefCell<Vec<Unit>>,
    code: RefCell<Code>,
    /// By the number of its first exit: the graphs machine code comes from, which know the frames.
    graphs: RefCell<BTreeMap<u64, Graph<I::Language>>>,
    /// Why the call that `Shared::trapped` tells of has.
    trap: Cell<Option<I::Trap>>,
    exits: Cell<u64>,
}

/// A trap on its way up, from the instruction of the running frame it is.
type Raised<T> = (T, u32);

impl<'b, I: Interpreter, P: Policy> Engine<'b, I, P> {
    pub fn new(interpreter: I, backend: &'b Backend, policy: P) -> Result<Self, String> {
        Ok(Self {
            units: RefCell::new((0..interpreter.functions()).map(|_| Unit::default()).collect()),
            interpreter,
            backend,
            policy,
            shared: Box::new(UnsafeCell::new(Shared { cx: Context::new(0), trapped: 0, depth: 0, engine: core::ptr::null() })),
            stack: RefCell::new(Stack::new(usize::MAX, usize::MAX)),
            args: Cell::default(),
            code: RefCell::new(Code::new()?),
            graphs: RefCell::default(),
            trap: Cell::new(None),
            exits: Cell::new(0),
        })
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
        self.units.borrow().iter().map(|u| u.loops.len() + usize::from(u.entry.is_some())).sum()
    }

    /// Has functions run as machine code: each from its start where its `pc` is 0, else from where a jump back goes to that instruction. An error says what
    /// there is no code for; it is interpreted then. Several are compiled at the same time.
    pub fn compile(&self, exec: &impl Executor, what: &[(u32, u32)]) -> Vec<Result<(), String>> {
        let mut first = self.code.borrow().next_exit();
        let mut jobs: Vec<_> = what
            .iter()
            .map(|&(f, pc)| {
                let g = self.graph(f, pc)?;
                let host = Host { resume: resume::<I, P> as *const () as usize, poll: poll as *const () as usize, first };
                // An instruction leaves at one place
                first += g.insts.len() as u64;
                Ok::<_, String>((g, host, Err(String::new())))
            })
            .collect();
        let backend = self.backend;
        exec.scope(|s| {
            for (job, (f, pc)) in jobs.iter_mut().zip(what) {
                if let Ok((g, host, code)) = job {
                    s.execute(move || *code = backend.compile(g, &format!("f{f}@{pc}"), 1, host), None);
                }
            }
        });
        let done = |(job, &(f, pc)): (Result<_, String>, &(u32, u32))| {
            let entry = job.and_then(|(g, host, code): (_, Host, Result<_, String>)| {
                let entry = self.code.borrow_mut().install(code?)?;
                self.graphs.borrow_mut().insert(host.first, g);
                // SAFETY: that is how it was compiled
                Ok(unsafe { core::mem::transmute::<*const u8, Entry>(entry) })
            });
            let unit = &mut self.units.borrow_mut()[f as usize];
            match entry {
                Ok(entry) if pc == 0 => unit.entry = Some(entry),
                Ok(entry) => _ = unit.loops.insert(pc, entry),
                Err(e) => {
                    unit.refused.insert(pc);
                    return Err(e);
                }
            }
            Ok(())
        };
        jobs.into_iter().zip(what).map(done).collect()
    }

    fn graph(&self, f: u32, pc: u32) -> Result<Graph<I::Language>, String> {
        let source = self.interpreter.source(f, Link { call: call::<I, P> as *const () as usize });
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
        self.shared(|s| (s.cx.budget, s.trapped, s.depth, s.engine) = (fuel, 0, 0, this));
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
        let known = |u: &Unit| if pc == 0 { u.entry } else { u.loops.get(&pc).copied() };
        let time = {
            let unit = &mut self.units.borrow_mut()[f as usize];
            if let Some(entry) = known(unit) {
                return Some(entry);
            }
            unit.heat = unit.heat.saturating_add(u32::from(pc == 0));
            !unit.refused.contains(&pc) && self.policy.heat().is_some_and(|n| unit.heat >= n)
        };
        if time && self.compile(&SingleThreadExecutor, &[(f, pc)])[0].is_ok() { known(&self.units.borrow()[f as usize]) } else { None }
    }

    /// Calls a function from outside or from machine code.
    fn invoke(&self, f: u32, args: &[u64]) -> Result<u64, I::Trap> {
        self.deeper()?;
        if let Some(entry) = self.hot(f, 0) {
            let x = self.native(entry, args);
            self.back_up();
            return x;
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
        let x = entry(self.shared.get());
        self.trapped().map_or(Ok(x), Err)
    }

    /// The trap of the call that machine code or `native` waited for.
    fn trapped(&self) -> Option<I::Trap> {
        self.shared(|s| s.trapped = 0);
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
                    let last = stack.depth() == level + 1;
                    stack.leave(r, 1);
                    self.back_up();
                    if last {
                        return Ok(stack.take(1).next().expect("the result"));
                    }
                }
                Event::Call(g, ret) => {
                    drop(stack);
                    raised = self.call(g, &args, ret, pc).err();
                }
                Event::Trap(t) => raised = Some((t, pc)),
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
        if !unit.loops.is_empty() {
            return fuel;
        }
        // One that was refused somewhere is not asked for again and again
        let heat = self.policy.heat().filter(|_| unit.refused.is_empty());
        heat.map_or(0, |n| fuel - i64::from(n.saturating_sub(unit.heat))).max(0)
    }

    fn heat(&self, f: u32, by: i64) {
        let unit = &mut self.units.borrow_mut()[f as usize];
        unit.heat = unit.heat.saturating_add(u32::try_from(by).unwrap_or(u32::MAX));
    }

    /// The running frame, at its instruction `pc`, calls `f`.
    fn call(&self, f: u32, args: &[u64], ret: usize, pc: u32) -> Result<(), Raised<I::Trap>> {
        self.deeper().map_err(|t| (t, pc))?;
        if let Some(entry) = self.hot(f, 0) {
            let x = self.native(entry, args);
            self.back_up();
            let x = x.map_err(|t| (t, pc))?;
            let mut stack = self.stack.borrow_mut();
            stack.registers()[ret] = x;
            stack.set_pc(pc + 1);
            return Ok(());
        }
        let mut stack = self.stack.borrow_mut();
        stack.set_pc(pc + 1);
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
        let last = stack.depth() == level + 1;
        stack.leave(0, 1);
        self.back_up();
        Ok(if last { stack.take(1).next() } else { None })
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
            self.shared(|s| s.trapped = 1);
            0
        })
    }

    /// Goes on where machine code left.
    fn resume(&self) -> Result<u64, I::Trap> {
        self.exits.set(self.exits.get() + 1);
        let trap = self.trapped();
        let mut stack = self.stack.borrow_mut();
        let level = stack.depth();
        self.shared(|s| {
            let (code, graphs) = (self.code.borrow(), self.graphs.borrow());
            let left = code.left(&s.cx).expect("an exit of the engine's code");
            let g = graphs.range(..=s.cx.exit).next_back().expect("the graph of the code").1;
            let state = g.state(left.exit.state);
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
        });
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
unsafe fn engine<'e, 'b: 'e, I: Interpreter + 'e, P: 'e>(shared: *mut Shared) -> &'e Engine<'b, I, P> {
    unsafe { &*(*shared).engine.cast() }
}

extern "C" fn resume<I: Interpreter, P: Policy>(shared: *mut Shared) -> u64 {
    let e = unsafe { engine::<I, P>(shared) };
    e.answer(e.resume())
}

/// Only fuel is polled for, and it is spent.
extern "C" fn poll(_: *mut Shared) -> u64 {
    1
}

extern "C" fn call<I: Interpreter, P: Policy>(shared: *mut Shared, f: u32, level: u64) -> u64 {
    let e = unsafe { engine::<I, P>(shared) };
    let n = e.interpreter.arguments(f);
    let args: Vec<u64> = e.shared(|s| {
        s.depth += level;
        s.cx.values[..n].to_vec()
    });
    let x = e.invoke(f, &args);
    e.shared(|s| s.depth -= level);
    e.answer(x)
}
