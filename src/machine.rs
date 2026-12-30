//! Runs the engine's bytecode: in an interpreter, and where it is compiled as machine code, which goes back to it.

use core::cell::{Cell, RefCell, UnsafeCell};
use std::collections::BTreeMap;

use crate::plain::{Plain, PlainFunction};
use crate::stack::{self, Stack};
use crate::{Backend, Code, Context, Graph, Host, Insn, Module, Rep, Slot, Trap, Unsound, eval};

/// What machine code finds at its first parameter.
#[repr(C)]
pub(crate) struct Shared {
    cx: Context,
    /// 0, or the number of the trap that ends the run.
    pub(crate) trap: u64,
    machine: *const Machine,
}

const TRAPS: [Trap; 6] = [Trap::DivideByZero, Trap::Overflow, Trap::OutOfBounds, Trap::Unreachable, Trap::OutOfFuel, Trap::StackOverflow];

/// The code of a frame: a function by its number of registers.
#[derive(Clone, Copy, Debug)]
struct Running {
    function: u32,
    registers: usize,
}

impl stack::Code for Running {
    fn registers(&self) -> usize {
        self.registers
    }

    fn blank(&self) -> u64 {
        0
    }

    fn kind(&self, _: u32, _: usize) -> stack::Kind {
        stack::Kind::Raw
    }
}

type Entry = extern "C" fn(*mut Shared) -> u64;

/// A module with its memory.
///
/// A run ends the same way, with the same memory and the same fuel left, whatever of it is compiled.
pub struct Machine {
    module: Module,
    memory: Box<[Cell<u8>]>,
    shared: Box<UnsafeCell<Shared>>,
    stack: RefCell<Stack<Running>>,
    /// The functions that run, compiled or not.
    depth: Cell<usize>,
    code: Code,
    /// By the number of its first exit: the graphs machine code comes from, which know the frames.
    graphs: BTreeMap<u64, Graph<Plain>>,
    /// By function and instruction: where machine code can be entered.
    entries: BTreeMap<(u32, u32), Entry>,
    exits: Cell<u64>,
}

impl Machine {
    /// More functions running at a time are a stack overflow.
    pub const MAX_DEPTH: usize = 1000;
    const MAX_WORDS: usize = 1 << 24;

    pub fn new(module: Module) -> Result<Self, Unsound> {
        module.check()?;
        let shared = Shared { cx: Context::new(0), trap: 0, machine: core::ptr::null() };
        Ok(Self {
            memory: vec![Cell::new(0); module.memory as usize].into(),
            module,
            shared: Box::new(UnsafeCell::new(shared)),
            stack: RefCell::new(Stack::new(Self::MAX_WORDS, usize::MAX)),
            depth: Cell::new(0),
            code: Code::new().map_err(|why| Unsound { function: String::new(), pc: None, why })?,
            graphs: BTreeMap::new(),
            entries: BTreeMap::new(),
            exits: Cell::new(0),
        })
    }

    pub fn module(&self) -> &Module {
        &self.module
    }

    pub fn memory(&self) -> &[Cell<u8>] {
        &self.memory
    }

    /// How often machine code went back to the interpreter.
    pub fn exits(&self) -> u64 {
        self.exits.get()
    }

    /// The fuel the last run left.
    pub fn fuel(&self) -> i64 {
        self.shared(|s| s.cx.budget)
    }

    /// Has the function `f` run as machine code: from its start with `pc` 0, else from where a jump back goes to that instruction. An error says what there
    /// is no code for; it is interpreted then.
    pub fn compile(&mut self, backend: &Backend, f: u32, pc: u32) -> Result<(), String> {
        let function = PlainFunction { module: &self.module, index: f, memory: self.memory.as_ptr() as usize, call: call as *const () as usize };
        if pc as usize >= self.module.functions[f as usize].code.len() {
            return Err(format!("there is no instruction {pc}"));
        }
        let mut g = Graph::build(&function, pc)?;
        g.verify().map_err(|e| format!("not a graph: {e:?}\n{}", g.dump()))?;
        g.optimize();
        let host = Host { resume: resume as *const () as usize, poll: poll as *const () as usize, first: self.code.next_exit() };
        let entry = self.code.install(backend.compile(&g, &format!("f{f}@{pc}"), 1, &host)?)?;
        // SAFETY: that is how it was compiled
        let entry = unsafe { core::mem::transmute::<*const u8, Entry>(entry) };
        self.graphs.insert(host.first, g);
        self.entries.insert((f, pc), entry);
        Ok(())
    }

    /// Runs the function `f` with arguments as [`Insn::Const`] has them. Entering a function and jumping to the same or an earlier instruction take 1 of the
    /// fuel; the run ends when none is left.
    pub fn run(&mut self, f: u32, args: &[u64], fuel: i64) -> Result<u64, Trap> {
        let function = &self.module.functions[f as usize];
        assert_eq!(args.len(), usize::from(function.params), "the arguments of {}", function.name);
        assert!(args.iter().zip(&function.registers).all(|(&x, &ty)| eval::low(ty, x) == x), "an argument of {} is not of its type", function.name);
        let this = core::ptr::from_ref(self);
        self.shared(|s| (s.cx.budget, s.trap, s.machine) = (fuel, 0, this));
        self.invoke(f, args)
    }

    /// Machine code reads and writes it as well, but never while `f` runs.
    fn shared<T>(&self, f: impl FnOnce(&mut Shared) -> T) -> T {
        // SAFETY: every use is in such an `f`, and none is in another
        f(unsafe { &mut *self.shared.get() })
    }

    fn charge(&self) -> Result<(), Trap> {
        self.shared(|s| {
            s.cx.budget -= 1;
            if s.cx.budget > 0 { Ok(()) } else { Err(Trap::OutOfFuel) }
        })
    }

    fn deeper(&self) -> Result<(), Trap> {
        if self.depth.get() == Self::MAX_DEPTH {
            return Err(Trap::StackOverflow);
        }
        self.depth.set(self.depth.get() + 1);
        Ok(())
    }

    fn running(&self, function: u32) -> Running {
        Running { function, registers: self.module.functions[function as usize].registers.len() }
    }

    fn invoke(&self, f: u32, args: &[u64]) -> Result<u64, Trap> {
        self.deeper()?;
        if let Some(&entry) = self.entries.get(&(f, 0)) {
            let x = self.native(entry, args);
            self.depth.set(self.depth.get() - 1);
            return x;
        }
        self.interpret(self.running(f), 0, args, true)
    }

    /// Runs machine code to the end of its function.
    fn native(&self, entry: Entry, values: &[u64]) -> Result<u64, Trap> {
        // Compiled code that reads one past them is refused
        self.shared(|s| s.cx.values.iter_mut().zip(values).for_each(|(to, x)| *to = *x));
        let x = entry(self.shared.get());
        self.trapped().map_or(Ok(x), Err)
    }

    fn trapped(&self) -> Option<Trap> {
        self.shared(|s| usize::try_from(s.trap).ok()?.checked_sub(1).map(|i| TRAPS[i]))
    }

    /// Runs a frame that is counted already to the end of its function.
    fn interpret(&self, code: Running, pc: u32, registers: &[u64], enters: bool) -> Result<u64, Trap> {
        let level = self.stack.borrow().depth();
        let entered = self.stack.borrow_mut().enter(code, registers);
        if entered.is_err() {
            self.depth.set(self.depth.get() - 1);
            return Err(Trap::StackOverflow);
        }
        self.stack.borrow_mut().frame_mut().expect("the frame").pc = pc;
        let mut done = if enters { self.charge().map(|()| None) } else { Ok(None) };
        while let Ok(None) = done {
            done = self.step(level);
        }
        let mut stack = self.stack.borrow_mut();
        while stack.depth() > level {
            stack.unwind();
            self.depth.set(self.depth.get() - 1);
        }
        done.map(|x| x.expect("the loop ends with it"))
    }

    /// One instruction of the running frame; the result when it ends the frame above `level`.
    fn step(&self, level: usize) -> Result<Option<u64>, Trap> {
        let mut stack = self.stack.borrow_mut();
        let frame = stack.frame().expect("a frame runs");
        let (f, pc) = (frame.code.function, frame.pc);
        let function = &self.module.functions[f as usize];
        let ty = |r: u16| function.registers[usize::from(r)];
        let x = stack.registers();
        let get = |r: u16| x[usize::from(r)];
        let mut to = pc + 1;
        let mut set = None;
        match function.code[pc as usize] {
            Insn::Const(d, bits) => set = Some((d, bits)),
            Insn::Move(d, a) => set = Some((d, get(a))),
            Insn::Select(d, c, a, b) => set = Some((d, get(if get(c) != 0 { a } else { b }))),
            Insn::Binary(op, d, a, b) => set = Some((d, eval::binary(op, ty(d), get(a), get(b))?)),
            Insn::Try(op, d, a, b, t) => match eval::overflowing(op, ty(d), get(a), get(b)) {
                Some(r) => set = Some((d, r)),
                None => to = t,
            },
            Insn::Unary(op, d, a) => set = Some((d, eval::unary(op, ty(d), get(a)))),
            Insn::Compare(op, d, a, b) => set = Some((d, eval::compare(op, ty(a), get(a), get(b)).into())),
            Insn::Convert(op, d, a) => set = Some((d, eval::convert(op, ty(a), ty(d), get(a)))),
            Insn::Load(bytes, signed, d, a, offset) => {
                let word = self.bytes(get(a), offset, bytes)?.iter().rev().fold(0, |word, b| word << 8 | u64::from(b.get()));
                set = Some((d, eval::loaded(ty(d), bytes, signed, word)));
            }
            Insn::Store(bytes, v, a, offset) => self.bytes(get(a), offset, bytes)?.iter().zip(get(v).to_le_bytes()).for_each(|(b, x)| b.set(x)),
            Insn::Jump(t) => to = t,
            Insn::If(want, c, t) if (get(c) != 0) == want => to = t,
            Insn::Guard(c, t) if get(c) == 0 => to = t,
            Insn::If(..) | Insn::Guard(..) => {}
            Insn::Call(d, g, ref args) => {
                let args: Vec<u64> = args.iter().map(|&a| get(a)).collect();
                if self.entries.contains_key(&(g, 0)) {
                    drop(stack);
                    let r = self.invoke(g, &args)?;
                    stack = self.stack.borrow_mut();
                    set = Some((d, r));
                } else {
                    self.deeper()?;
                    // It goes on after the call, when that has written the result
                    stack.frame_mut().expect("the frame").pc = to;
                    if stack.call_with(self.running(g), &args, d.into()).is_err() {
                        self.depth.set(self.depth.get() - 1);
                        return Err(Trap::StackOverflow);
                    }
                    return self.charge().map(|()| None);
                }
            }
            Insn::Return(a) => {
                let last = stack.depth() == level + 1;
                stack.leave(a.into(), 1);
                self.depth.set(self.depth.get() - 1);
                return Ok(if last { stack.take(1).next() } else { None });
            }
            Insn::Trap => return Err(Trap::Unreachable),
        }
        if let Some((d, r)) = set {
            stack.registers()[usize::from(d)] = r;
        }
        stack.frame_mut().expect("the frame").pc = to;
        if to <= pc {
            self.charge()?;
            if let Some(&entry) = self.entries.get(&(f, to)).filter(|_| to != 0) {
                return self.replace(stack, entry, level);
            }
        }
        Ok(None)
    }

    /// The running frame goes on as machine code from the head of a loop.
    fn replace(&self, mut stack: core::cell::RefMut<'_, Stack<Running>>, entry: Entry, level: usize) -> Result<Option<u64>, Trap> {
        let registers = stack.registers().to_vec();
        drop(stack);
        // Entering it is charged, and the jump there was already
        self.shared(|s| s.cx.budget += 1);
        let x = self.native(entry, &registers)?;
        let mut stack = self.stack.borrow_mut();
        stack.registers()[0] = x;
        let last = stack.depth() == level + 1;
        stack.leave(0, 1);
        self.depth.set(self.depth.get() - 1);
        Ok(if last { stack.take(1).next() } else { None })
    }

    fn bytes(&self, address: u64, offset: u32, bytes: u8) -> Result<&[Cell<u8>], Trap> {
        let at = usize::try_from(address + u64::from(offset)).map_err(|_| Trap::OutOfBounds)?;
        self.memory.get(at..).and_then(|m| m.get(..bytes.into())).ok_or(Trap::OutOfBounds)
    }

    /// The result of what machine code asked for, as it takes it.
    fn answer(&self, x: Result<u64, Trap>) -> u64 {
        x.unwrap_or_else(|t| {
            let number = TRAPS.iter().position(|x| *x == t).expect("every trap has a number") + 1;
            self.shared(|s| s.trap = number as u64);
            0
        })
    }

    /// Goes on where machine code left.
    fn resume(&self) -> Result<u64, Trap> {
        self.exits.set(self.exits.get() + 1);
        if let Some(t) = self.trapped() {
            return Err(t);
        }
        if self.shared(|s| s.cx.budget) <= 0 {
            return Err(Trap::OutOfFuel);
        }
        let (pc, code, registers) = self.shared(|s| {
            let left = self.code.left(&s.cx).expect("an exit of the machine's code");
            let g = self.graphs.range(..=s.cx.exit).next_back().expect("the graph of the code").1;
            let [frame] = &g.state(left.exit.state).frames[..] else { unreachable!("nothing is inlined") };
            let word = |slot: &Slot| if let Slot::Value(v) = slot { left.word(&s.cx, *v).map_or(0, |x| x.0) } else { 0 };
            (frame.pc, self.running(frame.func), frame.slots.iter().map(word).collect::<Vec<_>>())
        });
        let x = self.interpret(code, pc, &registers, false);
        // The frame was counted when the machine code was entered, and is until that returns
        self.depth.set(self.depth.get() + 1);
        x
    }
}

/// # Safety
/// `shared` is a machine's, in a run.
unsafe fn machine<'m>(shared: *mut Shared) -> &'m Machine {
    unsafe { &*(*shared).machine }
}

extern "C" fn resume(shared: *mut Shared) -> u64 {
    let m = unsafe { machine(shared) };
    m.answer(m.resume())
}

/// Only fuel is polled for, and it is spent.
extern "C" fn poll(_: *mut Shared) -> u64 {
    1
}

extern "C" fn call(shared: *mut Shared, f: u32) -> u64 {
    let m = unsafe { machine(shared) };
    let n = usize::from(m.module.functions[f as usize].params);
    let args: Vec<u64> = m.shared(|s| s.cx.values[..n].to_vec());
    m.answer(m.invoke(f, &args))
}

/// Two words of a type are the same value: one NaN is as good as another, which of them arithmetic gives is not said.
pub fn same(ty: Rep, a: u64, b: u64) -> bool {
    let nan = |x| crate::text::constant(ty, x).starts_with("nan");
    a == b || ty.is_float() && nan(a) && nan(b)
}
