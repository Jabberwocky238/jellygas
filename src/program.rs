//! Interprets the engine's bytecode.

use core::cell::Cell;

use crate::bytecode::{Insn, Module, R, Trap};
use crate::check::Unsound;
use crate::engine::{Caught, Event, Interpreter, Link, Running};
use crate::expand::Cursor;
use crate::heap::Heap;
use crate::op::{Access, Compare, Op, Rep, V};
use crate::plain::{Belief, Is, Plain, PlainFunction};
use crate::stack::{Kind, Layout};
use crate::steps::Step;
use crate::{eval, text};

/// A sound module with its memory.
///
/// A run gives the same, and leaves the same in the memory, whatever of it is compiled. Arguments are as [`Insn::Const`] has them.
#[derive(Debug)]
pub struct Program {
    module: Module,
    memory: Box<[Cell<u8>]>,
    /// Machine code knows its address.
    heap: Box<Heap>,
    globals: Box<[Cell<u64>]>,
    /// How often each was given another value.
    changes: Box<[Cell<u32>]>,
    /// By function and instruction: whether what seldom happens there does often.
    often: Box<[Box<[Cell<bool>]>]>,
    /// Of each function.
    steps: Vec<Box<[Step]>>,
}

/// Of so many registers, without a reference.
#[derive(Clone, Copy, Debug)]
pub struct Numbers(usize);

impl Layout for Numbers {
    fn registers(&self) -> usize {
        self.0
    }

    fn blank(&self) -> u64 {
        0
    }

    fn kind(&self, _: u32, _: usize) -> Kind {
        Kind::Raw
    }
}

impl Program {
    /// A global that was changed as often is one that changes.
    const SETTLED: u32 = 3;

    pub fn new(module: Module) -> Result<Self, Unsound> {
        module.check()?;
        Ok(Self {
            memory: vec![Cell::new(0); module.memory as usize].into(),
            heap: Box::default(),
            globals: vec![Cell::new(0); module.globals.len()].into(),
            changes: vec![Cell::new(0); module.globals.len()].into(),
            often: module.functions.iter().map(|f| vec![Cell::new(false); f.code.len()].into()).collect(),
            steps: module.functions.iter().map(Step::all).collect(),
            module,
        })
    }

    /// The value of a global.
    pub fn global(&self, g: u32) -> u64 {
        self.globals[g as usize].get()
    }

    /// Gives a global a value; what compiled code may have believed and is wrong now.
    pub(crate) fn change(&self, g: u32, x: u64) -> Option<Belief> {
        let settled = self.settled(g);
        if self.globals[g as usize].replace(x) == x || !settled {
            return None;
        }
        let changes = &self.changes[g as usize];
        changes.set(changes.get() + 1);
        Some(Belief::Constant(g))
    }

    /// Whether compiled code takes the global for a constant.
    pub(crate) fn settled(&self, g: u32) -> bool {
        self.changes[g as usize].get() < Self::SETTLED
    }

    pub(crate) fn global_address(&self, g: u32) -> u64 {
        self.globals[g as usize].as_ptr().expose_provenance() as u64
    }

    pub(crate) fn often(&self, f: u32, pc: u32) -> bool {
        self.often[f as usize][pc as usize].get()
    }

    pub fn module(&self) -> &Module {
        &self.module
    }

    pub fn memory(&self) -> &[Cell<u8>] {
        &self.memory
    }

    /// How many objects were made: compiled code does without some.
    pub fn objects(&self) -> usize {
        self.heap.count()
    }

    #[inline]
    pub(crate) fn bytes(&self, address: u64, offset: u64, bytes: u8) -> Result<&[Cell<u8>], Trap> {
        let at = address.checked_add(offset).and_then(|x| usize::try_from(x).ok()).ok_or(Trap::OutOfBounds)?;
        self.memory.get(at..).and_then(|m| m.get(..bytes.into())).ok_or(Trap::OutOfBounds)
    }

    pub(crate) fn steps(&self, f: u32) -> &[Step] {
        &self.steps[f as usize]
    }

    /// What the call at `pc` of `f` calls, and with which registers.
    pub(crate) fn callee(&self, f: u32, pc: usize) -> (u32, &[R]) {
        let Insn::Call(_, g, args) = &self.module.functions[f as usize].code[pc] else { unreachable!("a call") };
        (*g, args)
    }

    pub(crate) fn heap(&self) -> &Heap {
        &self.heap
    }

    /// A new object of the record.
    pub(crate) fn object(&self, record: u32) -> u64 {
        self.heap.make(record, self.module.records[record as usize].fields.len())
    }
}

impl Interpreter for Program {
    type Language = Plain;
    type Layout = Numbers;
    type Trap = Trap;
    type Source<'s> = PlainFunction<'s>;

    fn functions(&self) -> usize {
        self.module.functions.len()
    }

    fn arguments(&self, f: u32) -> usize {
        self.module.functions[f as usize].params.into()
    }

    fn layout(&self, f: u32) -> Numbers {
        Numbers(self.module.functions[f as usize].registers.len())
    }

    fn source(&self, f: u32, link: Link) -> PlainFunction<'_> {
        PlainFunction::new(self, f, link)
    }

    fn expand(&self, node: &Is, c: &mut Cursor<'_, Plain>) -> Option<V> {
        let null = c.push(Op::Bits(0), Rep::Word);
        let there = c.push(Op::Compare(Compare::Ne, node.object, null), Rep::Bool);
        c.push(Op::Check(there, true, node.state), Rep::None);
        let head = c.push(Op::Load(Access { bytes: 8, signed: false, anywhere: false }, node.object, 0), Rep::I64);
        let want = c.push(Op::Bits(node.record.into()), Rep::I64);
        let right = c.push(Op::Compare(Compare::Eq, head, want), Rep::Bool);
        c.push(Op::Check(right, true, node.state), Rep::None);
        None
    }

    fn make(&self, &record: &u32, fields: &[u64]) -> u64 {
        let o = self.heap.make(record, fields.len());
        for (i, &x) in (0..).zip(fields) {
            self.heap.field(o, record, i).expect("a field of a new object").set(x);
        }
        o
    }

    fn write(&self, address: u64, offset: i32, word: u64) {
        self.heap.word(address, offset).set(word);
    }

    /// References are never from outside.
    fn accepts(&self, f: u32, args: &[u64]) -> bool {
        let function = &self.module.functions[f as usize];
        let types = &function.registers[..function.params.into()];
        args.len() == types.len() && args.iter().zip(types).all(|(&x, &ty)| if ty == Rep::Word { x == 0 } else { eval::low(ty, x) == x })
    }

    fn run(&self, frame: &mut Running<'_>) -> Event<Trap, Belief> {
        Step::run(self, frame)
    }

    fn left(&self, f: u32, pc: u32) -> Option<Belief> {
        let i = &self.module.functions[f as usize].code[pc as usize];
        (PlainFunction::speculates(self, f, i) && !self.often[f as usize][pc as usize].replace(true)).then_some(Belief::Seldom(f, pc))
    }

    fn catch(&self, f: u32, pc: u32, trap: &Trap) -> Option<Caught> {
        let Trap::Thrown(x) = trap else { return None };
        let h = self.module.functions[f as usize].handler(pc)?;
        Some(Caught { pc: h.target, register: h.register.into(), word: x.cast_unsigned() })
    }

    fn out_of_fuel(&self) -> Trap {
        Trap::OutOfFuel
    }

    fn too_deep(&self) -> Trap {
        Trap::StackOverflow
    }
}

/// Two words of a type are the same value: one NaN is as good as another, which of them arithmetic gives is not said.
pub fn same(ty: Rep, a: u64, b: u64) -> bool {
    let nan = |x| text::constant(ty, x).starts_with("nan");
    a == b || ty.is_float() && nan(a) && nan(b)
}
