//! Interprets the engine's bytecode.

use core::cell::Cell;

use crate::bytecode::{Insn, Module, Trap};
use crate::check::Unsound;
use crate::engine::{Caught, Event, Interpreter, Link, Running};
use crate::expand::Cursor;
use crate::heap::Heap;
use crate::op::{Access, Compare, Op, Rep, V};
use crate::plain::{Is, Plain, PlainFunction};
use crate::stack::{Kind, Layout};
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
    pub fn new(module: Module) -> Result<Self, Unsound> {
        module.check()?;
        Ok(Self { memory: vec![Cell::new(0); module.memory as usize].into(), heap: Box::default(), module })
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

    fn bytes(&self, address: u64, offset: u32, bytes: u8) -> Result<&[Cell<u8>], Trap> {
        let at = address.checked_add(offset.into()).and_then(|x| usize::try_from(x).ok()).ok_or(Trap::OutOfBounds)?;
        self.memory.get(at..).and_then(|m| m.get(..bytes.into())).ok_or(Trap::OutOfBounds)
    }

    fn frame(&self, frame: &mut Running<'_>) -> Result<Event<Trap>, Trap> {
        let function = &self.module.functions[frame.func as usize];
        let ty = |r: u16| function.registers[usize::from(r)];
        loop {
            let x = &mut *frame.registers;
            let get = |r: u16| x[usize::from(r)];
            let (d, value) = match function.code[frame.pc as usize] {
                Insn::Const(d, bits) => (d, bits),
                Insn::Move(d, a) => (d, get(a)),
                Insn::Select(d, c, a, b) => (d, get(if get(c) != 0 { a } else { b })),
                Insn::Binary(op, d, a, b) => (d, eval::binary(op, ty(d), get(a), get(b))?),
                Insn::Try(op, d, a, b, t) => match eval::overflowing(op, ty(d), get(a), get(b)) {
                    Some(r) => (d, r),
                    None if Self::jump(frame, t) => continue,
                    None => return Ok(Event::Back),
                },
                Insn::Unary(op, d, a) => (d, eval::unary(op, ty(d), get(a))),
                Insn::Compare(op, d, a, b) => (d, eval::compare(op, ty(a), get(a), get(b)).into()),
                Insn::Convert(op, d, a) => (d, eval::convert(op, ty(a), ty(d), get(a))),
                Insn::Load(bytes, signed, d, a, offset) => {
                    let word = self.bytes(get(a), offset, bytes)?.iter().rev().fold(0, |word, b| word << 8 | u64::from(b.get()));
                    (d, eval::loaded(ty(d), bytes, signed, word))
                }
                Insn::Store(bytes, v, a, offset) => {
                    self.bytes(get(a), offset, bytes)?.iter().zip(get(v).to_le_bytes()).for_each(|(b, x)| b.set(x));
                    frame.pc += 1;
                    continue;
                }
                Insn::Jump(t) => {
                    if Self::jump(frame, t) {
                        continue;
                    }
                    return Ok(Event::Back);
                }
                Insn::If(want, c, t) => {
                    let to = if (get(c) != 0) == want { t } else { frame.pc + 1 };
                    if Self::jump(frame, to) {
                        continue;
                    }
                    return Ok(Event::Back);
                }
                Insn::Guard(c, t) => {
                    let to = if get(c) == 0 { t } else { frame.pc + 1 };
                    if Self::jump(frame, to) {
                        continue;
                    }
                    return Ok(Event::Back);
                }
                Insn::Call(d, g, ref args) => {
                    frame.args.extend(args.iter().map(|&a| get(a)));
                    return Ok(Event::Call(g, d.into()));
                }
                Insn::Return(a) => return Ok(Event::Return(a.into())),
                Insn::Trap => return Err(Trap::Unreachable),
                Insn::New(d, k) => (d, self.heap.make(k, self.module.records[k as usize].fields.len())),
                Insn::Get(d, o, k, i) => (d, self.heap.field(get(o), k, i).ok_or(Trap::BadReference)?.get()),
                Insn::Set(v, o, k, i) => {
                    self.heap.field(get(o), k, i).ok_or(Trap::BadReference)?.set(get(v));
                    frame.pc += 1;
                    continue;
                }
                Insn::Throw(a) => return Err(Trap::Thrown(get(a).cast_signed())),
            };
            x[usize::from(d)] = value;
            frame.pc += 1;
        }
    }

    /// Whether to go on there.
    fn jump(frame: &mut Running<'_>, to: u32) -> bool {
        let back = to <= frame.pc;
        frame.pc = to;
        !back || frame.back()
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
        PlainFunction::new(&self.module, f, self.memory.as_ptr() as usize, link, &self.heap)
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

    fn run(&self, frame: &mut Running<'_>) -> Event<Trap> {
        self.frame(frame).unwrap_or_else(Event::Trap)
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
