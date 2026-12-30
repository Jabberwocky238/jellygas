//! The engine's bytecode as a language of its builder. Everything in it is an operation of the engine, so it has no nodes.

use crate::build::Here;
use crate::bytecode::{Function, R};
use crate::engine::Link;
use crate::eval;
use crate::graph::Language;
use crate::heap::Heap;
use crate::isa::{Insn, Kind};
use crate::op::{Access, Binary, Compare, Convert, Effect, Fs, Node, Op, Overflowing, Rep, V};
use crate::program::Program;
use crate::source::{Fact, Flow, Source, Step};

/// Goes back unless a reference is to an object of the record.
#[derive(Clone, Copy, Debug)]
pub struct Is {
    pub(crate) object: V,
    pub(crate) record: u32,
    pub(crate) state: Fs,
}

impl Node for Is {
    fn operands(&self, f: &mut dyn FnMut(V)) {
        f(self.object);
    }

    fn operands_mut(&mut self, f: &mut dyn FnMut(&mut V)) {
        f(&mut self.object);
    }

    fn frame_state(&self) -> Option<Fs> {
        Some(self.state)
    }

    fn set_frame_state(&mut self, to: Fs) {
        self.state = to;
    }

    fn effect(&self) -> Effect {
        Effect::Guard
    }
}

/// The reference is to an object of that record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Known(V, u32);

impl Fact for Known {
    fn lasts(&self) -> bool {
        true
    }
}

/// What compiled code takes for granted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Belief {
    /// The global has the value it had.
    Constant(u32),
    /// Of a function, the instruction seldom goes to its target.
    Seldom(u32, u32),
}

#[derive(Debug)]
pub struct Plain;

const WORD: Access = Access { bytes: 8, signed: false, anywhere: false };

impl Language for Plain {
    type Node = Is;
    type Func = u32;
    /// A record.
    type Object = u32;
    type Assumption = Belief;
}

/// A function to compile and what of the machine its code reads.
#[derive(Clone, Copy, Debug)]
pub struct PlainFunction<'m> {
    program: &'m Program,
    index: u32,
    link: Link,
}

type Cursor<'h, 'm> = Here<'h, PlainFunction<'m>>;

impl<'m> PlainFunction<'m> {
    pub(crate) fn new(program: &'m Program, index: u32, link: Link) -> Self {
        Self { program, index, link }
    }

    fn function(&self) -> &'m Function {
        &self.program.module().functions[self.index as usize]
    }

    /// Whether compiled code goes back where the instruction goes to its target, unless that is often. Of 64-bit products it always does: nothing cheaper
    /// tells whether one fits.
    pub(crate) fn speculates(i: &Insn) -> bool {
        i.kind == Kind::Guard || matches!(i.kind, Kind::Try(op) if op != Overflowing::Mul || i.ty == Rep::I32)
    }

    /// Arithmetic that often does not fit: the result, and whether it does not.
    fn overflowing(h: &mut Cursor<'_, '_>, op: Overflowing, ty: Rep, a: V, b: V) -> (V, V) {
        if op == Overflowing::Mul {
            let [wide_a, wide_b] = [a, b].map(|x| h.push(Op::Convert(Convert::Sext, x), Rep::I64));
            let wide = h.push(Op::Binary(Binary::Mul, wide_a, wide_b), Rep::I64);
            let x = h.push(Op::Convert(Convert::Bits, wide), ty);
            let again = h.push(Op::Convert(Convert::Sext, x), Rep::I64);
            return (x, h.push(Op::Compare(Compare::Ne, wide, again), Rep::Bool));
        }
        // The sign is wrong: a sum's is not that of either term; a difference's is not that of the first, and the second has another
        let add = op == Overflowing::Add;
        let x = h.push(Op::Binary(if add { Binary::Add } else { Binary::Sub }, a, b), ty);
        let first = h.push(Op::Binary(Binary::Xor, a, x), ty);
        let second = h.push(if add { Op::Binary(Binary::Xor, b, x) } else { Op::Binary(Binary::Xor, a, b) }, ty);
        let both = h.push(Op::Binary(Binary::And, first, second), ty);
        let zero = h.push(Op::Bits(0), ty);
        (x, h.push(Op::Compare(Compare::Lt, both, zero), Rep::Bool))
    }

    /// The value as one of `ty`: its low bits, or itself with zeros above.
    fn as_type(h: &mut Cursor<'_, '_>, v: V, ty: Rep) -> V {
        let inst = h.graph().inst(v);
        match inst.op {
            _ if inst.rep == ty => v,
            Op::Bits(x) => h.push(Op::Bits(eval::low(ty, x)), ty),
            _ => h.push(Op::Convert(Convert::Bits, v), ty),
        }
    }

    fn get(h: &mut Cursor<'_, '_>, r: R, ty: Rep) -> V {
        let v = h.get(r.into());
        Self::as_type(h, v, ty)
    }

    /// A result, as the type the register always has.
    fn set(&self, h: &mut Cursor<'_, '_>, r: R, v: V) {
        let v = Self::as_type(h, v, self.function().registers[usize::from(r)]);
        h.set(r.into(), v);
    }

    /// The address of an access; it goes back, to trap, when a byte of it is outside.
    fn address(&self, h: &mut Cursor<'_, '_>, a: R, offset: u64, bytes: u8) -> V {
        let fs = h.state();
        let a = Self::get(h, a, Rep::I32);
        let a = Self::as_type(h, a, Rep::I64);
        let last = i64::from(self.program.module().file.memory) - offset.cast_signed() - i64::from(bytes);
        let inside = if last < 0 {
            h.push(Op::Bits(0), Rep::Bool)
        } else {
            let last = h.push(Op::Bits(last.cast_unsigned()), Rep::I64);
            h.push(Op::Compare(Compare::LeU, a, last), Rep::Bool)
        };
        h.push(Op::Check(inside, true, fs), Rep::None);
        let base = h.push(Op::Bits(self.program.memory().as_ptr() as u64 + offset), Rep::I64);
        h.push(Op::Binary(Binary::Add, base, a), Rep::I64)
    }

    /// An integer division; it goes back, to trap, when there is no quotient.
    fn divide(h: &mut Cursor<'_, '_>, op: Binary, ty: Rep, a: V, mut b: V) -> V {
        let fs = h.state();
        let zero = h.push(Op::Bits(0), ty);
        let there_is = h.push(Op::Compare(Compare::Ne, b, zero), Rep::Bool);
        h.push(Op::Check(there_is, true, fs), Rep::None);
        if matches!(op, Binary::Div | Binary::Rem) {
            let (ones, least) = if ty == Rep::I32 { (0xFFFF_FFFF, 1 << 31) } else { (u64::MAX, 1 << 63) };
            let ones = h.push(Op::Bits(ones), ty);
            let negates = h.push(Op::Compare(Compare::Eq, b, ones), Rep::Bool);
            if op == Binary::Div {
                let least = h.push(Op::Bits(least), ty);
                let (is_least, no) = (h.push(Op::Compare(Compare::Eq, a, least), Rep::Bool), h.push(Op::Bits(0), Rep::Bool));
                let over = h.push(Op::Select(negates, is_least, no), Rep::Bool);
                h.push(Op::Check(over, false, fs), Rep::None);
            } else {
                // The remainder by -1 is that by 1: 0, also of what has no quotient
                let one = h.push(Op::Bits(1), ty);
                b = h.push(Op::Select(negates, one, b), ty);
            }
        }
        h.push(Op::Binary(op, a, b), ty)
    }

    /// Arithmetic that goes to `t` where it does not fit: back, as long as that is seldom.
    fn fit(&self, h: &mut Cursor<'_, 'm>, op: Overflowing, ty: Rep, [d, b]: [R; 2], t: u32) -> Flow<Self> {
        let (pc, a, b) = (h.pc(), Self::get(h, d, ty), Self::get(h, b, ty));
        if !self.program.often(self.index, pc) {
            h.assume(Belief::Seldom(self.index, pc));
            let fs = h.state();
            let x = h.push(Op::Overflowing(op, a, b, fs), ty);
            self.set(h, d, x);
            return Flow::Next;
        }
        let (x, over) = Self::overflowing(h, op, ty, a, b);
        // Where it goes then, the register has what it had
        let was = h.get(d.into());
        self.set(h, d, x);
        if h.is_live(d.into()) {
            let (x, ty) = (h.get(d.into()), self.function().registers[usize::from(d)]);
            let was = Self::as_type(h, was, ty);
            let x = h.push(Op::Select(over, was, x), ty);
            h.set(d.into(), x);
        }
        Flow::Branch(over, t, pc + 1)
    }

    /// The value of a global: a constant as long as it was seldom changed.
    fn read(&self, h: &mut Cursor<'_, '_>, g: u32, ty: Rep) -> V {
        if self.program.settled(g) {
            h.assume(Belief::Constant(g));
            return h.push(Op::Bits(self.program.global(g)), ty);
        }
        let at = h.push(Op::Bits(self.program.global_address(g)), Rep::I64);
        let word = h.push(Op::Load(WORD, at, 0), Rep::I64);
        if ty == Rep::I64 { word } else { h.push(Op::Convert(Convert::Bits, word), ty) }
    }

    fn write_global(&self, h: &mut Cursor<'_, '_>, x: V, g: u32) {
        let fs = h.state();
        let x = Self::word(h, x);
        if self.program.settled(g) {
            // Another value is for the interpreter to give it
            h.assume(Belief::Constant(g));
            let is = h.push(Op::Bits(self.program.global(g)), Rep::I64);
            let same = h.push(Op::Compare(Compare::Eq, x, is), Rep::Bool);
            h.push(Op::Check(same, true, fs), Rep::None);
        } else {
            let at = h.push(Op::Bits(self.program.global_address(g)), Rep::I64);
            h.push(Op::Store(WORD, at, 0, x), Rep::None);
        }
    }

    /// Goes back, to do there what ends this.
    fn trap(h: &mut Cursor<'_, '_>) -> Flow<Self> {
        let fs = h.state();
        h.push(Op::Deopt(fs), Rep::None);
        Flow::End
    }

    /// The value as a field has it.
    fn word(h: &mut Cursor<'_, '_>, v: V) -> V {
        if matches!(h.graph().inst(v).rep, Rep::I64 | Rep::Word) { v } else { h.push(Op::Convert(Convert::Bits, v), Rep::I64) }
    }

    /// Goes back, to trap, unless the real `o` is of the record. False when it never is.
    fn check(h: &mut Cursor<'_, '_>, o: V, record: u32) -> bool {
        if h.facts().iter().any(|&Known(v, k)| v == o && k != record) {
            return false;
        }
        if !h.facts().contains(&Known(o, record)) {
            let state = h.state();
            h.push(Op::Language(Is { object: o, record, state }), Rep::None);
            h.learn(Known(o, record));
        }
        true
    }
}

impl<'m> Source for PlainFunction<'m> {
    type Language = Plain;
    type Fact = Known;

    fn func(&self) -> u32 {
        self.index
    }

    fn instructions(&self) -> usize {
        self.function().code.len()
    }

    fn registers(&self) -> usize {
        self.function().registers.len()
    }

    fn step(&self, pc: u32) -> Step {
        self.function().step(pc, !self.program.often(self.index, pc))
    }

    fn enter(&self, h: &mut Cursor<'_, 'm>) -> Result<(), String> {
        let f = self.function();
        let given = if h.pc() == 0 { usize::from(f.params) } else { f.registers.len() };
        for (r, &ty) in f.registers.iter().enumerate().take(given) {
            if h.is_live(r) {
                let v = self.link.given(h, r, ty)?;
                h.set(r, v);
            }
        }
        Ok(())
    }

    fn enter_inlined(&self, h: &mut Cursor<'_, 'm>, args: &[V]) -> Result<(), String> {
        for (r, &v) in (0..).zip(args) {
            self.set(h, r, v);
        }
        Ok(())
    }

    /// Both are numbers of the bytecode, of which one is as good as the other.
    fn join(&self, a: Rep, b: Rep) -> Option<Rep> {
        if a == b { Some(a) } else { (a != Rep::Word && b != Rep::Word).then_some(Rep::I64) }
    }

    fn convert(&self, h: &mut Cursor<'_, 'm>, v: V, to: Rep) -> Result<V, String> {
        Ok(Self::as_type(h, v, to))
    }

    fn make(&self, h: &mut Cursor<'_, 'm>, &record: &u32, fields: &[V]) -> Result<V, String> {
        let words = [Heap::MAKE as *const () as u64, self.program.heap().address() as u64, record.into(), fields.len() as u64].map(|x| h.push(Op::Bits(x), Rep::I64));
        let o = h.push(Op::Call(words[0], words[1..].to_vec()), Rep::Word);
        for (i, &v) in fields.iter().enumerate() {
            // They start as 0
            if !matches!(h.graph().inst(v).op, Op::Bits(0)) {
                self.write(h, o, Heap::offset(i)?, v)?;
            }
        }
        h.learn(Known(o, record));
        Ok(o)
    }

    fn write(&self, h: &mut Cursor<'_, 'm>, address: V, offset: i32, value: V) -> Result<(), String> {
        let word = Self::word(h, value);
        h.push(Op::Store(WORD, address, offset, word), Rep::None);
        Ok(())
    }

    #[expect(clippy::too_many_lines, reason = "an arm for each kind")]
    fn translate(&self, h: &mut Cursor<'_, 'm>) -> Result<Flow<Self>, String> {
        let Insn { kind, ty, from, r: [d, a, b], x, n } = self.function().code[h.pc() as usize];
        // A target, or the number of something
        let to = u32::try_from(x).unwrap_or(u32::MAX);
        let v = match kind {
            Kind::Const => h.push(Op::Bits(x), ty),
            Kind::Move => Self::get(h, a, ty),
            Kind::Select => {
                let (c, a, d) = (Self::get(h, a, Rep::Bool), Self::get(h, b, ty), Self::get(h, d, ty));
                let (a, d) = (h.real(a)?, h.real(d)?);
                // Making the one may have made the other
                let a = h.real(a)?;
                h.push(Op::Select(c, a, d), ty)
            }
            Kind::Binary(op) => {
                let (a, b) = (Self::get(h, a, ty), Self::get(h, b, ty));
                let divides = ty.is_integer() && matches!(op, Binary::Div | Binary::DivU | Binary::Rem | Binary::RemU);
                if divides { Self::divide(h, op, ty, a, b) } else { h.push(Op::Binary(op, a, b), ty) }
            }
            Kind::AddImmediate => {
                let (a, b) = (Self::get(h, a, ty), h.push(Op::Bits(eval::low(ty, x)), ty));
                h.push(Op::Binary(Binary::Add, a, b), ty)
            }
            Kind::Try(op) => return Ok(self.fit(h, op, ty, [d, a], to)),
            Kind::Unary(op) => {
                let a = Self::get(h, a, ty);
                h.push(Op::Unary(op, a), ty)
            }
            Kind::Convert(op) => {
                let a = Self::get(h, a, from);
                h.push(Op::Convert(op, a), ty)
            }
            // What is not made is no other object
            Kind::Same if [a, b].into_iter().any(|r| h.object(h.get(r.into())).is_some()) => {
                let same = h.get(a.into()) == h.get(b.into());
                h.push(Op::Bits(same.into()), Rep::Bool)
            }
            Kind::Same => h.push(Op::Compare(Compare::Eq, h.get(a.into()), h.get(b.into())), Rep::Bool),
            Kind::Compare(op) => {
                let (a, b) = (Self::get(h, a, ty), Self::get(h, b, ty));
                h.push(Op::Compare(op, a, b), Rep::Bool)
            }
            Kind::New => {
                let fields = self.program.module().file.records[to as usize].1.iter().map(|&ty| h.push(Op::Bits(0), ty)).collect();
                h.create(to, fields)
            }
            Kind::Get => {
                let o = h.get(a.into());
                match h.object(o) {
                    Some((&record, fields)) if record == to => fields[n as usize],
                    Some(_) => return Ok(Self::trap(h)),
                    None => {
                        if !Self::check(h, o, to) {
                            return Ok(Self::trap(h));
                        }
                        if let Some(v) = h.pending(o, Heap::offset(n as usize)?) {
                            v
                        } else {
                            h.flush()?;
                            let word = h.push(Op::Load(WORD, o, Heap::offset(n as usize)?), Rep::I64);
                            Self::as_type(h, word, ty)
                        }
                    }
                }
            }
            Kind::Set => {
                let (x, o) = (Self::get(h, d, ty), h.get(a.into()));
                match h.object(o).map(|x| *x.0) {
                    Some(record) if record != to => return Ok(Self::trap(h)),
                    Some(_) if h.set_field(o, n as usize, x)? => {}
                    _ => {
                        let o = h.real(o)?;
                        if !Self::check(h, o, to) {
                            return Ok(Self::trap(h));
                        }
                        let x = h.latest(x);
                        h.put_off(o, Heap::offset(n as usize)?, x);
                    }
                }
                return Ok(Flow::Next);
            }
            Kind::Load(bytes, signed) => {
                let at = self.address(h, a, x, bytes);
                h.push(Op::Load(Access { bytes, signed, anywhere: false }, at, 0), ty)
            }
            Kind::Store(bytes) => {
                let at = self.address(h, a, x, bytes);
                let x = Self::get(h, d, ty);
                h.push(Op::Store(Access { bytes, signed: false, anywhere: false }, at, 0, x), Rep::None);
                return Ok(Flow::Next);
            }
            Kind::Jump => return Ok(Flow::Jump(to)),
            Kind::Branch(op) => {
                let (a, b, next) = (Self::get(h, d, ty), Self::get(h, a, ty), h.pc() + 1);
                let c = h.push(Op::Compare(op, a, b), Rep::Bool);
                return Ok(Flow::Branch(c, to, next));
            }
            Kind::If(want) => {
                let (c, next) = (Self::get(h, d, Rep::Bool), h.pc() + 1);
                return Ok(if want { Flow::Branch(c, to, next) } else { Flow::Branch(c, next, to) });
            }
            Kind::Read => self.read(h, to, ty),
            Kind::Write => {
                let x = Self::get(h, d, ty);
                self.write_global(h, x, to);
                return Ok(Flow::Next);
            }
            Kind::Guard => {
                let (c, pc) = (Self::get(h, d, Rep::Bool), h.pc());
                if self.program.often(self.index, pc) {
                    return Ok(Flow::Branch(c, pc + 1, to));
                }
                h.assume(Belief::Seldom(self.index, pc));
                let fs = h.state();
                h.push(Op::Check(c, true, fs), Rep::None);
                return Ok(Flow::Next);
            }
            Kind::Call => {
                let args: Vec<V> = self.function().code[h.pc() as usize].window().map(|r| h.get(r)).collect();
                let callee = Self { index: to, ..*self };
                if h.may_inline(&callee) {
                    self.link.room(h);
                    return Ok(Flow::Inline { callee, args, ret: d.into() });
                }
                let args = args.into_iter().map(|a| h.real(a)).collect::<Result<Vec<_>, _>>()?;
                self.link.call(h, to, &args, d.into(), ty)?
            }
            Kind::Return => return Ok(Flow::Return(Self::get(h, d, ty))),
            Kind::Trap | Kind::Throw => return Ok(Self::trap(h)),
        };
        self.set(h, d, v);
        Ok(Flow::Next)
    }
}
