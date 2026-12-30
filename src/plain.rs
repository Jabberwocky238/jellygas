//! The engine's bytecode as a language of its builder. Everything in it is an operation of the engine, so it has no nodes.

use crate::build::Here;
use crate::bytecode::{Function, Insn, R};
use crate::engine::Link;
use crate::graph::Language;
use crate::heap::Heap;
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
    pub(crate) fn speculates(program: &Program, f: u32, i: &Insn) -> bool {
        match *i {
            Insn::Guard(..) => true,
            Insn::Try(op, d, ..) => op != Overflowing::Mul || program.module().functions[f as usize].registers[usize::from(d)] == Rep::I32,
            _ => false,
        }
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

    fn ty(&self, r: R) -> Rep {
        self.function().registers[usize::from(r)]
    }

    /// The address of an access; it goes back, to trap, when a byte of it is outside.
    fn address(&self, h: &mut Cursor<'_, '_>, a: R, offset: u32, bytes: u8) -> V {
        let fs = h.state();
        let a = h.push(Op::Convert(Convert::Bits, h.get(a.into())), Rep::I64);
        let last = i64::from(self.program.module().memory) - i64::from(offset) - i64::from(bytes);
        let inside = if last < 0 {
            h.push(Op::Bits(0), Rep::Bool)
        } else {
            let last = h.push(Op::Bits(last.cast_unsigned()), Rep::I64);
            h.push(Op::Compare(Compare::LeU, a, last), Rep::Bool)
        };
        h.push(Op::Check(inside, true, fs), Rep::None);
        let base = h.push(Op::Bits(self.program.memory().as_ptr() as u64 + u64::from(offset)), Rep::I64);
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
    fn fit(&self, h: &mut Cursor<'_, 'm>, op: Overflowing, [d, a, b]: [R; 3], t: u32) -> Flow<Self> {
        let (ty, pc, a, b) = (self.ty(d), h.pc(), h.get(a.into()), h.get(b.into()));
        if !self.program.often(self.index, pc) {
            h.assume(Belief::Seldom(self.index, pc));
            let fs = h.state();
            let x = h.push(Op::Overflowing(op, a, b, fs), ty);
            h.set(d.into(), x);
            return Flow::Next;
        }
        let (x, over) = Self::overflowing(h, op, ty, a, b);
        // Where it goes then, the register has what it had
        let x = if h.is_live(d.into()) { h.push(Op::Select(over, h.get(d.into()), x), ty) } else { x };
        h.set(d.into(), x);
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

    fn write_global(&self, h: &mut Cursor<'_, '_>, x: R, g: u32) {
        let fs = h.state();
        let x = Self::word(h, h.get(x.into()));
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

    /// The registers from `from` on that somebody reads are 0.
    fn zeros(&self, h: &mut Cursor<'_, '_>, from: usize) {
        for (r, &ty) in self.function().registers.iter().enumerate().skip(from) {
            if h.is_live(r) {
                let zero = h.push(Op::Bits(0), ty);
                h.set(r, zero);
            }
        }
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
        let i = &self.function().code[pc as usize];
        let seldom = matches!(i, Insn::Guard(..) | Insn::Try(..)) && !self.program.often(self.index, pc);
        let (targets, seldom) = if seldom { (None, i.target()) } else { (i.target(), None) };
        let caught = self.function().handler(pc).filter(|_| matches!(i, Insn::Call(..) | Insn::Throw(_))).map(|h| h.target);
        Step {
            reads: i.reads().map(usize::from).collect(),
            writes: i.result().map(usize::from).into_iter().collect(),
            targets: targets.into_iter().collect(),
            seldom: seldom.into_iter().chain(caught).collect(),
            next: i.goes_on(),
        }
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
        self.zeros(h, given);
        Ok(())
    }

    fn enter_inlined(&self, h: &mut Cursor<'_, 'm>, args: &[V]) -> Result<(), String> {
        for (r, &v) in args.iter().enumerate() {
            h.set(r, v);
        }
        self.zeros(h, args.len());
        Ok(())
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

    #[expect(clippy::too_many_lines, reason = "an arm for each instruction")]
    fn translate(&self, h: &mut Cursor<'_, 'm>) -> Result<Flow<Self>, String> {
        let insn = &self.function().code[h.pc() as usize];
        let (d, v) = match *insn {
            Insn::Const(d, x) => (d, h.push(Op::Bits(x), self.ty(d))),
            Insn::Move(d, a) => (d, h.get(a.into())),
            Insn::Select(d, c, a, b) => {
                let (a, b) = (h.real(h.get(a.into()))?, h.real(h.get(b.into()))?);
                // Making the one may have made the other
                let a = h.real(a)?;
                (d, h.push(Op::Select(h.get(c.into()), a, b), self.ty(d)))
            }
            Insn::Binary(op, d, a, b) => {
                let (ty, a, b) = (self.ty(d), h.get(a.into()), h.get(b.into()));
                let divides = ty.is_integer() && matches!(op, Binary::Div | Binary::DivU | Binary::Rem | Binary::RemU);
                (d, if divides { Self::divide(h, op, ty, a, b) } else { h.push(Op::Binary(op, a, b), ty) })
            }
            Insn::Try(op, d, a, b, t) => return Ok(self.fit(h, op, [d, a, b], t)),
            Insn::Unary(op, d, a) => (d, h.push(Op::Unary(op, h.get(a.into())), self.ty(d))),
            // What is not made is no other object
            Insn::Compare(op, d, a, b) if [a, b].into_iter().any(|r| h.object(h.get(r.into())).is_some()) => {
                let same = h.get(a.into()) == h.get(b.into());
                (d, h.push(Op::Bits((same == (op == Compare::Eq)).into()), Rep::Bool))
            }
            Insn::New(d, k) => {
                let fields = self.program.module().records[k as usize].fields.iter().map(|&ty| h.push(Op::Bits(0), ty)).collect();
                (d, h.create(k, fields))
            }
            Insn::Get(d, o, k, i) => {
                let o = h.get(o.into());
                let v = match h.object(o) {
                    Some((&record, fields)) if record == k => fields[i as usize],
                    Some(_) => return Ok(Self::trap(h)),
                    None => {
                        if !Self::check(h, o, k) {
                            return Ok(Self::trap(h));
                        }
                        if let Some(v) = h.pending(o, Heap::offset(i as usize)?) {
                            v
                        } else {
                            h.flush()?;
                            let word = h.push(Op::Load(WORD, o, Heap::offset(i as usize)?), Rep::I64);
                            if self.ty(d) == Rep::I64 { word } else { h.push(Op::Convert(Convert::Bits, word), self.ty(d)) }
                        }
                    }
                };
                (d, v)
            }
            Insn::Set(x, o, k, i) => {
                let (x, o) = (h.get(x.into()), h.get(o.into()));
                match h.object(o).map(|x| *x.0) {
                    Some(record) if record != k => return Ok(Self::trap(h)),
                    Some(_) if h.set_field(o, i as usize, x)? => {}
                    _ => {
                        let o = h.real(o)?;
                        if !Self::check(h, o, k) {
                            return Ok(Self::trap(h));
                        }
                        let x = h.latest(x);
                        h.put_off(o, Heap::offset(i as usize)?, x);
                    }
                }
                return Ok(Flow::Next);
            }
            Insn::Compare(op, d, a, b) => (d, h.push(Op::Compare(op, h.get(a.into()), h.get(b.into())), Rep::Bool)),
            Insn::Convert(op, d, a) => (d, h.push(Op::Convert(op, h.get(a.into())), self.ty(d))),
            Insn::Load(bytes, signed, d, a, offset) => {
                let at = self.address(h, a, offset, bytes);
                (d, h.push(Op::Load(Access { bytes, signed, anywhere: false }, at, 0), self.ty(d)))
            }
            Insn::Store(bytes, x, a, offset) => {
                let at = self.address(h, a, offset, bytes);
                h.push(Op::Store(Access { bytes, signed: false, anywhere: false }, at, 0, h.get(x.into())), Rep::None);
                return Ok(Flow::Next);
            }
            Insn::Jump(t) => return Ok(Flow::Jump(t)),
            Insn::If(want, c, t) => {
                let (c, next) = (h.get(c.into()), h.pc() + 1);
                return Ok(if want { Flow::Branch(c, t, next) } else { Flow::Branch(c, next, t) });
            }
            Insn::Read(d, g) => (d, self.read(h, g, self.ty(d))),
            Insn::Write(x, g) => {
                self.write_global(h, x, g);
                return Ok(Flow::Next);
            }
            Insn::Guard(c, t) if self.program.often(self.index, h.pc()) => return Ok(Flow::Branch(h.get(c.into()), h.pc() + 1, t)),
            Insn::Guard(c, _) => {
                h.assume(Belief::Seldom(self.index, h.pc()));
                let fs = h.state();
                h.push(Op::Check(h.get(c.into()), true, fs), Rep::None);
                return Ok(Flow::Next);
            }
            Insn::Call(d, f, ref args) => {
                let args: Vec<V> = args.iter().map(|&a| h.get(a.into())).collect();
                let callee = Self { index: f, ..*self };
                if h.may_inline(&callee) {
                    self.link.room(h);
                    return Ok(Flow::Inline { callee, args, ret: d.into() });
                }
                let args = args.into_iter().map(|a| h.real(a)).collect::<Result<Vec<_>, _>>()?;
                (d, self.link.call(h, f, &args, d.into(), self.ty(d))?)
            }
            Insn::Return(a) => return Ok(Flow::Return(h.get(a.into()))),
            Insn::Trap | Insn::Throw(_) => return Ok(Self::trap(h)),
        };
        h.set(d.into(), v);
        Ok(Flow::Next)
    }
}
