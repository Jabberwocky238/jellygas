//! The engine's bytecode as a language of its builder. Everything in it is an operation of the engine, so it has no nodes.

use crate::build::Here;
use crate::bytecode::{Function, Insn, Module, R};
use crate::engine::Link;
use crate::graph::Language;
use crate::op::{Access, Binary, Compare, Convert, Node, Op, Rep, V};
use crate::source::{Flow, Source, Step};

#[derive(Clone, Copy, Debug)]
pub enum NoNode {}

impl Node for NoNode {
    fn operands(&self, _: &mut dyn FnMut(V)) {
        match *self {}
    }

    fn operands_mut(&mut self, _: &mut dyn FnMut(&mut V)) {
        match *self {}
    }
}

#[derive(Debug)]
pub struct Plain;

impl Language for Plain {
    type Node = NoNode;
    type Func = u32;
    type Object = ();
}

/// A function to compile and what of the machine its code reads.
#[derive(Clone, Copy, Debug)]
pub struct PlainFunction<'m> {
    module: &'m Module,
    index: u32,
    /// The address of the memory.
    memory: usize,
    link: Link,
}

type Cursor<'h, 'm> = Here<'h, PlainFunction<'m>>;

impl<'m> PlainFunction<'m> {
    pub(crate) fn new(module: &'m Module, index: u32, memory: usize, link: Link) -> Self {
        Self { module, index, memory, link }
    }

    fn function(&self) -> &Function {
        &self.module.functions[self.index as usize]
    }

    fn ty(&self, r: R) -> Rep {
        self.function().registers[usize::from(r)]
    }

    /// The address of an access; it goes back, to trap, when a byte of it is outside.
    fn address(&self, h: &mut Cursor<'_, '_>, a: R, offset: u32, bytes: u8) -> V {
        let fs = h.state();
        let a = h.push(Op::Convert(Convert::Bits, h.get(a.into())), Rep::I64);
        let last = i64::from(self.module.memory) - i64::from(offset) - i64::from(bytes);
        let inside = if last < 0 {
            h.push(Op::Bits(0), Rep::Bool)
        } else {
            let last = h.push(Op::Bits(last.cast_unsigned()), Rep::I64);
            h.push(Op::Compare(Compare::LeU, a, last), Rep::Bool)
        };
        h.push(Op::Check(inside, true, fs), Rep::None);
        let base = h.push(Op::Bits(self.memory as u64 + u64::from(offset)), Rep::I64);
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
    type Fact = core::convert::Infallible;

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
        let (targets, seldom) = if matches!(i, Insn::Guard(..) | Insn::Try(..)) { (None, i.target()) } else { (i.target(), None) };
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

    fn translate(&self, h: &mut Cursor<'_, 'm>) -> Result<Flow<Self>, String> {
        let insn = &self.function().code[h.pc() as usize];
        let (d, v) = match *insn {
            Insn::Const(d, x) => (d, h.push(Op::Bits(x), self.ty(d))),
            Insn::Move(d, a) => (d, h.get(a.into())),
            Insn::Select(d, c, a, b) => (d, h.push(Op::Select(h.get(c.into()), h.get(a.into()), h.get(b.into())), self.ty(d))),
            Insn::Binary(op, d, a, b) => {
                let (ty, a, b) = (self.ty(d), h.get(a.into()), h.get(b.into()));
                let divides = ty.is_integer() && matches!(op, Binary::Div | Binary::DivU | Binary::Rem | Binary::RemU);
                (d, if divides { Self::divide(h, op, ty, a, b) } else { h.push(Op::Binary(op, a, b), ty) })
            }
            Insn::Try(op, d, a, b, _) => {
                let fs = h.state();
                (d, h.push(Op::Overflowing(op, h.get(a.into()), h.get(b.into()), fs), self.ty(d)))
            }
            Insn::Unary(op, d, a) => (d, h.push(Op::Unary(op, h.get(a.into())), self.ty(d))),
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
            Insn::Guard(c, _) => {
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
                (d, self.link.call(h, f, &args, self.ty(d))?)
            }
            Insn::Return(a) => return Ok(Flow::Return(h.get(a.into()))),
            Insn::Trap | Insn::Throw(_) => {
                let fs = h.state();
                h.push(Op::Deopt(fs), Rep::None);
                return Ok(Flow::End);
            }
        };
        h.set(d.into(), v);
        Ok(Flow::Next)
    }
}
