//! The engine's bytecode as a language of its builder. Everything in it is an operation of the engine, so it has no nodes.

use core::mem::offset_of;

use crate::machine::Shared;
use crate::{Access, Binary, Compare, Context, Convert, Flow, Function, Here, Insn, Language, Module, Node, Op, R, Rep, Source, Step, V};

#[derive(Clone, Copy, Debug)]
pub(crate) enum NoNode {}

impl Node for NoNode {
    fn operands(&self, _: &mut dyn FnMut(V)) {
        match *self {}
    }

    fn operands_mut(&mut self, _: &mut dyn FnMut(&mut V)) {
        match *self {}
    }
}

#[derive(Debug)]
pub(crate) struct Plain;

impl Language for Plain {
    type Node = NoNode;
    type Func = u32;
    type Object = ();
}

/// A function to compile and what of the machine its code reads.
pub(crate) struct PlainFunction<'m> {
    pub(crate) module: &'m Module,
    pub(crate) index: u32,
    /// The address of the memory.
    pub(crate) memory: usize,
    /// Of `extern "C" fn(*mut Shared, function) -> word`, which takes its arguments from the context's values.
    pub(crate) call: usize,
}

type Cursor<'h, 'm> = Here<'h, PlainFunction<'m>>;

const WORD: Access = Access { bytes: 8, signed: false, anywhere: false };

impl PlainFunction<'_> {
    fn function(&self) -> &Function {
        &self.module.functions[self.index as usize]
    }

    fn ty(&self, r: R) -> Rep {
        self.function().registers[usize::from(r)]
    }

    /// Where the `i`-th argument or register is given.
    fn value_offset(i: usize) -> Result<i32, String> {
        if i < Context::VALUES { i32::try_from(offset_of!(Context, values) + 8 * i).map_err(|e| e.to_string()) } else { Err("too many registers to enter with".into()) }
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

    fn call(&self, h: &mut Cursor<'_, '_>, d: R, f: u32, args: &[R]) -> Result<(), String> {
        let cx = h.push(Op::Param(0), Rep::I64);
        for (i, &a) in args.iter().enumerate() {
            let mut x = h.get(a.into());
            if self.ty(a) != Rep::I64 {
                x = h.push(Op::Convert(Convert::Bits, x), Rep::I64);
            }
            h.push(Op::Store(WORD, cx, Self::value_offset(i)?, x), Rep::None);
        }
        let (code, f) = (h.push(Op::Bits(self.call as u64), Rep::I64), h.push(Op::Bits(f.into()), Rep::I64));
        let x = h.push(Op::Call(code, vec![cx, f]), self.ty(d));
        h.set(d.into(), x);
        // It has run: what goes on after a trap finds it noted there
        let fs = h.state_after();
        let trap = h.push(Op::Load(WORD, cx, i32::try_from(offset_of!(Shared, trap)).map_err(|e| e.to_string())?), Rep::I64);
        let none = h.push(Op::Bits(0), Rep::I64);
        let fine = h.push(Op::Compare(Compare::Eq, trap, none), Rep::Bool);
        h.push(Op::Check(fine, true, fs), Rep::None);
        Ok(())
    }
}

impl Source for PlainFunction<'_> {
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
        Step {
            reads: i.reads().map(usize::from).collect(),
            writes: i.result().map(usize::from).into_iter().collect(),
            targets: targets.into_iter().collect(),
            seldom: seldom.into_iter().collect(),
            next: i.goes_on(),
        }
    }

    fn enter(&self, h: &mut Cursor<'_, '_>) -> Result<(), String> {
        let f = self.function();
        let given = if h.pc() == 0 { usize::from(f.params) } else { f.registers.len() };
        let cx = h.push(Op::Param(0), Rep::I64);
        for (r, &ty) in f.registers.iter().enumerate() {
            if !h.is_live(r) {
                continue;
            }
            let v = if r < given {
                let word = h.push(Op::Load(WORD, cx, Self::value_offset(r)?), Rep::I64);
                if ty == Rep::I64 { word } else { h.push(Op::Convert(Convert::Bits, word), ty) }
            } else {
                h.push(Op::Bits(0), ty)
            };
            h.set(r, v);
        }
        Ok(())
    }

    fn translate(&self, h: &mut Cursor<'_, '_>) -> Result<Flow, String> {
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
                self.call(h, d, f, args)?;
                return Ok(Flow::Next);
            }
            Insn::Return(a) => {
                h.push(Op::Return(h.get(a.into())), Rep::None);
                return Ok(Flow::End);
            }
            Insn::Trap => {
                let fs = h.state();
                h.push(Op::Deopt(fs), Rep::None);
                return Ok(Flow::End);
            }
        };
        h.set(d.into(), v);
        Ok(Flow::Next)
    }
}
