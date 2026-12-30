//! A graph to an `llvm.func`: every instruction is an SSA value, a phi an argument of its block.

use core::mem::offset_of;

use mliruno::context::{BlockId, Ty, ValueId};
use mliruno::format::dialects::llvm::{FCmpPredicate, ICmpPredicate};
use mliruno::target::{ExitType, ExitValue};

use crate::graph::{Graph, Language};
use crate::op::{Access, B, Binary, Compare, Convert, Fs, Op, Overflowing, Rep, Unary, V};
use crate::order::Order;
use crate::unit::{self, Unit as Out};

/// What machine code shares with the runtime. Its address is the first word of every function; the embedder's own state can follow it.
#[repr(C)]
#[derive(Debug)]
pub struct Context {
    /// The instructions of the interpreter that may still run before the next poll; the runtime sets it to 0 to be asked soon.
    pub budget: i64,
    /// The exit machine code left by last: `Host::first` and its index.
    pub exit: u64,
    /// What it had in its values then ([`Left::word`](crate::Left::word)).
    pub values: [u64; Self::VALUES],
}

impl Context {
    pub const VALUES: usize = 2048;

    pub fn new(budget: i64) -> Self {
        Self { budget, exit: 0, values: [0; Self::VALUES] }
    }
}

/// The runtime's side. Both functions take the address of the context and give a word, by the C calling convention.
#[derive(Clone, Copy, Debug)]
pub struct Host {
    /// Goes on in the interpreter from `Context::exit`; what it gives is what the function returns, so a caller need not know which of the two ran.
    pub resume: usize,
    /// Asked when the budget is spent: 0 to go on.
    pub poll: usize,
    /// The number of the code's first exit.
    pub first: u64,
}

#[derive(Clone, Copy, Debug)]
enum Saved {
    Bits(u64),
    /// By the index of the machine code's value.
    At(usize),
}

/// A place where machine code goes back to the interpreter.
#[derive(Debug)]
pub struct Exit {
    /// The frames to go on with.
    pub state: Fs,
    /// What failed.
    pub inst: V,
    /// The state `inst` had before it was moved out of its loop.
    pub was: Option<Fs>,
    values: Vec<(V, Rep, Saved)>,
}

impl Exit {
    /// What the machine code writes to the context when it leaves here, as the `n`-th exit of its block.
    pub(crate) fn machine(&self, n: u32) -> mliruno::target::Exit {
        let written = self.values.iter().filter_map(|&(_, rep, saved)| if let Saved::At(i) = saved { Some((rep, i)) } else { None });
        written.fold(mliruno::target::Exit::new(n), |exit, (rep, i)| {
            let ty = match rep {
                Rep::Bool | Rep::None => ExitType::Int(1),
                Rep::I32 => ExitType::Int(32),
                Rep::I64 | Rep::Word => ExitType::Int(64),
                Rep::F32 => ExitType::Float(32),
                Rep::F64 => ExitType::Float(64),
            };
            let at = u32::try_from(offset_of!(Context, values) + 8 * i).expect("a context of less than 4 GB");
            exit.value(ExitValue::new(at, ty))
        })
    }

    /// The value `v`, which the exit's state reads: its bits, the high ones 0, and type.
    pub(crate) fn word(&self, machine: &mliruno::target::Exit, cx: &Context, v: V) -> Option<(u64, Rep)> {
        let i = self.values.binary_search_by_key(&v, |x| x.0).ok()?;
        let (_, rep, saved) = self.values[i];
        let word = match saved {
            Saved::Bits(x) => x,
            Saved::At(i) => cx.values[(machine.values()[i].offset() as usize - offset_of!(Context, values)) / 8],
        };
        Some((word, rep))
    }
}

type Lowering<T> = Result<T, String>;

/// A block to go to, with its arguments.
type Edge = (BlockId, Vec<ValueId>);

pub(crate) struct Lower<'g, 'c, L: Language> {
    g: &'g Graph<L>,
    host: &'g Host,
    out: Out<'c>,
    params: Vec<ValueId>,
    /// The first parameter as a pointer.
    context: ValueId,
    values: Vec<Option<ValueId>>,
    /// The block each reached block of the graph starts as.
    blocks: Vec<Option<BlockId>>,
    /// The blocks that seldom run, in order: they come last.
    aside: Vec<BlockId>,
    exits: Vec<(Exit, BlockId)>,
}

impl<'g, 'c, L: Language> Lower<'g, 'c, L> {
    pub fn run(g: &'g Graph<L>, params: usize, host: &'g Host, mut out: Out<'c>) -> Lowering<(Out<'c>, Vec<Exit>)> {
        let params = out.function("f", params);
        let context = out.pointer(*params.first().ok_or("a function without a context")?);
        let mut me = Self { g, host, out, params, context, values: vec![None; g.insts.len()], blocks: vec![None; g.blocks.len()], aside: Vec::new(), exits: Vec::new() };
        let order = Order::new(g);
        for &b in &order.blocks[1..] {
            let block = me.out.block();
            me.blocks[b as usize] = Some(block);
            for &v in &g.block(b).insts {
                if !matches!(g.inst(v).op, Op::Phi(_)) {
                    break;
                }
                me.values[v as usize] = Some(me.out.argument(block, Self::ty(g.inst(v).rep)?));
            }
        }
        // In an order in which a value is there before its uses; they lie as the embedder made them
        let mut laid: Vec<Vec<BlockId>> = vec![Vec::new(); g.blocks.len()];
        for &b in &order.blocks {
            if let Some(block) = me.blocks[b as usize] {
                me.out.start(block);
            }
            let first = me.out.at();
            laid[b as usize].push(first);
            for &v in &g.block(b).insts {
                if let Some(x) = me.inst(b, v, &mut laid[b as usize])? {
                    me.values[v as usize] = Some(x);
                }
            }
        }
        me.leave()?;
        let (hot, cold): (Vec<_>, Vec<_>) = (0..).zip(laid).partition(|&(b, _)| !g.block(b).cold);
        let all = hot.into_iter().chain(cold).flat_map(|(_, x)| x).chain(core::mem::take(&mut me.aside)).collect::<Vec<_>>();
        me.out.lay_out(&all);
        Ok((me.out, me.exits.into_iter().map(|(e, _)| e).collect()))
    }

    // ---- exits ----

    /// The block that goes back to the interpreter with `fs` for `v`.
    fn exit(&mut self, fs: Fs, v: V) -> BlockId {
        let was = self.g.hoisted.iter().find(|(x, _)| *x == v).map(|x| x.1);
        let block = self.out.block();
        self.exits.push((Exit { state: fs, inst: v, was, values: Vec::new() }, block));
        block
    }

    fn leave(&mut self) -> Lowering<()> {
        if self.exits.is_empty() {
            return Ok(());
        }
        let leave = self.out.block();
        for i in 0..self.exits.len() {
            let (exit, block) = &self.exits[i];
            self.out.start(*block);
            self.aside.push(*block);
            let mut read = Vec::new();
            self.g.state(exit.state).values(|v| read.push(v));
            read.sort_unstable();
            read.dedup();
            let mut values = Vec::with_capacity(read.len());
            let mut at = 0;
            for v in read {
                let inst = self.g.inst(v);
                let saved = if let Op::Bits(x) = inst.op {
                    Saved::Bits(x)
                } else {
                    if at == Context::VALUES {
                        return Err("a frame state with too many values".into());
                    }
                    let word = self.word(v)?;
                    self.set_field(offset_of!(Context, values) + 8 * at, word)?;
                    at += 1;
                    Saved::At(at - 1)
                };
                values.push((v, inst.rep, saved));
            }
            self.exits[i].0.values = values;
            let id = self.int(Rep::I64, self.host.first + i as u64);
            self.set_field(offset_of!(Context, exit), id)?;
            self.out.br(leave, Vec::new());
        }
        self.out.start(leave);
        self.aside.push(leave);
        let x = self.call(self.host.resume);
        self.out.ret(x);
        Ok(())
    }

    /// Goes on when `c` is `want`, else to `other`.
    fn unless(&mut self, c: ValueId, want: bool, other: BlockId, laid: &mut Vec<BlockId>) {
        let on = self.out.block();
        let (yes, no) = if want { (on, other) } else { (other, on) };
        self.out.cond_br(c, (yes, Vec::new()), (no, Vec::new()));
        self.out.start(on);
        laid.push(on);
    }

    // ---- values ----

    fn value(&self, v: V) -> Lowering<ValueId> {
        self.values[v as usize].ok_or_else(|| format!("v{v} has no value"))
    }

    fn rep(&self, v: V) -> Rep {
        self.g.inst(v).rep
    }

    fn ty(rep: Rep) -> Lowering<Ty> {
        Ok(match rep {
            Rep::I32 => Ty::I32,
            Rep::I64 | Rep::Word => Ty::I64,
            Rep::F32 => Ty::F32,
            Rep::F64 => Ty::F64,
            Rep::Bool => Ty::I1,
            Rep::None => return Err("an instruction without a value where one is needed".into()),
        })
    }

    fn is_float(rep: Rep) -> bool {
        matches!(rep, Rep::F32 | Rep::F64)
    }

    /// The integer type of the width of `rep`.
    fn integer(rep: Rep) -> Rep {
        match rep {
            Rep::F32 => Rep::I32,
            Rep::F64 | Rep::Word => Rep::I64,
            r => r,
        }
    }

    #[expect(clippy::cast_possible_truncation, reason = "the low half is what is wanted")]
    fn int(&mut self, rep: Rep, bits: u64) -> ValueId {
        if rep == Rep::I32 { self.out.int(Ty::I32, (bits as u32).cast_signed().into()) } else { self.out.int(Ty::I64, bits.cast_signed()) }
    }

    fn constant(&mut self, rep: Rep, bits: u64) -> Lowering<ValueId> {
        match rep {
            Rep::Bool => {
                let (x, zero) = (self.int(Rep::I32, bits & 1), self.int(Rep::I32, 0));
                Ok(self.out.icmp(ICmpPredicate::Ne, x, zero))
            }
            rep => {
                let x = self.int(Self::integer(rep), bits);
                if Self::is_float(rep) { Ok(self.out.convert(unit::Convert::Bits, x, Self::ty(rep)?)) } else { Ok(x) }
            }
        }
    }

    /// The bits of `x` at another type.
    fn bits(&mut self, x: ValueId, from: Rep, to: Rep) -> Lowering<ValueId> {
        let (fi, ti) = (Self::integer(from), Self::integer(to));
        let mut x = if from == Rep::F32 || from == Rep::F64 { self.out.convert(unit::Convert::Bits, x, Self::ty(fi)?) } else { x };
        x = match (fi, ti) {
            _ if fi == ti => x,
            (Rep::I64, Rep::I32) => self.out.convert(unit::Convert::Trunc, x, Ty::I32),
            (Rep::Bool | Rep::I32, Rep::I32 | Rep::I64) => self.out.convert(unit::Convert::ZExt, x, Self::ty(ti)?),
            (_, Rep::Bool) => {
                let (one, zero) = (self.int(fi, 1), self.int(fi, 0));
                let low = self.out.binary(unit::Binary::And, x, one);
                self.out.icmp(ICmpPredicate::Ne, low, zero)
            }
            _ => return Err(format!("the bits of {from:?} as {to:?}")),
        };
        if Self::is_float(to) { Ok(self.out.convert(unit::Convert::Bits, x, Self::ty(to)?)) } else { Ok(x) }
    }

    /// The value `v` as a word.
    fn word(&mut self, v: V) -> Lowering<ValueId> {
        self.bits(self.value(v)?, self.rep(v), Rep::I64)
    }

    // ---- memory and calls ----

    fn field(&mut self, offset: usize, volatile: bool) -> Lowering<ValueId> {
        let p = self.out.offset(self.context, i32::try_from(offset).map_err(|e| e.to_string())?);
        Ok(self.out.load(p, Ty::I64, volatile))
    }

    fn set_field(&mut self, offset: usize, x: ValueId) -> Lowering<()> {
        let p = self.out.offset(self.context, i32::try_from(offset).map_err(|e| e.to_string())?);
        self.out.store(x, p);
        Ok(())
    }

    /// Calls a function of the host.
    fn call(&mut self, address: usize) -> ValueId {
        let f = self.int(Rep::I64, address as u64);
        let f = self.out.pointer(f);
        self.out.call(f, &[self.params[0]])
    }

    fn address(&mut self, base: V, offset: i32) -> Lowering<ValueId> {
        let p = self.word(base)?;
        let p = if p == self.params[0] { self.context } else { self.out.pointer(p) };
        Ok(self.out.offset(p, offset))
    }

    /// The type of `access` in memory, of a value of type `rep`.
    fn memory(access: Access, rep: Rep) -> Lowering<Ty> {
        Ok(match (access.bytes, rep) {
            (4, Rep::F32) | (8, Rep::F64 | Rep::I64 | Rep::Word) => Self::ty(rep)?,
            (1, Rep::I32 | Rep::I64 | Rep::Bool) => Ty::I8,
            (2, Rep::I32 | Rep::I64) => Ty::I16,
            (4, Rep::I32 | Rep::I64) => Ty::I32,
            (n, _) => return Err(format!("{rep:?} in {n} bytes")),
        })
    }

    fn load(&mut self, access: Access, p: V, offset: i32, rep: Rep) -> Lowering<ValueId> {
        let (memory, wide) = (Self::memory(access, rep)?, if rep == Rep::Bool { Rep::I32 } else { rep });
        let p = self.address(p, offset)?;
        let mut x = self.out.load(p, memory, false);
        if memory != Self::ty(wide)? {
            x = self.out.convert(if access.signed { unit::Convert::SExt } else { unit::Convert::ZExt }, x, Self::ty(wide)?);
        }
        if rep == Rep::Bool { self.bits(x, wide, rep) } else { Ok(x) }
    }

    fn store(&mut self, access: Access, p: V, offset: i32, x: V) -> Lowering<()> {
        let rep = self.rep(x);
        let memory = Self::memory(access, rep)?;
        let mut x = self.value(x)?;
        if rep == Rep::Bool {
            x = self.bits(x, rep, Rep::I32)?;
        }
        if memory != self.out.ty(x) {
            x = self.out.convert(unit::Convert::Trunc, x, memory);
        }
        let p = self.address(p, offset)?;
        self.out.store(x, p);
        Ok(())
    }

    // ---- instructions ----

    /// The successor `t` of block `from`, with the arguments it takes from there: `nth` is 1 for the second way of a branch.
    fn edge(&mut self, from: B, t: B, nth: usize) -> Lowering<Edge> {
        let block = self.blocks[t as usize].ok_or("a jump to the entry")?;
        let ways: Vec<usize> = self.g.block(t).preds.iter().enumerate().filter(|(_, p)| **p == from).map(|x| x.0).collect();
        let at = *ways.get(nth).or(ways.first()).ok_or_else(|| format!("b{from} is not before b{t}"))?;
        let mut args = Vec::new();
        for &v in &self.g.block(t).insts {
            let Op::Phi(inputs) = &self.g.inst(v).op else { break };
            args.push(self.value(inputs[at])?);
        }
        Ok((block, args))
    }

    fn inst(&mut self, b: B, v: V, laid: &mut Vec<BlockId>) -> Lowering<Option<ValueId>> {
        let g = self.g;
        let rep = self.rep(v);
        Ok(Some(match &g.inst(v).op {
            Op::Phi(_) => return Ok(None),
            Op::Bits(x) => self.constant(rep, *x)?,
            Op::Param(i) => {
                let x = *self.params.get(*i as usize).ok_or_else(|| format!("no parameter {i}"))?;
                self.bits(x, Rep::I64, rep)?
            }
            Op::Binary(op, a, b) => self.binary(*op, *a, *b)?,
            Op::Overflowing(op, a, b, fs) => {
                let (x, over) = self.overflowing(*op, *a, *b)?;
                let exit = self.exit(*fs, v);
                self.unless(over, false, exit, laid);
                x
            }
            Op::Unary(op, a) => self.unary(*op, *a)?,
            Op::Compare(op, a, b) => self.compare(*op, *a, *b)?,
            Op::Convert(op, a) => self.convert(*op, *a, rep)?,
            Op::Select(c, a, b) => {
                let (c, a, b) = (self.value(*c)?, self.value(*a)?, self.value(*b)?);
                if rep == Rep::Bool {
                    // As `i1` it may be taken for a condition in two parts, and on x86 mliruno can then leave a compare that nothing selects
                    let (a, b) = (self.bits(a, rep, Rep::I32)?, self.bits(b, rep, Rep::I32)?);
                    let x = self.out.select(c, a, b);
                    let zero = self.int(Rep::I32, 0);
                    self.out.icmp(ICmpPredicate::Ne, x, zero)
                } else {
                    self.out.select(c, a, b)
                }
            }
            Op::Load(access, p, offset) => self.load(*access, *p, *offset, rep)?,
            Op::Store(access, p, offset, x) => {
                self.store(*access, *p, *offset, *x)?;
                return Ok(None);
            }
            Op::Check(c, want, fs) => {
                let c = self.value(*c)?;
                let exit = self.exit(*fs, v);
                self.unless(c, *want, exit, laid);
                return Ok(None);
            }
            Op::Call(f, args) => {
                let f = self.address(*f, 0)?;
                let args = args.iter().map(|&x| self.word(x)).collect::<Lowering<Vec<_>>>()?;
                let x = self.out.call(f, &args);
                if rep == Rep::None {
                    return Ok(None);
                }
                self.bits(x, Rep::I64, rep)?
            }
            Op::Charge(n) => {
                let (left, n) = (self.field(offset_of!(Context, budget), false)?, self.int(Rep::I64, u64::from(*n)));
                let left = self.out.binary(unit::Binary::Sub, left, n);
                self.set_field(offset_of!(Context, budget), left)?;
                return Ok(None);
            }
            Op::Poll(fs) => {
                self.poll(*fs, v, laid)?;
                return Ok(None);
            }
            Op::Language(n) => return Err(format!("{n:?} is not expanded")),
            Op::Jump(t) => {
                let (t, args) = self.edge(b, *t, 0)?;
                self.out.br(t, args);
                return Ok(None);
            }
            Op::Branch(c, x, y) => {
                let c = self.value(*c)?;
                let (x, y) = (self.edge(b, *x, 0)?, self.edge(b, *y, 1)?);
                self.out.cond_br(c, x, y);
                return Ok(None);
            }
            Op::Return(x) => {
                let x = self.word(*x)?;
                self.out.ret(x);
                return Ok(None);
            }
            Op::Deopt(fs) => {
                let exit = self.exit(*fs, v);
                self.out.br(exit, Vec::new());
                return Ok(None);
            }
        }))
    }

    fn poll(&mut self, fs: Fs, v: V, laid: &mut Vec<BlockId>) -> Lowering<()> {
        // Somebody else may have written it
        let (left, zero) = (self.field(offset_of!(Context, budget), true)?, self.int(Rep::I64, 0));
        let spent = self.out.icmp(ICmpPredicate::Sle, left, zero);
        let (ask, exit) = (self.out.block(), self.exit(fs, v));
        self.unless(spent, false, ask, laid);
        let on = self.out.at();
        self.out.start(ask);
        self.aside.push(ask);
        let answer = self.call(self.host.poll);
        let zero = self.int(Rep::I64, 0);
        let go = self.out.icmp(ICmpPredicate::Eq, answer, zero);
        self.out.cond_br(go, (on, Vec::new()), (exit, Vec::new()));
        self.out.start(on);
        Ok(())
    }

    fn binary(&mut self, op: Binary, a: V, b: V) -> Lowering<ValueId> {
        use unit::Binary as M;
        let rep = self.rep(a);
        let (x, y) = (self.value(a)?, self.value(b)?);
        let float = Self::is_float(rep);
        let m = match op {
            Binary::Add => [M::Add, M::FAdd],
            Binary::Sub => [M::Sub, M::FSub],
            Binary::Mul => [M::Mul, M::FMul],
            Binary::Div => [M::DivS, M::FDiv],
            Binary::Min | Binary::Max if !float => {
                let less = self.out.icmp(ICmpPredicate::Slt, x, y);
                let (x, y) = if op == Binary::Min { (x, y) } else { (y, x) };
                return Ok(self.out.select(less, x, y));
            }
            Binary::Min => [M::Minimum; 2],
            Binary::Max => [M::Maximum; 2],
            Binary::CopySign if float => {
                let it = Self::integer(rep);
                let (x, y) = (self.bits(x, rep, it)?, self.bits(y, rep, it)?);
                let (magnitude, sign) = (self.int(it, !Self::sign(it)), self.int(it, Self::sign(it)));
                let (x, y) = (self.out.binary(M::And, x, magnitude), self.out.binary(M::And, y, sign));
                let x = self.out.binary(M::Or, x, y);
                return self.bits(x, it, rep);
            }
            _ if float => return Err(format!("{op:?} of {rep:?}")),
            Binary::DivU => [M::DivU; 2],
            Binary::Rem => [M::RemS; 2],
            Binary::RemU => [M::RemU; 2],
            Binary::And => [M::And; 2],
            Binary::Or => [M::Or; 2],
            Binary::Xor => [M::Xor; 2],
            Binary::Shl | Binary::Shr | Binary::ShrU => {
                let n = self.count(b, rep, false)?;
                let m = match op {
                    Binary::Shl => M::Shl,
                    Binary::Shr => M::ShrS,
                    _ => M::ShrU,
                };
                return Ok(self.out.binary(m, x, n));
            }
            Binary::Rotl | Binary::Rotr => {
                let left = op == Binary::Rotl;
                let (l, r) = (self.count(b, rep, !left)?, self.count(b, rep, left)?);
                let (l, r) = (self.out.binary(M::Shl, x, l), self.out.binary(M::ShrU, x, r));
                return Ok(self.out.binary(M::Or, l, r));
            }
            Binary::CopySign => return Err(format!("{op:?} of {rep:?}")),
        };
        Ok(self.out.binary(m[usize::from(float)], x, y))
    }

    fn sign(integer: Rep) -> u64 {
        if integer == Rep::I32 { 1 << 31 } else { 1 << 63 }
    }

    /// The shift count `y`, or the width minus it, modulo the width.
    fn count(&mut self, y: V, rep: Rep, back: bool) -> Lowering<ValueId> {
        let mask = if rep == Rep::I32 { 31 } else { 63 };
        if let Op::Bits(k) = self.g.inst(y).op {
            return Ok(self.int(rep, if back { k.wrapping_neg() } else { k } & mask));
        }
        let mut n = self.value(y)?;
        if back {
            let zero = self.int(rep, 0);
            n = self.out.binary(unit::Binary::Sub, zero, n);
        }
        let mask = self.int(rep, mask);
        Ok(self.out.binary(unit::Binary::And, n, mask))
    }

    /// The result, and whether it does not fit.
    fn overflowing(&mut self, op: Overflowing, a: V, b: V) -> Lowering<(ValueId, ValueId)> {
        use unit::Binary as M;
        let rep = self.rep(a);
        let (a, b) = (self.value(a)?, self.value(b)?);
        let m = match op {
            Overflowing::Add => M::Add,
            Overflowing::Sub => M::Sub,
            Overflowing::Mul => M::Mul,
        };
        match rep {
            Rep::I32 => {
                let (a, b) = (self.out.convert(unit::Convert::SExt, a, Ty::I64), self.out.convert(unit::Convert::SExt, b, Ty::I64));
                let wide = self.out.binary(m, a, b);
                let x = self.out.convert(unit::Convert::Trunc, wide, Ty::I32);
                let back = self.out.convert(unit::Convert::SExt, x, Ty::I64);
                Ok((x, self.out.icmp(ICmpPredicate::Ne, back, wide)))
            }
            // The sign is wrong: of a sum, neither operand's; of a difference, not `a`'s, and `b` has the other
            Rep::I64 if op != Overflowing::Mul => {
                let x = self.out.binary(m, a, b);
                let from_a = self.out.binary(M::Xor, a, x);
                let from_b = if op == Overflowing::Add { self.out.binary(M::Xor, b, x) } else { self.out.binary(M::Xor, a, b) };
                let (both, zero) = (self.out.binary(M::And, from_a, from_b), self.int(rep, 0));
                Ok((x, self.out.icmp(ICmpPredicate::Slt, both, zero)))
            }
            Rep::I64 => {
                let x = self.out.binary(M::Mul, a, b);
                let (high, sign) = (self.high(a, b), self.int(rep, 63));
                let sign = self.out.binary(M::ShrS, x, sign);
                Ok((x, self.out.icmp(ICmpPredicate::Ne, high, sign)))
            }
            _ => Err(format!("overflowing {op:?} of {rep:?}")),
        }
    }

    /// The high half of the product of two signed 64-bit integers, from those of their halves: no op of `llvm` gives it.
    fn high(&mut self, a: ValueId, b: ValueId) -> ValueId {
        use unit::Binary as M;
        let (half, low) = (self.int(Rep::I64, 32), self.int(Rep::I64, 0xFFFF_FFFF));
        let out = &mut self.out;
        let (a0, a1) = (out.binary(M::And, a, low), out.binary(M::ShrS, a, half));
        let (b0, b1) = (out.binary(M::And, b, low), out.binary(M::ShrS, b, half));
        let (x, y, z, w) = (out.binary(M::Mul, a0, b0), out.binary(M::Mul, a1, b0), out.binary(M::Mul, a0, b1), out.binary(M::Mul, a1, b1));
        let carry = out.binary(M::ShrU, x, half);
        let t = out.binary(M::Add, y, carry);
        let (t0, t1) = (out.binary(M::And, t, low), out.binary(M::ShrS, t, half));
        let u = out.binary(M::Add, t0, z);
        let u = out.binary(M::ShrS, u, half);
        let sum = out.binary(M::Add, w, t1);
        out.binary(M::Add, sum, u)
    }

    fn compare(&mut self, op: Compare, a: V, b: V) -> Lowering<ValueId> {
        let rep = self.rep(a);
        let (mut x, mut y) = (self.value(a)?, self.value(b)?);
        if Self::is_float(rep) {
            let p = match op {
                Compare::Eq => FCmpPredicate::Oeq,
                Compare::Ne => FCmpPredicate::Une,
                Compare::Lt => FCmpPredicate::Olt,
                Compare::Le => FCmpPredicate::Ole,
                Compare::LtU | Compare::LeU => return Err(format!("{op:?} of {rep:?}")),
            };
            return Ok(self.out.fcmp(p, x, y));
        }
        if rep == Rep::Bool {
            (x, y) = (self.bits(x, rep, Rep::I32)?, self.bits(y, rep, Rep::I32)?);
        }
        let p = match op {
            Compare::Eq => ICmpPredicate::Eq,
            Compare::Ne => ICmpPredicate::Ne,
            Compare::Lt => ICmpPredicate::Slt,
            Compare::LtU => ICmpPredicate::Ult,
            Compare::Le => ICmpPredicate::Sle,
            Compare::LeU => ICmpPredicate::Ule,
        };
        Ok(self.out.icmp(p, x, y))
    }

    fn unary(&mut self, op: Unary, a: V) -> Lowering<ValueId> {
        use unit::Binary as M;
        use unit::Unary as U;
        let rep = self.rep(a);
        let x = self.value(a)?;
        let float = Self::is_float(rep);
        let it = Self::integer(rep);
        Ok(match op {
            Unary::Neg | Unary::Abs if float => {
                // On the bits: a NaN keeps its payload
                let i = self.bits(x, rep, it)?;
                let (m, mask) = if op == Unary::Neg { (M::Xor, Self::sign(it)) } else { (M::And, !Self::sign(it)) };
                let mask = self.int(it, mask);
                let i = self.out.binary(m, i, mask);
                self.bits(i, it, rep)?
            }
            Unary::Neg | Unary::Abs => {
                let zero = self.int(rep, 0);
                let minus = self.out.binary(M::Sub, zero, x);
                if op == Unary::Neg {
                    return Ok(minus);
                }
                let negative = self.out.icmp(ICmpPredicate::Slt, x, zero);
                self.out.select(negative, minus, x)
            }
            Unary::Sqrt if float => self.out.unary(U::Sqrt, x),
            Unary::Ceil if float => self.out.unary(U::Ceil, x),
            Unary::Floor if float => self.out.unary(U::Floor, x),
            Unary::Trunc if float => self.out.unary(U::Trunc, x),
            Unary::Nearest if float => self.out.unary(U::RoundEven, x),
            Unary::Clz if !float => self.out.unary(U::Clz, x),
            Unary::Ctz if !float => self.out.unary(U::Ctz, x),
            Unary::Popcnt if !float => self.popcount(x, rep),
            Unary::Sext8 | Unary::Sext16 | Unary::Sext32 if !float => {
                let narrow = match op {
                    Unary::Sext8 => Ty::I8,
                    Unary::Sext16 => Ty::I16,
                    _ if rep == Rep::I32 => return Ok(x),
                    _ => Ty::I32,
                };
                let low = self.out.convert(unit::Convert::Trunc, x, narrow);
                self.out.convert(unit::Convert::SExt, low, Self::ty(rep)?)
            }
            _ => return Err(format!("{op:?} of {rep:?}")),
        })
    }

    /// The set bits of `x`, in a few shifts and masks: A64 has no scalar `cnt`.
    fn popcount(&mut self, x: ValueId, rep: Rep) -> ValueId {
        use unit::Binary as M;
        let step = |me: &mut Self, m, x, k| {
            let k = me.int(rep, k);
            me.out.binary(m, x, k)
        };
        let pairs = step(self, M::ShrU, x, 1);
        let pairs = step(self, M::And, pairs, 0x5555_5555_5555_5555);
        let x = self.out.binary(M::Sub, x, pairs);
        let (low, high) = (step(self, M::And, x, 0x3333_3333_3333_3333), step(self, M::ShrU, x, 2));
        let high = step(self, M::And, high, 0x3333_3333_3333_3333);
        let x = self.out.binary(M::Add, low, high);
        let high = step(self, M::ShrU, x, 4);
        let x = self.out.binary(M::Add, x, high);
        let x = step(self, M::And, x, 0x0F0F_0F0F_0F0F_0F0F);
        let x = step(self, M::Mul, x, 0x0101_0101_0101_0101);
        step(self, M::ShrU, x, if rep == Rep::I32 { 24 } else { 56 })
    }

    fn convert(&mut self, op: Convert, a: V, to: Rep) -> Lowering<ValueId> {
        use unit::Convert as M;
        let from = self.rep(a);
        let x = self.value(a)?;
        let (ff, tf) = (Self::is_float(from), Self::is_float(to));
        let m = match op {
            Convert::Bits => return self.bits(x, from, to),
            Convert::Sext if from == Rep::I32 && to == Rep::I64 => M::SExt,
            Convert::IntToFloat if !ff && tf => M::SignedToFloat,
            Convert::UintToFloat if !ff && tf => M::UnsignedToFloat,
            Convert::FloatToInt | Convert::FloatToUint if ff && !tf => return self.saturate(x, from, to, op == Convert::FloatToInt),
            Convert::Float if from == Rep::F64 && to == Rep::F32 => M::FloatTrunc,
            Convert::Float if from == Rep::F32 && to == Rep::F64 => M::FloatExt,
            _ => return Err(format!("{op:?} of {from:?} to {to:?}")),
        };
        Ok(self.out.convert(m, x, Self::ty(to)?))
    }

    /// The float `x` truncated to an integer: 0 for a NaN and the nearest bound for what does not fit. It is clamped as a float first, so that the result
    /// is right however the conversion is selected.
    #[expect(clippy::cast_possible_truncation, reason = "powers of two, which are exact in either type")]
    fn saturate(&mut self, x: ValueId, from: Rep, to: Rep, signed: bool) -> Lowering<ValueId> {
        let magnitude: u32 = if to == Rep::I32 { 32 } else { 64 } - u32::from(signed);
        let high = 2f64.powi(magnitude.cast_signed());
        let min = if signed { -high } else { 0.0 };
        let single = from == Rep::F32;
        let bits = |v: f64| if single { u64::from((v as f32).to_bits()) } else { v.to_bits() };
        // The largest float below the bound
        let max = if single { f64::from((high as f32).next_down()) } else { high.next_down() };
        let (zero, min, max) = (self.constant(from, 0)?, self.constant(from, bits(min))?, self.constant(from, bits(max))?);
        let nan = self.out.fcmp(FCmpPredicate::Uno, x, x);
        let y = self.out.select(nan, zero, x);
        let below = self.out.fcmp(FCmpPredicate::Olt, y, min);
        let y = self.out.select(below, min, y);
        let above = self.out.fcmp(FCmpPredicate::Ogt, y, max);
        let r = self.out.convert(if signed { unit::Convert::FloatToSigned } else { unit::Convert::FloatToUnsigned }, y, Self::ty(to)?);
        let top = self.int(to, u64::MAX >> (64 - magnitude));
        Ok(self.out.select(above, top, r))
    }
}
