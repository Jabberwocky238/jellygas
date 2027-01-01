//! A graph to an `llvm.func`: every instruction is an SSA value, a phi an argument of its block.

use core::mem::offset_of;
use std::collections::BTreeMap;

use mliruno::context::{BlockId, Ty, ValueId};
use mliruno::format::dialects::llvm::{FCmpPredicate, ICmpPredicate};
use mliruno::target::{ExitType, ExitValue};

use crate::graph::{Graph, Language};
use crate::op::{Access, B, Binary, Compare, Convert, Effect, Fs, Op, Overflowing, Rep, Unary, V};
use crate::order::Order;
use crate::unit::Unit as Out;

/// What machine code shares with the runtime. Its address is the first word of every function.
#[repr(C)]
#[derive(Debug)]
pub struct Context<T = ()> {
    /// The instructions of the interpreter that may still run before the next poll; the runtime sets it to 0 to be asked soon.
    pub budget: i64,
    /// The exit machine code left by last: `Host::first` and its index.
    pub exit: u64,
    /// Not 0 when machine code is not to go on after a call that may throw (`Op::Call`). What is called sets it last, and who takes it clears it: the one
    /// that goes on from the exit, or that called machine code and does not pass it on.
    pub thrown: u64,
    /// The least address on the stack a frame may be at (`Op::Room`): what is called from there has to do with what is below. 0 when nobody asks. The
    /// runtime sets it, and only while machine code waits for it.
    pub floor: u64,
    /// What the runtime has for its own functions and nodes; near the start, where machine code gets at it with one instruction.
    pub own: T,
    /// What it had in its values then ([`Left::word`](crate::Left::word)).
    pub values: [u64; VALUES],
}

const VALUES: usize = 2048;

impl<T> Context<T> {
    pub const VALUES: usize = VALUES;
    /// Where the values are ([`Host::values`]).
    pub const AT: usize = offset_of!(Self, values);

    pub fn with(budget: i64, own: T) -> Self {
        Self { budget, exit: 0, thrown: 0, floor: 0, own, values: [0; VALUES] }
    }
}

impl Context {
    pub fn new(budget: i64) -> Self {
        Self::with(budget, ())
    }
}

/// The runtime's side. Both functions take the address of the context first and give a word; they are [`native_fn!`](crate::native_fn)s.
#[derive(Clone, Copy, Debug)]
pub struct Host {
    /// Goes on in the interpreter from `Context::exit`; what it gives is what the function returns, so a caller need not know which of the two ran. It also
    /// takes the address of the words the function has [reserved](crate::Graph::reserve), or 0.
    pub resume: usize,
    /// Asked when the budget is spent: 0 to go on.
    pub poll: usize,
    /// The number of the code's first exit.
    pub first: u64,
    /// Where the values are in the context: [`Context::AT`].
    pub values: usize,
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
    /// What the code that left had run and not charged: who goes on takes it from the budget.
    pub owed: u32,
    /// What failed; of several that share the exit, the first.
    pub inst: V,
    /// What was noted of it ([`Graph::note`](crate::Graph::note)), or 0.
    pub why: u32,
    /// The state `inst` had before it was moved out of its loop.
    pub was: Option<Fs>,
    values: Vec<(V, Rep, Saved)>,
}

impl Exit {
    /// What the machine code writes to the context when it leaves here, as the `n`-th exit of its block; the values are at `base` there.
    pub(crate) fn machine(&self, n: u32, base: usize) -> mliruno::target::Exit {
        let written = self.values.iter().filter_map(|&(_, rep, saved)| if let Saved::At(i) = saved { Some((rep, i)) } else { None });
        written.fold(mliruno::target::Exit::new(n), |exit, (rep, i)| {
            let ty = match rep {
                Rep::Bool | Rep::None => ExitType::Int(1),
                Rep::I32 => ExitType::Int(32),
                Rep::I64 | Rep::Word => ExitType::Int(64),
                Rep::F32 => ExitType::Float(32),
                Rep::F64 => ExitType::Float(64),
            };
            let at = u32::try_from(base + 8 * i).expect("a context of less than 4 GB");
            exit.value(ExitValue::new(at, ty))
        })
    }

    /// The value `v`, which the exit's state reads: its bits, the high ones 0, and type.
    pub(crate) fn word<T>(&self, machine: &mliruno::target::Exit, cx: &Context<T>, v: V) -> Option<(u64, Rep)> {
        let i = self.values.binary_search_by_key(&v, |x| x.0).ok()?;
        let (_, rep, saved) = self.values[i];
        let word = match saved {
            Saved::Bits(x) => x,
            Saved::At(i) => cx.values[(machine.values()[i].offset() as usize - Context::<T>::AT) / 8],
        };
        Some((word, rep))
    }
}

type Lowering<T> = Result<T, String>;

/// An op of two operands.
type Two<'c> = fn(&mut Out<'c>, ValueId, ValueId) -> ValueId;

/// A block to go to, with its arguments.
type Edge = (BlockId, Vec<ValueId>);

pub(crate) struct Lower<'g, 'c, L: Language> {
    g: &'g Graph<L>,
    host: &'g Host,
    out: Out<'c>,
    params: Vec<ValueId>,
    /// The first parameter as a pointer.
    context: ValueId,
    /// The address of what the function has on the stack.
    stack: Option<ValueId>,
    values: Vec<Option<ValueId>>,
    /// The block each reached block of the graph starts as.
    blocks: Vec<Option<BlockId>>,
    /// The blocks that seldom run, in order: they come last.
    aside: Vec<BlockId>,
    exits: Vec<(Exit, BlockId)>,
    /// The exits of the guards that have a note, by their states and it.
    noted: BTreeMap<(Fs, Option<Fs>, u32), usize>,
    /// Values only exits read, which they work out themselves.
    late: Vec<bool>,
}

/// The values the exits store, as a tree: a path from the root is the values of some exit from its oldest on, each in the word of its depth. Exits that agree
/// on the older ones share the code that stores them.
#[derive(Default)]
struct Saves {
    nodes: Vec<Save>,
    find: BTreeMap<(Option<usize>, V), usize>,
}

struct Save {
    value: V,
    slot: usize,
    older: Option<usize>,
    /// How many ways lead here: the exits whose newest value this is, which count twice, and the next newer values.
    ways: usize,
}

impl Saves {
    /// Adds an exit that stores `values`, oldest first; its newest.
    fn add(&mut self, values: impl Iterator<Item = V>) -> Option<usize> {
        let mut at = None;
        for (slot, value) in values.enumerate() {
            let nodes = &mut self.nodes;
            let node = *self.find.entry((at, value)).or_insert_with(|| {
                if let Some(older) = at {
                    let older: &mut Save = &mut nodes[older];
                    older.ways += 1;
                }
                nodes.push(Save { value, slot, older: at, ways: 0 });
                nodes.len() - 1
            });
            at = Some(node);
        }
        if let Some(newest) = at {
            self.nodes[newest].ways += 2;
        }
        at
    }

    /// Whether a block starts with this value; else the one that stores the next newer goes on with it.
    fn starts(&self, n: usize) -> bool {
        self.nodes[n].ways != 1
    }
}

impl<'g, 'c, L: Language> Lower<'g, 'c, L> {
    pub fn run(g: &'g Graph<L>, params: usize, host: &'g Host, mut out: Out<'c>) -> Lowering<(Out<'c>, Vec<Exit>)> {
        let params = out.function("f", params);
        let context = out.pointer(*params.first().ok_or("a function without a context")?);
        let asks = g.blocks.iter().flat_map(|b| &b.insts).any(|&v| matches!(g.inst(v).op, Op::Room));
        let stack = (asks || g.reserved > 0).then(|| out.stack(g.reserved.max(1)));
        let mut me = Self {
            g,
            host,
            out,
            params,
            context,
            stack,
            values: vec![None; g.insts.len()],
            blocks: vec![None; g.blocks.len()],
            aside: Vec::new(),
            exits: Vec::new(),
            noted: BTreeMap::new(),
            late: Vec::new(),
        };
        let order = Order::new(g);
        me.late = me.read_by_exits(&order);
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
                if me.late[v as usize] {
                    continue;
                }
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
        let note = self.g.notes.get(&v).copied();
        if let Some(why) = note {
            let next = self.exits.len();
            let i = *self.noted.entry((fs, was, why)).or_insert(next);
            if i != next {
                return self.exits[i].1;
            }
        }
        let block = self.out.block();
        self.exits.push((Exit { state: fs, owed: self.g.state(fs).owed, inst: v, why: note.unwrap_or(0), was, values: Vec::new() }, block));
        block
    }

    /// What nothing but frame states reads and depends on its operands alone.
    fn read_by_exits(&self, order: &Order) -> Vec<bool> {
        let g = self.g;
        let mut late = vec![false; g.insts.len()];
        let insts: Vec<V> = order.blocks.iter().flat_map(|&b| &g.block(b).insts).copied().collect();
        for &v in &insts {
            let op = &g.inst(v).op;
            late[v as usize] = op.effect() == Effect::Pure && !matches!(op, Op::Bits(_));
        }
        // Who reads a value comes after it, but for the phis of loops, and those are not late
        for &v in insts.iter().filter(|&&v| matches!(g.inst(v).op, Op::Phi(_))) {
            g.inst(v).op.operands(|x| late[x as usize] = false);
        }
        for &v in insts.iter().rev() {
            if !late[v as usize] {
                g.inst(v).op.operands(|x| late[x as usize] = false);
            }
        }
        late
    }

    /// Works out here what `v` needs of what is late; `now` are those that have a value for the time being.
    fn catch_up(&mut self, v: V, now: &mut Vec<V>) -> Lowering<()> {
        if !self.late[v as usize] || self.values[v as usize].is_some() {
            return Ok(());
        }
        let g = self.g;
        let mut operands = Vec::new();
        g.inst(v).op.operands(|x| operands.push(x));
        for x in operands {
            self.catch_up(x, now)?;
        }
        self.values[v as usize] = self.inst(g.inst(v).block, v, &mut Vec::new())?;
        now.push(v);
        Ok(())
    }

    fn leave(&mut self) -> Lowering<()> {
        if self.exits.is_empty() {
            return Ok(());
        }
        let mut saves = Saves::default();
        let mut newest = Vec::with_capacity(self.exits.len());
        for (exit, _) in &mut self.exits {
            let mut read = Vec::new();
            self.g.state(exit.state).values(|v| read.push(v));
            read.sort_unstable();
            read.dedup();
            let mut at = 0;
            let saved = |v: V| {
                let inst = self.g.inst(v);
                let saved = if let Op::Bits(x) = inst.op {
                    Saved::Bits(x)
                } else {
                    at += 1;
                    Saved::At(at - 1)
                };
                (v, inst.rep, saved)
            };
            exit.values = read.into_iter().map(saved).collect();
            if at > VALUES {
                return Err("a frame state with too many values".into());
            }
            newest.push(saves.add(exit.values.iter().filter(|x| matches!(x.2, Saved::At(_))).map(|x| x.0)));
        }
        let leave = self.out.block();
        let starts: Vec<Option<BlockId>> = (0..saves.nodes.len()).map(|n| saves.starts(n).then(|| self.out.block())).collect();
        let store = |n: Option<usize>| n.map_or(Some(leave), |n| starts[n]);
        for (i, newest) in newest.into_iter().enumerate() {
            let block = self.exits[i].1;
            self.out.start(block);
            self.aside.push(block);
            let id = self.int(Rep::I64, self.host.first + i as u64);
            self.set_field(offset_of!(Context, exit), id)?;
            self.out.br(store(newest).expect("the newest value of an exit starts a block"), Vec::new());
        }
        for (first, block) in starts.iter().enumerate().filter_map(|(n, b)| Some((n, (*b)?))) {
            self.out.start(block);
            self.aside.push(block);
            let mut now = Vec::new();
            let mut node = &saves.nodes[first];
            let next = loop {
                self.catch_up(node.value, &mut now)?;
                let word = self.word(node.value)?;
                self.set_field(self.host.values + 8 * node.slot, word)?;
                match store(node.older) {
                    Some(b) => break b,
                    None => node = &saves.nodes[node.older.expect("a value no block starts with")],
                }
            };
            self.out.br(next, Vec::new());
            for v in now {
                self.values[v as usize] = None;
            }
        }
        self.out.start(leave);
        self.aside.push(leave);
        let stack = match self.stack {
            Some(at) if self.g.reserved > 0 => at,
            _ => self.int(Rep::I64, 0),
        };
        let x = self.call(self.host.resume, &[stack]);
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
                if Self::is_float(rep) { Ok(self.out.bitcast(x, Self::ty(rep)?)) } else { Ok(x) }
            }
        }
    }

    /// The bits of `x` at another type.
    fn bits(&mut self, x: ValueId, from: Rep, to: Rep) -> Lowering<ValueId> {
        let (fi, ti) = (Self::integer(from), Self::integer(to));
        let mut x = if from == Rep::F32 || from == Rep::F64 { self.out.bitcast(x, Self::ty(fi)?) } else { x };
        x = match (fi, ti) {
            _ if fi == ti => x,
            (Rep::I64, Rep::I32) => self.out.trunc(x, Ty::I32),
            (Rep::Bool | Rep::I32, Rep::I32 | Rep::I64) => self.out.zext(x, Self::ty(ti)?),
            (_, Rep::Bool) => {
                let (one, zero) = (self.int(fi, 1), self.int(fi, 0));
                let low = self.out.and(x, one);
                self.out.icmp(ICmpPredicate::Ne, low, zero)
            }
            _ => return Err(format!("the bits of {from:?} as {to:?}")),
        };
        if Self::is_float(to) { Ok(self.out.bitcast(x, Self::ty(to)?)) } else { Ok(x) }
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

    /// Calls a function of the host, with the context and `args`.
    fn call(&mut self, address: usize, args: &[ValueId]) -> ValueId {
        let f = self.int(Rep::I64, address as u64);
        let f = self.out.pointer(f);
        let args: Vec<ValueId> = self.params[..1].iter().chain(args).copied().collect();
        self.out.call(f, &args)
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
            x = if access.signed { self.out.sext(x, Self::ty(wide)?) } else { self.out.zext(x, Self::ty(wide)?) };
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
            x = self.out.trunc(x, memory);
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
                self.out.select(c, a, b)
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
            Op::Call(f, args, _, fs) => {
                let f = self.address(*f, 0)?;
                let args = args.iter().map(|&x| self.word(x)).collect::<Lowering<Vec<_>>>()?;
                let x = self.out.call(f, &args);
                if let Some(fs) = fs {
                    let (thrown, zero) = (self.field(offset_of!(Context, thrown), false)?, self.int(Rep::I64, 0));
                    let fine = self.out.icmp(ICmpPredicate::Eq, thrown, zero);
                    let exit = self.exit(*fs, v);
                    self.unless(fine, true, exit, laid);
                }
                if rep == Rep::None {
                    return Ok(None);
                }
                self.bits(x, Rep::I64, rep)?
            }
            Op::Charge(n) => {
                self.charge(*n)?;
                return Ok(None);
            }
            Op::Budget => self.field(offset_of!(Context, budget), true)?,
            Op::Reserved(i) => {
                let at = self.stack.filter(|_| *i < g.reserved).ok_or_else(|| format!("word {i} is not reserved"))?;
                let i = self.int(Rep::I64, u64::from(*i) * 8);
                self.out.add(at, i)
            }
            Op::Room => {
                let (at, floor) = (self.stack.ok_or("no frame to ask about")?, self.field(offset_of!(Context, floor), false)?);
                self.out.icmp(ICmpPredicate::Ule, floor, at)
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

    fn charge(&mut self, n: u32) -> Lowering<()> {
        if n == 0 {
            return Ok(());
        }
        let (left, n) = (self.field(offset_of!(Context, budget), false)?, self.int(Rep::I64, u64::from(n)));
        let left = self.out.sub(left, n);
        self.set_field(offset_of!(Context, budget), left)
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
        let answer = self.call(self.host.poll, &[]);
        let zero = self.int(Rep::I64, 0);
        let go = self.out.icmp(ICmpPredicate::Eq, answer, zero);
        self.out.cond_br(go, (on, Vec::new()), (exit, Vec::new()));
        self.out.start(on);
        Ok(())
    }

    fn binary(&mut self, op: Binary, a: V, b: V) -> Lowering<ValueId> {
        let rep = self.rep(a);
        let (x, y) = (self.value(a)?, self.value(b)?);
        let float = Self::is_float(rep);
        let m: [Two<'c>; 2] = match op {
            Binary::Add => [Out::add, Out::fadd],
            Binary::Sub => [Out::sub, Out::fsub],
            Binary::Mul => [Out::mul, Out::fmul],
            Binary::Div => [Out::div_s, Out::fdiv],
            Binary::Min | Binary::Max if !float => {
                let less = self.out.icmp(ICmpPredicate::Slt, x, y);
                let (x, y) = if op == Binary::Min { (x, y) } else { (y, x) };
                return Ok(self.out.select(less, x, y));
            }
            Binary::Min => [Out::minimum; 2],
            Binary::Max => [Out::maximum; 2],
            Binary::CopySign if float => {
                let it = Self::integer(rep);
                let (x, y) = (self.bits(x, rep, it)?, self.bits(y, rep, it)?);
                let (magnitude, sign) = (self.int(it, !Self::sign(it)), self.int(it, Self::sign(it)));
                let (x, y) = (self.out.and(x, magnitude), self.out.and(y, sign));
                let x = self.out.or(x, y);
                return self.bits(x, it, rep);
            }
            _ if float => return Err(format!("{op:?} of {rep:?}")),
            Binary::DivU => [Out::div_u; 2],
            Binary::Rem => [Out::rem_s; 2],
            Binary::RemU => [Out::rem_u; 2],
            Binary::And => [Out::and; 2],
            Binary::Or => [Out::or; 2],
            Binary::Xor => [Out::xor; 2],
            Binary::Shl | Binary::Shr | Binary::ShrU => {
                let n = self.count(b, rep, false)?;
                let m: Two<'c> = match op {
                    Binary::Shl => Out::shl,
                    Binary::Shr => Out::shr_s,
                    _ => Out::shr_u,
                };
                return Ok(m(&mut self.out, x, n));
            }
            Binary::Rotl | Binary::Rotr => {
                let left = op == Binary::Rotl;
                let (l, r) = (self.count(b, rep, !left)?, self.count(b, rep, left)?);
                let (l, r) = (self.out.shl(x, l), self.out.shr_u(x, r));
                return Ok(self.out.or(l, r));
            }
            Binary::CopySign => return Err(format!("{op:?} of {rep:?}")),
        };
        Ok(m[usize::from(float)](&mut self.out, x, y))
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
            n = self.out.sub(zero, n);
        }
        let mask = self.int(rep, mask);
        Ok(self.out.and(n, mask))
    }

    /// The result, and whether it does not fit.
    fn overflowing(&mut self, op: Overflowing, a: V, b: V) -> Lowering<(ValueId, ValueId)> {
        let rep = self.rep(a);
        let (a, b) = (self.value(a)?, self.value(b)?);
        let m: Two<'c> = match op {
            Overflowing::Add => Out::add,
            Overflowing::Sub => Out::sub,
            Overflowing::Mul => Out::mul,
        };
        match rep {
            Rep::I32 => {
                let (a, b) = (self.out.sext(a, Ty::I64), self.out.sext(b, Ty::I64));
                let wide = m(&mut self.out, a, b);
                let x = self.out.trunc(wide, Ty::I32);
                let back = self.out.sext(x, Ty::I64);
                Ok((x, self.out.icmp(ICmpPredicate::Ne, back, wide)))
            }
            // The sign is wrong: of a sum, neither operand's; of a difference, not `a`'s, and `b` has the other
            Rep::I64 if op != Overflowing::Mul => {
                let x = m(&mut self.out, a, b);
                let from_a = self.out.xor(a, x);
                let from_b = if op == Overflowing::Add { self.out.xor(b, x) } else { self.out.xor(a, b) };
                let (both, zero) = (self.out.and(from_a, from_b), self.int(rep, 0));
                Ok((x, self.out.icmp(ICmpPredicate::Slt, both, zero)))
            }
            Rep::I64 => {
                let x = self.out.mul(a, b);
                let (high, sign) = (self.high(a, b), self.int(rep, 63));
                let sign = self.out.shr_s(x, sign);
                Ok((x, self.out.icmp(ICmpPredicate::Ne, high, sign)))
            }
            _ => Err(format!("overflowing {op:?} of {rep:?}")),
        }
    }

    /// The high half of the product of two signed 64-bit integers, from those of their halves: no op of `llvm` gives it.
    fn high(&mut self, a: ValueId, b: ValueId) -> ValueId {
        let (half, low) = (self.int(Rep::I64, 32), self.int(Rep::I64, 0xFFFF_FFFF));
        let out = &mut self.out;
        let (a0, a1) = (out.and(a, low), out.shr_s(a, half));
        let (b0, b1) = (out.and(b, low), out.shr_s(b, half));
        let (x, y, z, w) = (out.mul(a0, b0), out.mul(a1, b0), out.mul(a0, b1), out.mul(a1, b1));
        let carry = out.shr_u(x, half);
        let t = out.add(y, carry);
        let (t0, t1) = (out.and(t, low), out.shr_s(t, half));
        let u = out.add(t0, z);
        let u = out.shr_s(u, half);
        let sum = out.add(w, t1);
        out.add(sum, u)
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
        let rep = self.rep(a);
        let x = self.value(a)?;
        let float = Self::is_float(rep);
        let it = Self::integer(rep);
        Ok(match op {
            Unary::Neg | Unary::Abs if float => {
                // On the bits: a NaN keeps its payload
                let i = self.bits(x, rep, it)?;
                let mask = self.int(it, if op == Unary::Neg { Self::sign(it) } else { !Self::sign(it) });
                let i = if op == Unary::Neg { self.out.xor(i, mask) } else { self.out.and(i, mask) };
                self.bits(i, it, rep)?
            }
            Unary::Neg | Unary::Abs => {
                let zero = self.int(rep, 0);
                let minus = self.out.sub(zero, x);
                if op == Unary::Neg {
                    return Ok(minus);
                }
                let negative = self.out.icmp(ICmpPredicate::Slt, x, zero);
                self.out.select(negative, minus, x)
            }
            Unary::Sqrt if float => self.out.sqrt(x),
            Unary::Ceil if float => self.out.ceil(x),
            Unary::Floor if float => self.out.floor(x),
            Unary::Trunc if float => self.out.ftrunc(x),
            Unary::Nearest if float => self.out.round_even(x),
            Unary::Clz if !float => self.out.clz(x),
            Unary::Ctz if !float => self.out.ctz(x),
            Unary::Popcnt if !float => self.popcount(x, rep),
            Unary::Sext8 | Unary::Sext16 | Unary::Sext32 if !float => {
                let narrow = match op {
                    Unary::Sext8 => Ty::I8,
                    Unary::Sext16 => Ty::I16,
                    _ if rep == Rep::I32 => return Ok(x),
                    _ => Ty::I32,
                };
                let low = self.out.trunc(x, narrow);
                self.out.sext(low, Self::ty(rep)?)
            }
            _ => return Err(format!("{op:?} of {rep:?}")),
        })
    }

    /// The set bits of `x`, in a few shifts and masks: A64 has no scalar `cnt`.
    fn popcount(&mut self, x: ValueId, rep: Rep) -> ValueId {
        let step = |me: &mut Self, m: Two<'c>, x, k| {
            let k = me.int(rep, k);
            m(&mut me.out, x, k)
        };
        let pairs = step(self, Out::shr_u, x, 1);
        let pairs = step(self, Out::and, pairs, 0x5555_5555_5555_5555);
        let x = self.out.sub(x, pairs);
        let (low, high) = (step(self, Out::and, x, 0x3333_3333_3333_3333), step(self, Out::shr_u, x, 2));
        let high = step(self, Out::and, high, 0x3333_3333_3333_3333);
        let x = self.out.add(low, high);
        let high = step(self, Out::shr_u, x, 4);
        let x = self.out.add(x, high);
        let x = step(self, Out::and, x, 0x0F0F_0F0F_0F0F_0F0F);
        let x = step(self, Out::mul, x, 0x0101_0101_0101_0101);
        step(self, Out::shr_u, x, if rep == Rep::I32 { 24 } else { 56 })
    }

    fn convert(&mut self, op: Convert, a: V, to: Rep) -> Lowering<ValueId> {
        let from = self.rep(a);
        let x = self.value(a)?;
        let (ff, tf) = (Self::is_float(from), Self::is_float(to));
        let m: fn(&mut Out<'c>, ValueId, Ty) -> ValueId = match op {
            Convert::Bits => return self.bits(x, from, to),
            Convert::Sext if from == Rep::I32 && to == Rep::I64 => Out::sext,
            Convert::IntToFloat if !ff && tf => Out::signed_to_float,
            Convert::UintToFloat if !ff && tf => Out::unsigned_to_float,
            Convert::Truncate if ff && !tf => Out::float_to_signed,
            Convert::FloatToInt | Convert::FloatToUint if ff && !tf => return self.saturate(x, from, to, op == Convert::FloatToInt),
            Convert::Float if from == Rep::F64 && to == Rep::F32 => Out::float_trunc,
            Convert::Float if from == Rep::F32 && to == Rep::F64 => Out::float_ext,
            _ => return Err(format!("{op:?} of {from:?} to {to:?}")),
        };
        Ok(m(&mut self.out, x, Self::ty(to)?))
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
        let r = if signed { self.out.float_to_signed(y, Self::ty(to)?) } else { self.out.float_to_unsigned(y, Self::ty(to)?) };
        let top = self.int(to, u64::MAX >> (64 - magnitude));
        Ok(self.out.select(above, top, r))
    }
}
