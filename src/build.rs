//! From the bytecode of a language to a graph: the way through the code, what each register is on it, loops, and the frames to go back to.
//!
//! The language says of an instruction what it reads and writes and where it goes ([`Source::step`]), and makes nodes of it ([`Source::translate`]). It may
//! keep facts about values, which go from block to block with them.

use std::collections::{BTreeMap, BTreeSet};

use crate::{B, Frame, FrameState, Fs, Graph, Language, Loop, Op, Rep, Slot, V};

type Func<S> = <<S as Source>::Language as Language>::Func;
type Node<S> = <<S as Source>::Language as Language>::Node;

/// What the walk has to know of an instruction.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Step {
    pub reads: Vec<usize>,
    /// Written on the way to the next instruction; to a target it may be.
    pub writes: Vec<usize>,
    /// Where else it goes.
    pub targets: Vec<u32>,
    /// Where it goes so seldom that compiled code goes back to the interpreter instead.
    pub seldom: Vec<u32>,
    /// Whether it goes to the next instruction.
    pub next: bool,
}

/// How an instruction ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flow {
    Next,
    Jump(u32),
    /// The first when the value is set, else the second.
    Branch(V, u32, u32),
    /// The instruction has pushed a return or a deopt.
    End,
}

/// Something the language knows of values, or of memory, at a place in the code.
pub trait Fact: Clone + PartialEq {
    /// Whether it is of values alone, so that nothing that happens later can make it wrong. It holds in a loop entered with it; another is forgotten there.
    fn lasts(&self) -> bool;
}

/// Of a language without facts.
impl Fact for core::convert::Infallible {
    fn lasts(&self) -> bool {
        match *self {}
    }
}

/// A function of a language.
pub trait Source: Sized {
    type Language: Language;
    type Fact: Fact;

    fn func(&self) -> Func<Self>;

    /// The instructions there are.
    fn instructions(&self) -> usize;

    fn registers(&self) -> usize;

    fn step(&self, pc: u32) -> Step;

    /// Gives every register that is live where the code is entered its value.
    fn enter(&self, here: &mut Here<'_, Self>) -> Result<(), String>;

    /// Makes nodes of the instruction at `here.pc()`. A state is of before it, so it is asked for before a register is set.
    fn translate(&self, here: &mut Here<'_, Self>) -> Result<Flow, String>;

    /// The type of a register that has values of both types where two ways meet; `None` when there is none.
    fn join(&self, a: Rep, b: Rep) -> Option<Rep> {
        (a == b).then_some(a)
    }

    /// The value `v` as a type `join` gave.
    fn convert(&self, here: &mut Here<'_, Self>, v: V, to: Rep) -> Result<V, String> {
        Err(format!("v{v} of {:?} is no {to:?}", here.graph().inst(v).rep))
    }
}

/// What is known where one instruction ends and another starts.
struct Known<F> {
    registers: Vec<Option<V>>,
    facts: Vec<F>,
}

impl<F: Clone> Clone for Known<F> {
    fn clone(&self) -> Self {
        Self { registers: self.registers.clone(), facts: self.facts.clone() }
    }
}

/// The instruction being translated.
pub struct Here<'b, S: Source> {
    walk: &'b mut Walk<S>,
    known: Known<S::Fact>,
    at: B,
    pc: u32,
}

impl<S: Source> Here<'_, S> {
    pub fn pc(&self) -> u32 {
        self.pc
    }

    pub fn graph(&self) -> &Graph<S::Language> {
        &self.walk.g
    }

    pub fn push(&mut self, op: Op<Node<S>>, rep: Rep) -> V {
        self.walk.g.push(self.at, op, rep)
    }

    /// The value of a register. Only what the instruction's `step` says it reads is sure to have one.
    pub fn get(&self, register: usize) -> V {
        self.known.registers[register].unwrap_or_else(|| panic!("r{register} is dead at {}", self.pc))
    }

    pub fn set(&mut self, register: usize, v: V) {
        self.known.registers[register] = Some(v);
    }

    /// Whether somebody reads the register from this instruction on.
    pub fn is_live(&self, register: usize) -> bool {
        self.walk.live[self.pc as usize].has(register)
    }

    /// The frame before this instruction, to do it again.
    pub fn state(&mut self) -> Fs {
        self.walk.state(self.pc, &self.known)
    }

    /// The frame after this instruction, when it has set its registers, to go on with the next one.
    pub fn state_after(&mut self) -> Fs {
        self.walk.state(self.pc + 1, &self.known)
    }

    pub fn facts(&self) -> &[S::Fact] {
        &self.known.facts
    }

    pub fn learn(&mut self, fact: S::Fact) {
        if !self.known.facts.contains(&fact) {
            self.known.facts.push(fact);
        }
    }

    /// Something happened that makes facts wrong: those `keep` says no to.
    pub fn forget(&mut self, keep: impl FnMut(&S::Fact) -> bool) {
        self.known.facts.retain(keep);
    }
}

/// A set of registers.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Bits(Vec<u64>);

impl Bits {
    fn new(n: usize) -> Self {
        Self(vec![0; n.div_ceil(64)])
    }

    fn has(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 != 0
    }

    fn put(&mut self, i: usize, yes: bool) {
        self.0[i / 64] = self.0[i / 64] & !(1 << (i % 64)) | u64::from(yes) << (i % 64);
    }

    fn add(&mut self, other: &Self) {
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a |= b);
    }
}

/// A loop's head, whose phis wait for the ways back to it.
struct Head {
    block: B,
    /// The registers live there, each with its phi.
    phis: Vec<(usize, V)>,
}

/// A way to an instruction: a block of its own, without an end yet.
struct Edge<F> {
    from: B,
    known: Known<F>,
}

struct Walk<S: Source> {
    g: Graph<S::Language>,
    func: Func<S>,
    /// By instruction: the registers somebody reads from there on.
    live: Vec<Bits>,
    /// By instruction that starts a block: its place in the order blocks are built in, in which only loops go back.
    rank: BTreeMap<u32, usize>,
    /// The ways to the blocks that are not built yet.
    edges: BTreeMap<u32, Vec<Edge<S::Fact>>>,
    heads: BTreeMap<u32, Head>,
    /// The types of registers at the heads of loops that turned out to be others than those the loop is entered with.
    wider: BTreeMap<(u32, usize), Rep>,
    /// One more was found: the graph is built again.
    again: bool,
}

impl<L: Language> Graph<L> {
    /// Rounds after which a loop's types must have settled: a type only ever becomes a wider one.
    const ROUNDS: usize = 16;

    /// The graph of `s`, entered at instruction `start`: 0, or the head of a loop that runs in the interpreter already.
    ///
    /// Entering it, and every jump to the same or an earlier instruction, takes 1 from the budget and polls, with the frame of where it goes. An
    /// interpreter that does the same can stand in at any time.
    pub fn build<S: Source<Language = L>>(s: &S, start: u32) -> Result<Self, String> {
        let steps: Vec<Step> = (0..Self::index(s.instructions())).map(|pc| s.step(pc)).collect();
        let order = blocks(&steps, start);
        let mut wider = BTreeMap::new();
        for _ in 0..Self::ROUNDS {
            let mut walk = Walk::<S> {
                g: Self::default(),
                func: s.func(),
                live: live(&steps, s.registers()),
                rank: order.iter().copied().zip(0..).collect(),
                edges: BTreeMap::new(),
                heads: BTreeMap::new(),
                wider,
                again: false,
            };
            walk.run(s, &steps, &order, start)?;
            if !walk.again {
                walk.g.thread();
                return Ok(walk.g);
            }
            wider = walk.wider;
        }
        Err("the types of a loop do not settle".into())
    }

    /// Takes out blocks that only jump on, where one way leads to them.
    fn thread(&mut self) {
        for b in 1..Self::index(self.blocks.len()) {
            let Block1 { from, to } = match (&self.blocks[b as usize].insts[..], &self.blocks[b as usize].preds[..]) {
                ([v], [from]) if let Op::Jump(to) = self.insts[*v as usize].op => Block1 { from: *from, to },
                _ => continue,
            };
            // Two ways between the same blocks could not be told apart; a preheader is there for what leaves its loop
            if to == b || self.blocks[to as usize].preds.contains(&from) || self.loops.iter().any(|l| l.preheader == b) {
                continue;
            }
            let end = *self.blocks[from as usize].insts.last().expect("a block with an end");
            match &mut self.insts[end as usize].op {
                Op::Jump(t) => *t = to,
                Op::Branch(_, x, y) => [x, y].into_iter().filter(|t| **t == b).for_each(|t| *t = to),
                _ => unreachable!("an end that goes somewhere"),
            }
            self.blocks[to as usize].preds.iter_mut().filter(|p| **p == b).for_each(|p| *p = from);
            let block = &mut self.blocks[b as usize];
            block.insts.clear();
            block.preds.clear();
        }
    }
}

/// A block with one way in and one out.
struct Block1 {
    from: B,
    to: B,
}

/// Where blocks start, each after those that lead to it except around a loop.
fn blocks(steps: &[Step], start: u32) -> Vec<u32> {
    let mut starts = vec![false; steps.len()];
    starts[start as usize] = true;
    for (pc, s) in steps.iter().enumerate() {
        s.targets.iter().for_each(|&t| starts[t as usize] = true);
        if !s.targets.is_empty() && s.next {
            starts[pc + 1] = true;
        }
    }
    let successors = |mut pc: usize| {
        loop {
            let s = &steps[pc];
            if !s.targets.is_empty() || !s.next || starts[pc + 1] {
                let next = s.next.then(|| Graph::<Nothing>::index(pc + 1));
                return s.targets.iter().copied().chain(next).collect::<Vec<_>>();
            }
            pc += 1;
        }
    };
    let mut seen = vec![false; steps.len()];
    seen[start as usize] = true;
    let mut order = Vec::new();
    let mut open = vec![(start, successors(start as usize))];
    while let Some((b, left)) = open.last_mut() {
        if let Some(t) = left.pop() {
            if !core::mem::replace(&mut seen[t as usize], true) {
                open.push((t, successors(t as usize)));
            }
        } else {
            order.push(*b);
            open.pop();
        }
    }
    order.reverse();
    order
}

/// By instruction, the registers read from there on.
fn live(steps: &[Step], registers: usize) -> Vec<Bits> {
    let mut live = vec![Bits::new(registers); steps.len()];
    loop {
        let mut changed = false;
        for (pc, s) in steps.iter().enumerate().rev() {
            let mut now = if s.next { live[pc + 1].clone() } else { Bits::new(registers) };
            s.writes.iter().for_each(|&r| now.put(r, false));
            s.targets.iter().chain(&s.seldom).for_each(|&t| now.add(&live[t as usize]));
            s.reads.iter().for_each(|&r| now.put(r, true));
            if now != live[pc] {
                live[pc] = now;
                changed = true;
            }
        }
        if !changed {
            return live;
        }
    }
}

impl<S: Source> Walk<S> {
    fn run(&mut self, s: &S, steps: &[Step], order: &[u32], start: u32) -> Result<(), String> {
        let nothing = Known { registers: vec![None; s.registers()], facts: Vec::new() };
        let mut here = Here { walk: self, known: nothing, at: Graph::<S::Language>::ENTRY, pc: start };
        s.enter(&mut here)?;
        let Here { mut known, at, .. } = here;
        self.settle(start, &mut known);
        self.charge(at, start, &known);
        self.edges.entry(start).or_default().push(Edge { from: at, known });
        // Where a way goes to a block no later than its own
        let mut heads = BTreeSet::new();
        for (pc, step) in (0..).zip(steps) {
            let Some(from) = self.rank.range(..=pc).next_back().map(|x| *x.1) else { continue };
            let next = step.next.then_some(pc + 1);
            heads.extend(step.targets.iter().copied().chain(next).filter(|to| self.rank.get(to).is_some_and(|&to| to <= from)));
        }
        for &b in order {
            let Some(edges) = self.edges.remove(&b) else { continue };
            let (at, known) = self.enter(s, b, edges, heads.contains(&b))?;
            self.block(s, b, at, known)?;
        }
        Ok(())
    }

    /// Forgets what nobody reads from `pc` on.
    fn settle(&self, pc: u32, known: &mut Known<S::Fact>) {
        for (r, v) in known.registers.iter_mut().enumerate() {
            *v = v.filter(|_| self.live[pc as usize].has(r));
        }
    }

    fn state(&mut self, pc: u32, known: &Known<S::Fact>) -> Fs {
        let live = &self.live[pc as usize];
        let slots = known.registers.iter().enumerate().map(|(r, v)| v.filter(|_| live.has(r)).map_or(Slot::Dead, Slot::Value)).collect();
        self.g.add_state(FrameState { frames: vec![Frame { func: self.func.clone(), pc, slots }], ..FrameState::default() })
    }

    fn charge(&mut self, at: B, to: u32, known: &Known<S::Fact>) {
        let fs = self.state(to, known);
        self.g.push(at, Op::Charge(1), Rep::None);
        self.g.push(at, Op::Poll(fs), Rep::None);
    }

    /// The instructions of the block that starts at `b`.
    fn block(&mut self, s: &S, b: u32, mut at: B, mut known: Known<S::Fact>) -> Result<(), String> {
        let mut pc = b;
        loop {
            let mut here = Here { walk: self, known, at, pc };
            let flow = s.translate(&mut here)?;
            Here { known, at, .. } = here;
            match flow {
                Flow::Next if !self.rank.contains_key(&(pc + 1)) => {
                    pc += 1;
                    self.settle(pc, &mut known);
                }
                Flow::Next => return self.go(s, pc, at, pc + 1, known),
                Flow::Jump(t) => return self.go(s, pc, at, t, known),
                Flow::Branch(_, x, y) if x == y => return self.go(s, pc, at, x, known),
                Flow::Branch(c, x, y) => {
                    let (yes, no) = (self.g.add_block(), self.g.add_block());
                    self.g.push(at, Op::Branch(c, yes, no), Rep::None);
                    self.go(s, pc, yes, x, known.clone())?;
                    return self.go(s, pc, no, y, known);
                }
                Flow::End => return Ok(()),
            }
        }
    }

    /// Goes from the end of the instruction at `pc` to the one at `to`.
    fn go(&mut self, s: &S, pc: u32, from: B, to: u32, mut known: Known<S::Fact>) -> Result<(), String> {
        self.settle(to, &mut known);
        if to <= pc {
            self.charge(from, to, &known);
        }
        let Some(head) = self.heads.get(&to) else {
            self.edges.entry(to).or_default().push(Edge { from, known });
            return Ok(());
        };
        // Back to a loop's head
        let (block, phis) = (head.block, head.phis.clone());
        let mut inputs = Vec::with_capacity(phis.len());
        for &(r, phi) in &phis {
            let v = known.registers[r].ok_or_else(|| format!("r{r} has no value on the way to {to}"))?;
            let (want, have) = (self.g.inst(phi).rep, self.g.inst(v).rep);
            let joined = s.join(want, have).ok_or_else(|| format!("r{r} is {want:?} and {have:?} at {to}"))?;
            if joined == want {
                inputs.push(self.convert(s, from, &known, v, want)?);
            } else {
                self.wider.insert((to, r), joined);
                self.again = true;
                inputs.push(v);
            }
        }
        for ((_, phi), v) in phis.into_iter().zip(inputs) {
            self.g.phi_mut(phi).expect("a phi").push(v);
        }
        self.g.push(from, Op::Jump(block), Rep::None);
        Ok(())
    }

    /// `v` as `to` at the end of block `at`.
    fn convert(&mut self, s: &S, at: B, known: &Known<S::Fact>, v: V, to: Rep) -> Result<V, String> {
        if self.g.inst(v).rep == to {
            return Ok(v);
        }
        let mut here = Here { known: known.clone(), at, pc: 0, walk: self };
        s.convert(&mut here, v, to)
    }

    /// The block of the graph the code at `to` starts in, and what is known there.
    fn enter(&mut self, s: &S, to: u32, edges: Vec<Edge<S::Fact>>, head: bool) -> Result<(B, Known<S::Fact>), String> {
        let wider: Vec<Option<Rep>> = (0..s.registers()).map(|r| self.wider.get(&(to, r)).copied()).collect();
        let (before, mut known) = self.meet(s, to, edges, &wider)?;
        if !head {
            return Ok((before, known));
        }
        let state = self.state(to, &known);
        let block = self.g.add_block();
        self.g.push(before, Op::Jump(block), Rep::None);
        let mut phis = Vec::new();
        for (r, v) in known.registers.iter_mut().enumerate() {
            if let Some(v) = v {
                *v = self.g.push_phi(block, vec![*v], self.g.inst(*v).rep);
                phis.push((r, *v));
            }
        }
        known.facts.retain(Fact::lasts);
        self.g.add_loop(Loop { header: block, preheader: before, state });
        self.heads.insert(to, Head { block, phis });
        Ok((block, known))
    }

    /// One block where these ways meet. A register is of the type in `wider`, when it has one there.
    fn meet(&mut self, s: &S, to: u32, mut edges: Vec<Edge<S::Fact>>, wider: &[Option<Rep>]) -> Result<(B, Known<S::Fact>), String> {
        let mut known = edges[0].known.clone();
        known.facts.retain(|f| edges.iter().all(|e| e.known.facts.contains(f)));
        let mut phis = Vec::new();
        for r in 0..known.registers.len() {
            if !self.live[to as usize].has(r) {
                continue;
            }
            let vs = edges.iter().map(|e| e.known.registers[r]).collect::<Option<Vec<V>>>().ok_or_else(|| format!("r{r} has no value on some way to {to}"))?;
            let mut rep = wider[r].unwrap_or(self.g.inst(vs[0]).rep);
            for &v in &vs {
                let have = self.g.inst(v).rep;
                rep = s.join(rep, have).ok_or_else(|| format!("r{r} is {rep:?} and {have:?} at {to}"))?;
            }
            if vs.iter().any(|&v| v != vs[0] || self.g.inst(v).rep != rep) {
                let mut inputs = Vec::with_capacity(vs.len());
                for (e, v) in edges.iter().zip(vs) {
                    inputs.push(self.convert(s, e.from, &e.known, v, rep)?);
                }
                phis.push((r, rep, inputs));
            }
        }
        if let [_] = edges[..] {
            let from = edges.remove(0).from;
            for (r, _, inputs) in phis {
                known.registers[r] = Some(inputs[0]);
            }
            // Where only one way leads, no new block is needed
            return Ok((from, known));
        }
        let block = self.g.add_block();
        for e in &edges {
            self.g.push(e.from, Op::Jump(block), Rep::None);
        }
        for (r, rep, inputs) in phis {
            known.registers[r] = Some(self.g.push_phi(block, inputs, rep));
        }
        Ok((block, known))
    }
}

/// No language: what does not depend on one is asked of it.
#[derive(Debug)]
struct Nothing;

impl Language for Nothing {
    type Node = crate::plain::NoNode;
    type Func = ();
    type Object = ();
}
