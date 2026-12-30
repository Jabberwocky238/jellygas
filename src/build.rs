//! From the bytecode of a language to a graph: the way through the code, what each register is on it, loops, calls gone into, and the frames to go back to.
//!
//! The language says of an instruction what it reads and writes and where it goes ([`Source::step`]), and makes nodes of it ([`Source::translate`]). It may
//! keep facts about values, which go from block to block with them.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::flow::{self, Bits};
use crate::frame::Frame;
use crate::graph::{FrameState, Graph, Language, Loop, Slot};
use crate::op::{self, B, Fs, Op, Rep, V};
use crate::source::{Fact, Flow, Source, Step};

type Func<S> = <<S as Source>::Language as Language>::Func;
type Node<S> = <<S as Source>::Language as Language>::Node;

/// Calls in calls that are gone into.
const INLINE_DEPTH: u32 = 4;
/// The instructions of a function that is.
const INLINE_SIZE: usize = 80;
/// And of all of them in a graph.
const INLINE_TOTAL: usize = 500;

/// What is known where one instruction ends and another starts.
struct Known<F> {
    /// Of the function a graph is of, then those of each call that was gone into. One without a value is read by nobody.
    registers: Vec<Option<V>>,
    facts: Vec<F>,
}

impl<F: Clone> Clone for Known<F> {
    fn clone(&self) -> Self {
        Self { registers: self.registers.clone(), facts: self.facts.clone() }
    }
}

/// A block without an end yet, and what is known there.
type Place<F> = (B, Known<F>);

/// A way to an instruction: a block of its own, without an end yet.
struct Edge<F> {
    from: B,
    known: Known<F>,
}

/// A loop's head, whose phis wait for the ways back to it.
struct Head {
    block: B,
    /// The registers live there, each with its phi.
    phis: Vec<(usize, V)>,
}

/// A frame that has called another.
struct Caller<F> {
    func: F,
    /// After the call.
    pc: u32,
    ret: Option<u32>,
    /// Its registers in `Known::registers`.
    registers: core::ops::Range<usize>,
    next: Option<Rc<Self>>,
}

/// A function on its way into the graph: the one the graph is of, or one that is called.
struct Act<S: Source> {
    /// Which call it is, the same in every round.
    id: u32,
    /// How many calls it is in.
    level: u32,
    func: Func<S>,
    /// The register of the caller its result goes to.
    ret: Option<u32>,
    caller: Option<Rc<Caller<Func<S>>>>,
    /// Its first register in `Known::registers`.
    base: usize,
    steps: Vec<Step>,
    /// By instruction: the registers somebody reads from there on.
    live: Vec<Bits>,
    /// Where blocks start, in the order they are built in, in which only loops go back.
    order: Vec<u32>,
    /// The places in that order.
    rank: BTreeMap<u32, usize>,
    /// The ways to the blocks that are not built yet.
    edges: BTreeMap<u32, Vec<Edge<S::Fact>>>,
    heads: BTreeMap<u32, Head>,
    /// The ways out of a function that is called, with what they return.
    returns: Vec<(Edge<S::Fact>, V)>,
}

impl<S: Source> Act<S> {
    /// `stops`: the instructions nothing goes on after.
    fn new(s: &S, id: u32, start: u32, stops: &BTreeSet<(u32, u32)>) -> Self {
        let mut steps: Vec<Step> = (0..op::index(s.instructions())).map(|pc| s.step(pc)).collect();
        // The interpreter does go on after them: what it reads there is live before
        let live = flow::live(&steps, s.registers());
        for &(_, pc) in stops.range((id, 0)..=(id, u32::MAX)) {
            let step = &mut steps[pc as usize];
            step.targets.clear();
            step.next = false;
        }
        let order = flow::blocks(&steps, start);
        Self {
            id,
            level: 0,
            func: s.func(),
            ret: None,
            caller: None,
            base: 0,
            live,
            steps,
            rank: order.iter().copied().zip(0..).collect(),
            order,
            edges: BTreeMap::new(),
            heads: BTreeMap::new(),
            returns: Vec::new(),
        }
    }

    /// The instructions a way goes back to: no later than the block it comes from.
    fn loops(&self) -> BTreeSet<u32> {
        let mut heads = BTreeSet::new();
        for (pc, step) in (0..).zip(&self.steps) {
            let Some(from) = self.rank.range(..=pc).next_back().map(|x| *x.1) else { continue };
            let next = step.next.then_some(pc + 1);
            heads.extend(step.targets.iter().copied().chain(next).filter(|to| self.rank.get(to).is_some_and(|&to| to <= from)));
        }
        heads
    }

    /// Forgets the registers of this function `keep` says no to.
    fn retain(&self, known: &mut Known<S::Fact>, keep: impl Fn(usize) -> bool) {
        for (r, v) in known.registers[self.base..].iter_mut().enumerate() {
            *v = v.filter(|_| keep(r));
        }
    }

    /// Forgets what nobody reads from `pc` on.
    fn settle(&self, pc: u32, known: &mut Known<S::Fact>) {
        self.retain(known, |r| self.live[pc as usize].has(r));
    }

    /// Whether what catches something thrown at `pc` reads the register.
    fn caught(&self, pc: u32, r: usize) -> bool {
        self.steps[pc as usize].seldom.iter().any(|&t| self.live[t as usize].has(r))
    }

    /// The frames to go on with at `pc`, this function's with the registers `keep` says yes to.
    fn frames(&self, pc: u32, known: &Known<S::Fact>, keep: impl Fn(usize) -> bool) -> Vec<Frame<Func<S>, Vec<Slot>>> {
        let slot = |v: Option<V>| v.map_or(Slot::Dead, Slot::Value);
        let own = known.registers[self.base..].iter().enumerate().map(|(r, v)| slot(v.filter(|_| keep(r)))).collect();
        let mut frames = vec![Frame { func: self.func.clone(), pc, ret: self.ret, slots: own }];
        let mut caller = &self.caller;
        while let Some(c) = caller {
            let slots = known.registers[c.registers.clone()].iter().copied().map(slot).collect();
            frames.push(Frame { func: c.func.clone(), pc: c.pc, ret: c.ret, slots });
            caller = &c.next;
        }
        frames.reverse();
        frames
    }
}

struct Walk<L: Language> {
    g: Graph<L>,
    found: Found,
    /// Something more was found: the graph is built again.
    again: bool,
    /// The instructions of all calls gone into.
    inlined: usize,
}

/// What one round of building finds that the next has to know from the start.
#[derive(Default)]
struct Found {
    /// The types of registers at the heads of loops that turned out to be others than those the loop is entered with, by function on its way, instruction
    /// and register.
    wider: BTreeMap<(u32, u32, usize), Rep>,
    /// By function on its way and instruction: those nothing goes on after, though the language said it may.
    stops: BTreeSet<(u32, u32)>,
    /// By the caller's and the instruction: the number of the call.
    calls: BTreeMap<(u32, u32), u32>,
}

/// The instruction being translated.
pub struct Here<'b, S: Source> {
    walk: &'b mut Walk<S::Language>,
    act: &'b Act<S>,
    known: Known<S::Fact>,
    at: B,
    pc: u32,
}

impl<S: Source> Here<'_, S> {
    pub fn pc(&self) -> u32 {
        self.pc
    }

    /// In how many calls that were gone into the instruction is.
    pub fn level(&self) -> u32 {
        self.act.level
    }

    pub fn graph(&self) -> &Graph<S::Language> {
        &self.walk.g
    }

    pub fn push(&mut self, op: Op<Node<S>>, rep: Rep) -> V {
        self.walk.g.push(self.at, op, rep)
    }

    /// The value of a register. Only what the instruction's `step` says it reads is sure to have one.
    pub fn get(&self, register: usize) -> V {
        self.known.registers[self.act.base + register].unwrap_or_else(|| panic!("r{register} is dead at {}", self.pc))
    }

    pub fn set(&mut self, register: usize, v: V) {
        self.known.registers[self.act.base + register] = Some(v);
    }

    /// Whether somebody reads the register from this instruction on.
    pub fn is_live(&self, register: usize) -> bool {
        self.act.live[self.pc as usize].has(register)
    }

    /// The frames before this instruction, to do it again.
    pub fn state(&mut self) -> Fs {
        self.walk.state(self.act, self.pc, &self.known)
    }

    /// The frames after this instruction, when it has set its registers, to go on with the next one.
    pub fn state_after(&mut self) -> Fs {
        self.walk.state(self.act, self.pc + 1, &self.known)
    }

    /// The frames of a call that has thrown, before a register is set: they go on after it, but have only what is read where it is caught.
    pub fn state_thrown(&mut self) -> Fs {
        let frames = self.act.frames(self.pc + 1, &self.known, |r| self.act.caught(self.pc, r));
        self.walk.g.add_state(FrameState { frames, ..FrameState::default() })
    }

    /// Whether a call of `callee` may be gone into: it is small, and so is everything that was.
    pub fn may_inline(&self, callee: &S) -> bool {
        let n = callee.instructions();
        let mut same = u32::from(self.act.func == callee.func());
        let mut caller = &self.act.caller;
        while let Some(c) = caller {
            same += u32::from(c.func == callee.func());
            caller = &c.next;
        }
        self.act.level < INLINE_DEPTH && n <= INLINE_SIZE && self.walk.inlined + n <= INLINE_TOTAL && same < 2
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

impl<L: Language> Graph<L> {
    /// Rounds after which a loop's types must have settled: a type only ever becomes a wider one.
    const ROUNDS: usize = 16;

    /// The graph of `s`, entered at instruction `start`: 0, or the head of a loop that runs in the interpreter already.
    ///
    /// Entering it or a function it calls, and every jump to the same or an earlier instruction, takes 1 from the budget and polls, with the frames of where
    /// it goes. An interpreter that does the same can stand in at any time.
    pub fn build<S: Source<Language = L>>(s: &S, start: u32) -> Result<Self, String> {
        let mut found = Found::default();
        for _ in 0..Self::ROUNDS {
            let mut walk = Walk { g: Self::default(), found, again: false, inlined: 0 };
            let act = Act::new(s, 0, start, &walk.found.stops);
            let known = Known { registers: vec![None; s.registers()], facts: Vec::new() };
            walk.run(s, act, start, Self::ENTRY, known, |here| s.enter(here))?;
            if !walk.again {
                walk.g.thread();
                return Ok(walk.g);
            }
            found = walk.found;
        }
        Err("the graph does not settle".into())
    }

    /// Takes out blocks that only jump on, where one way leads to them.
    fn thread(&mut self) {
        for b in 1..op::index(self.blocks.len()) {
            let (from, to) = match (&self.blocks[b as usize].insts[..], &self.blocks[b as usize].preds[..]) {
                ([v], [from]) if let Op::Jump(to) = self.insts[*v as usize].op => (*from, to),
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

impl<L: Language> Walk<L> {
    /// Builds a function that is entered at the end of `at`, where `enter` gives its registers values; the ways it returns by.
    #[expect(clippy::type_complexity, reason = "it is what `Act::returns` is")]
    fn run<S: Source<Language = L>>(
        &mut self,
        s: &S,
        mut act: Act<S>,
        start: u32,
        at: B,
        known: Known<S::Fact>,
        enter: impl FnOnce(&mut Here<'_, S>) -> Result<(), String>,
    ) -> Result<Vec<(Edge<S::Fact>, V)>, String> {
        let mut here = Here { walk: self, act: &act, known, at, pc: start };
        enter(&mut here)?;
        let Here { mut known, at, .. } = here;
        act.settle(start, &mut known);
        self.charge(&act, at, start, &known);
        act.edges.entry(start).or_default().push(Edge { from: at, known });
        let heads = act.loops();
        for b in core::mem::take(&mut act.order) {
            let Some(edges) = act.edges.remove(&b) else { continue };
            let (at, known) = self.enter(s, &mut act, b, edges, heads.contains(&b))?;
            self.block(s, &mut act, b, at, known)?;
        }
        // A block came to be reached after its place in the order: some way that was to lead there first does not
        self.again |= !act.edges.is_empty();
        Ok(act.returns)
    }

    fn state<S: Source<Language = L>>(&mut self, act: &Act<S>, pc: u32, known: &Known<S::Fact>) -> Fs {
        let frames = act.frames(pc, known, |r| act.live[pc as usize].has(r));
        self.g.add_state(FrameState { frames, ..FrameState::default() })
    }

    fn charge<S: Source<Language = L>>(&mut self, act: &Act<S>, at: B, to: u32, known: &Known<S::Fact>) {
        let fs = self.state(act, to, known);
        self.g.push(at, Op::Charge(1), Rep::None);
        self.g.push(at, Op::Poll(fs), Rep::None);
    }

    /// The instructions of the block that starts at `b`.
    fn block<S: Source<Language = L>>(&mut self, s: &S, act: &mut Act<S>, b: u32, mut at: B, mut known: Known<S::Fact>) -> Result<(), String> {
        let mut pc = b;
        loop {
            let mut here = Here { walk: self, act, known, at, pc };
            let flow = s.translate(&mut here)?;
            Here { known, at, .. } = here;
            match flow {
                Flow::Next => {}
                Flow::Inline { callee, args, ret } => {
                    let Some(on) = self.inline(s, act, pc, Edge { from: at, known }, &callee, &args, ret)? else {
                        self.stop(act, pc);
                        return Ok(());
                    };
                    (at, known) = on;
                }
                Flow::Jump(t) => return self.go(s, act, pc, at, t, known),
                Flow::Branch(_, x, y) if x == y => return self.go(s, act, pc, at, x, known),
                Flow::Branch(c, x, y) => {
                    let (yes, no) = (self.g.add_block(), self.g.add_block());
                    self.g.push(at, Op::Branch(c, yes, no), Rep::None);
                    self.go(s, act, pc, yes, x, known.clone())?;
                    return self.go(s, act, pc, no, y, known);
                }
                Flow::Return(v) => {
                    if act.caller.is_some() {
                        act.returns.push((Edge { from: at, known }, v));
                    } else {
                        self.g.push(at, Op::Return(v), Rep::None);
                    }
                    return Ok(());
                }
                Flow::End => {
                    self.stop(act, pc);
                    return Ok(());
                }
            }
            if act.rank.contains_key(&(pc + 1)) {
                return self.go(s, act, pc, at, pc + 1, known);
            }
            pc += 1;
            act.settle(pc, &mut known);
        }
    }

    fn stop<S: Source<Language = L>>(&mut self, act: &Act<S>, pc: u32) {
        let step = &act.steps[pc as usize];
        if step.next || !step.targets.is_empty() {
            self.found.stops.insert((act.id, pc));
        }
    }

    /// Goes into the function `callee`, which the instruction at `pc` calls; where that goes on, unless it never does.
    #[expect(clippy::too_many_arguments, reason = "the parts of a call")]
    fn inline<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, pc: u32, way: Edge<S::Fact>, callee: &S, args: &[V], ret: usize) -> Result<Option<Place<S::Fact>>, String> {
        let Edge { from: at, mut known } = way;
        let after = &act.live[pc as usize + 1];
        // The register of the result has the old value where something thrown is caught
        act.retain(&mut known, |r| r != ret && after.has(r) || act.caught(pc, r));
        let next = op::index(self.found.calls.len() + 1);
        let id = *self.found.calls.entry((act.id, pc)).or_insert(next);
        self.inlined += callee.instructions();
        let base = known.registers.len();
        let caller = Caller { func: act.func.clone(), pc: pc + 1, ret: act.ret, registers: act.base..base, next: act.caller.clone() };
        let inner = Act { level: act.level + 1, ret: Some(op::index(ret)), caller: Some(Rc::new(caller)), base, ..Act::new(callee, id, 0, &self.found.stops) };
        known.registers.resize(base + callee.registers(), None);
        let returns = self.run(callee, inner, 0, at, known, |here| callee.enter_inlined(here, args))?;
        let back = |(mut way, v): (Edge<S::Fact>, V)| {
            way.known.registers.truncate(base);
            way.known.registers[act.base + ret] = Some(v);
            act.settle(pc + 1, &mut way.known);
            way
        };
        let ways: Vec<_> = returns.into_iter().map(back).collect();
        if ways.is_empty() { Ok(None) } else { self.meet(s, act, pc + 1, ways, &[]).map(Some) }
    }

    /// Goes from the end of the instruction at `pc` to the one at `to`.
    fn go<S: Source<Language = L>>(&mut self, s: &S, act: &mut Act<S>, pc: u32, from: B, to: u32, mut known: Known<S::Fact>) -> Result<(), String> {
        act.settle(to, &mut known);
        if to <= pc {
            self.charge(act, from, to, &known);
        }
        let Some(head) = act.heads.get(&to) else {
            act.edges.entry(to).or_default().push(Edge { from, known });
            return Ok(());
        };
        // Back to a loop's head
        let mut inputs = Vec::with_capacity(head.phis.len());
        for &(r, phi) in &head.phis {
            let v = known.registers[r].ok_or_else(|| format!("register {r} has no value on the way to {to}"))?;
            let (want, have) = (self.g.inst(phi).rep, self.g.inst(v).rep);
            let joined = s.join(want, have).ok_or_else(|| format!("register {r} is {want:?} and {have:?} at {to}"))?;
            if joined == want {
                inputs.push(self.convert(s, act, to, from, &known, v, want)?);
            } else {
                self.found.wider.insert((act.id, to, r), joined);
                self.again = true;
                inputs.push(v);
            }
        }
        for (&(_, phi), v) in head.phis.iter().zip(inputs) {
            self.g.phi_mut(phi).expect("a phi").push(v);
        }
        self.g.push(from, Op::Jump(head.block), Rep::None);
        Ok(())
    }

    /// `v` as `to` at the end of block `at`, on the way to `pc`.
    #[expect(clippy::too_many_arguments, reason = "the parts of a way")]
    fn convert<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, pc: u32, at: B, known: &Known<S::Fact>, v: V, to: Rep) -> Result<V, String> {
        if self.g.inst(v).rep == to {
            return Ok(v);
        }
        s.convert(&mut Here { known: known.clone(), at, pc, act, walk: self }, v, to)
    }

    /// The block of the graph the code at `to` starts in, and what is known there.
    fn enter<S: Source<Language = L>>(&mut self, s: &S, act: &mut Act<S>, to: u32, edges: Vec<Edge<S::Fact>>, head: bool) -> Result<Place<S::Fact>, String> {
        let wider: Vec<(usize, Rep)> = self.found.wider.range((act.id, to, 0)..=(act.id, to, usize::MAX)).map(|(k, rep)| (k.2, *rep)).collect();
        let (before, mut known) = self.meet(s, act, to, edges, &wider)?;
        if !head {
            return Ok((before, known));
        }
        let state = self.state(act, to, &known);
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
        act.heads.insert(to, Head { block, phis });
        Ok((block, known))
    }

    /// One block where these ways meet; each has a value for every register that is read there. One of `wider` is of the type there at least.
    fn meet<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, to: u32, mut edges: Vec<Edge<S::Fact>>, wider: &[(usize, Rep)]) -> Result<Place<S::Fact>, String> {
        let mut known = edges[0].known.clone();
        known.facts.retain(|f| edges.iter().all(|e| e.known.facts.contains(f)));
        let mut phis = Vec::new();
        for r in 0..known.registers.len() {
            let vs: Vec<V> = edges.iter().filter_map(|e| e.known.registers[r]).collect();
            if vs.is_empty() {
                continue;
            }
            if vs.len() < edges.len() {
                return Err(format!("register {r} has no value on some way to {to}"));
            }
            let mut rep = wider.iter().find(|x| x.0 == r).map_or(self.g.inst(vs[0]).rep, |x| x.1);
            for &v in &vs {
                let have = self.g.inst(v).rep;
                rep = s.join(rep, have).ok_or_else(|| format!("register {r} is {rep:?} and {have:?} at {to}"))?;
            }
            if vs.iter().any(|&v| v != vs[0] || self.g.inst(v).rep != rep) {
                let mut inputs = Vec::with_capacity(vs.len());
                for (e, v) in edges.iter().zip(vs) {
                    inputs.push(self.convert(s, act, to, e.from, &e.known, v, rep)?);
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
