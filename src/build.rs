//! From the bytecode of a language to a graph: the way through the code, what each register is on it, loops, calls gone into, and the frames to go back to.
//!
//! The language says of an instruction what it reads and writes and where it goes ([`Source::step`]), and makes nodes of it ([`Source::translate`]). It may
//! keep facts about values, which go from block to block with them.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::flow::{self, Bits};
use crate::frame::Frame;
use crate::graph::{FrameState, Graph, Language, Loop, Object, Slot};
use crate::op::{self, B, Fs, Op, Rep, V};
use crate::source::{Fact, Flow, Source, Step};

type Func<S> = <<S as Source>::Language as Language>::Func;
type Node<S> = <<S as Source>::Language as Language>::Node;
type Kind<S> = <<S as Source>::Language as Language>::Object;

/// Calls in calls that are gone into.
const INLINE_DEPTH: u32 = 4;
/// The instructions of a function that is.
const INLINE_SIZE: usize = 80;
/// And of all of them in a graph.
const INLINE_TOTAL: usize = 500;

/// An object nobody has seen: it is only its fields.
struct Virtual<O> {
    /// The value that stands for it.
    id: V,
    kind: O,
    /// Real values, or others that are not made.
    fields: Vec<V>,
}

/// A store that is put off.
#[derive(Clone, Copy)]
struct Write {
    address: V,
    offset: i32,
    value: V,
}

/// What is known where one instruction ends and another starts.
struct Known<S: Source> {
    /// Of the function a graph is of, then those of each call that was gone into. One without a value is read by nobody.
    registers: Vec<Option<V>>,
    objects: Vec<Virtual<Kind<S>>>,
    /// In their order; one place once.
    writes: Vec<Write>,
    facts: Vec<S::Fact>,
}

/// Where a value is in `Known`.
#[derive(Clone, Copy)]
enum Spot {
    Register(usize),
    Write(usize),
    /// Of the object that is this value.
    Field(V, usize),
}

impl Spot {
    /// The first number of a spot that is no register.
    const REST: usize = 1 << 32;

    /// A number for the `i`-th of the spots, the same in every round.
    fn number(self, i: usize) -> usize {
        if let Self::Register(r) = self { r } else { Self::REST + i }
    }
}

impl<S: Source> Default for Known<S> {
    fn default() -> Self {
        Self { registers: Vec::new(), objects: Vec::new(), writes: Vec::new(), facts: Vec::new() }
    }
}

impl<S: Source> Clone for Known<S> {
    fn clone(&self) -> Self {
        let objects = self.objects.iter().map(|o| Virtual { id: o.id, kind: o.kind.clone(), fields: o.fields.clone() }).collect();
        Self { registers: self.registers.clone(), objects, writes: self.writes.clone(), facts: self.facts.clone() }
    }
}

impl<S: Source> Known<S> {
    fn object(&self, v: V) -> Option<&Virtual<Kind<S>>> {
        self.objects.iter().find(|o| o.id == v)
    }

    /// Every spot that has a value; of an object's fields after what comes before it in `objects`.
    fn spots(&self) -> Vec<Spot> {
        let registers = (0..self.registers.len()).filter(|&r| self.registers[r].is_some()).map(Spot::Register);
        let fields = self.objects.iter().flat_map(|o| (0..o.fields.len()).map(|i| Spot::Field(o.id, i)));
        registers.chain((0..self.writes.len()).map(Spot::Write)).chain(fields).collect()
    }

    fn at(&self, spot: Spot) -> Option<V> {
        match spot {
            Spot::Register(r) => self.registers[r],
            Spot::Write(i) => self.writes.get(i).map(|w| w.value),
            Spot::Field(id, i) => self.object(id)?.fields.get(i).copied(),
        }
    }

    fn put(&mut self, spot: Spot, v: V) {
        match spot {
            Spot::Register(r) => self.registers[r] = Some(v),
            Spot::Write(i) => self.writes[i].value = v,
            Spot::Field(id, i) => self.objects.iter_mut().filter(|o| o.id == id).for_each(|o| o.fields[i] = v),
        }
    }

    fn replace(&mut self, from: V, to: V) {
        for spot in self.spots() {
            if self.at(spot) == Some(from) {
                self.put(spot, to);
            }
        }
    }

    /// Whether `v` is `id`, or an object that has it somewhere.
    fn holds(&self, v: V, id: V) -> bool {
        v == id || self.object(v).is_some_and(|o| o.fields.iter().any(|&f| self.holds(f, id)))
    }

    /// Forgets the objects nobody has any more.
    fn prune(&mut self) {
        let mut seen: Vec<V> = Vec::new();
        let mut work: Vec<V> = self.registers.iter().flatten().copied().chain(self.writes.iter().map(|w| w.value)).collect();
        while let Some(v) = work.pop() {
            if let Some(o) = self.object(v).filter(|_| !seen.contains(&v)) {
                seen.push(v);
                work.extend(&o.fields);
            }
        }
        self.objects.retain(|o| seen.contains(&o.id));
    }

    /// Whether both have put off stores to the same places, of values `fit` says yes to.
    fn same_writes(&self, other: &Self, fit: impl Fn(V, V) -> bool) -> bool {
        self.writes.len() == other.writes.len() && self.writes.iter().zip(&other.writes).all(|(a, b)| (a.address, a.offset) == (b.address, b.offset) && fit(a.value, b.value))
    }
}

/// A block without an end yet, and what is known there.
type Place<S> = (B, Known<S>);

/// A way to an instruction: a block of its own, without an end yet.
struct Edge<S: Source> {
    from: B,
    known: Known<S>,
}

/// A loop's head, whose phis wait for the ways back to it.
struct Head<S: Source> {
    block: B,
    /// With the phis.
    known: Known<S>,
    phis: Vec<(Spot, V)>,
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
    edges: BTreeMap<u32, Vec<Edge<S>>>,
    heads: BTreeMap<u32, Head<S>>,
    /// The ways out of a function that is called, with what they return.
    returns: Vec<(Edge<S>, V)>,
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
    fn retain(&self, known: &mut Known<S>, keep: impl Fn(usize) -> bool) {
        for (r, v) in known.registers[self.base..].iter_mut().enumerate() {
            *v = v.filter(|_| keep(r));
        }
    }

    /// Forgets what nobody reads from `pc` on.
    fn settle(&self, pc: u32, known: &mut Known<S>) {
        self.retain(known, |r| self.live[pc as usize].has(r));
        known.prune();
    }

    /// Whether what catches something thrown at `pc` reads the register.
    fn caught(&self, pc: u32, r: usize) -> bool {
        self.steps[pc as usize].seldom.iter().any(|&t| self.live[t as usize].has(r))
    }

    /// What to go on with at `pc`, of this function's registers those `keep` says yes to.
    fn state(&self, pc: u32, known: &Known<S>, keep: impl Fn(usize) -> bool) -> FrameState<S::Language> {
        let mut made = Vec::new();
        let mut objects = Vec::new();
        let mut slot = |v: Option<V>| v.map_or(Slot::Dead, |v| Self::slot(known, v, &mut made, &mut objects));
        let own = known.registers[self.base..].iter().enumerate().map(|(r, v)| slot(v.filter(|_| keep(r)))).collect();
        let mut frames = vec![Frame { func: self.func.clone(), pc, ret: self.ret, slots: own }];
        let mut caller = &self.caller;
        while let Some(c) = caller {
            let slots = known.registers[c.registers.clone()].iter().copied().map(&mut slot).collect();
            frames.push(Frame { func: c.func.clone(), pc: c.pc, ret: c.ret, slots });
            caller = &c.next;
        }
        frames.reverse();
        let writes = known.writes.iter().map(|w| (w.address, w.offset, slot(Some(w.value)))).collect();
        FrameState { frames, objects, writes, awaits: None }
    }

    /// The value, or the object of the state it is; `made` are those that are in `objects` already.
    fn slot(known: &Known<S>, v: V, made: &mut Vec<V>, objects: &mut Vec<Object<Kind<S>>>) -> Slot {
        let Some(o) = known.object(v) else { return Slot::Value(v) };
        let i = made.iter().position(|&x| x == v).unwrap_or_else(|| {
            let fields = o.fields.iter().map(|&f| Self::slot(known, f, made, objects)).collect();
            made.push(v);
            objects.push(Object { kind: o.kind.clone(), fields });
            made.len() - 1
        });
        Slot::Object(op::index(i))
    }
}

struct Walk<L: Language> {
    g: Graph<L>,
    found: Found,
    /// Something more was found: the graph is built again.
    again: bool,
    /// No loop carries what is not made or put off.
    careful: bool,
    /// The instructions of all calls gone into.
    inlined: usize,
}

/// What one round of building finds that the next has to know from the start.
#[derive(Default)]
struct Found {
    /// The types of registers at the heads of loops that turned out to be others than those the loop is entered with, by function on its way, instruction
    /// and spot.
    wider: BTreeMap<(u32, u32, usize), Rep>,
    /// By function on its way and instruction: the loops nothing is put off around, neither objects nor stores.
    real: BTreeSet<(u32, u32)>,
    /// By function on its way and instruction: those nothing goes on after, though the language said it may.
    stops: BTreeSet<(u32, u32)>,
    /// By the caller's and the instruction: the number of the call.
    calls: BTreeMap<(u32, u32), u32>,
}

/// The instruction being translated.
pub struct Here<'b, S: Source> {
    source: &'b S,
    walk: &'b mut Walk<S::Language>,
    act: &'b Act<S>,
    known: Known<S>,
    at: B,
    pc: u32,
    /// The objects that were made, by what stood for them.
    made: Vec<(V, V)>,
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

    /// The value of a register, or what stands for an object ([`object`](Self::object)). Only what the instruction's `step` says it reads is sure to have one.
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

    /// The frames after a call that sets the register `ret`, before it is set: they wait for the result, or have what is read where something thrown is
    /// caught.
    pub fn state_called(&mut self, ret: usize) -> Fs {
        let (act, pc) = (self.act, self.pc);
        let after = &act.live[pc as usize + 1];
        let state = act.state(pc + 1, &self.known, |r| r != ret && after.has(r) || act.caught(pc, r));
        self.walk.g.add_state(FrameState { awaits: Some(op::index(ret)), ..state })
    }

    /// The code is right only as long as this holds.
    pub fn assume(&mut self, a: <S::Language as Language>::Assumption) {
        self.walk.g.assume(a);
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

    // ---- objects and stores that may never be ----

    /// An object with these fields, which is not made as long as nobody has to see it: what stands for it. Only registers, fields of others like it, and
    /// stores that are put off may have that; for anything else it is made [`real`](Self::real).
    pub fn create(&mut self, kind: Kind<S>, fields: Vec<V>) -> V {
        let id = self.walk.g.stand_in(Rep::Word);
        self.known.objects.push(Virtual { id, kind, fields });
        id
    }

    /// The kind and the fields of what is not made; `None` of any other value.
    pub fn object(&self, v: V) -> Option<(&Kind<S>, &[V])> {
        self.known.object(v).map(|o| (&o.kind, &o.fields[..]))
    }

    /// Changes a field of what is not made. False when it is, or had to be now as `to` has it somewhere.
    pub fn set_field(&mut self, v: V, field: usize, to: V) -> Result<bool, String> {
        if self.known.object(v).is_none() {
            return Ok(false);
        }
        if self.known.holds(to, v) {
            self.real(v)?;
            return Ok(false);
        }
        self.known.put(Spot::Field(v, field), to);
        Ok(true)
    }

    /// The value itself; of an object that is not made, after making it.
    pub fn real(&mut self, v: V) -> Result<V, String> {
        let Some(i) = self.known.objects.iter().position(|o| o.id == v) else {
            return Ok(self.latest(v));
        };
        let o = self.known.objects.remove(i);
        let fields = o.fields.iter().map(|&f| self.real(f)).collect::<Result<Vec<_>, _>>()?;
        let source = self.source;
        let real = source.make(self, &o.kind, &fields)?;
        self.known.replace(v, real);
        self.made.push((v, real));
        Ok(real)
    }

    /// The value as it is now: when it stood for an object that was made in this instruction, that. It may still stand for one that is not.
    pub fn latest(&self, v: V) -> V {
        self.made.iter().find(|x| x.0 == v).map_or(v, |x| x.1)
    }

    /// Stores the value later, or never when it is stored over before anybody looks. Whoever reads memory that may be this one, or lets others read it,
    /// has to look at [`pending`](Self::pending) or [`flush`](Self::flush).
    pub fn put_off(&mut self, address: V, offset: i32, value: V) {
        // Two addresses may be the same place: the last store is the last
        self.known.writes.retain(|w| (w.address, w.offset) != (address, offset));
        self.known.writes.push(Write { address, offset, value });
    }

    /// What was put off for this place. Stores after it, at other values that may be the same address, may have changed it: `None` then as well.
    pub fn pending(&self, address: V, offset: i32) -> Option<V> {
        self.known.writes.last().filter(|w| (w.address, w.offset) == (address, offset)).map(|w| w.value)
    }

    /// Does the stores that were put off.
    pub fn flush(&mut self) -> Result<(), String> {
        let source = self.source;
        for w in core::mem::take(&mut self.known.writes) {
            let value = self.real(w.value)?;
            source.write(self, w.address, w.offset, value)?;
        }
        Ok(())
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
    /// Rounds after which nothing new may be found.
    const ROUNDS: usize = 32;
    /// Rounds after which nothing is put off around any loop.
    const CAREFUL: usize = 8;

    /// The graph of `s`, entered at instruction `start`: 0, or the head of a loop that runs in the interpreter already.
    ///
    /// Entering it or a function it calls, and every jump to the same or an earlier instruction, takes 1 from the budget and polls, with the frames of where
    /// it goes. An interpreter that does the same can stand in at any time.
    pub fn build<S: Source<Language = L>>(s: &S, start: u32) -> Result<Self, String> {
        let mut found = Found::default();
        for round in 0..Self::ROUNDS {
            let mut walk = Walk { g: Self::default(), found, again: false, careful: round >= Self::CAREFUL, inlined: 0 };
            let act = Act::new(s, 0, start, &walk.found.stops);
            let known = Known { registers: vec![None; s.registers()], ..Known::default() };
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
    fn run<S: Source<Language = L>>(
        &mut self,
        s: &S,
        mut act: Act<S>,
        start: u32,
        at: B,
        known: Known<S>,
        enter: impl FnOnce(&mut Here<'_, S>) -> Result<(), String>,
    ) -> Result<Vec<(Edge<S>, V)>, String> {
        let mut known = known;
        self.here(s, &act, start, at, &mut known, enter)?;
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

    /// Has `f` push instructions at the end of `at`.
    fn here<S: Source<Language = L>, T>(&mut self, s: &S, act: &Act<S>, pc: u32, at: B, known: &mut Known<S>, f: impl FnOnce(&mut Here<'_, S>) -> T) -> T {
        let mut here = Here { source: s, walk: self, act, known: core::mem::take(known), at, pc, made: Vec::new() };
        let x = f(&mut here);
        *known = here.known;
        x
    }

    #[expect(clippy::redundant_closure_for_method_calls, reason = "the method is of one lifetime only")]
    fn flush<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, pc: u32, at: B, known: &mut Known<S>) -> Result<(), String> {
        self.here(s, act, pc, at, known, |h| h.flush())
    }

    fn state<S: Source<Language = L>>(&mut self, act: &Act<S>, pc: u32, known: &Known<S>) -> Fs {
        let state = act.state(pc, known, |r| act.live[pc as usize].has(r));
        self.g.add_state(state)
    }

    /// Whether there is a type for both. One address can seem to be of two records where not both ways can be gone.
    fn fit<S: Source<Language = L>>(&self, s: &S, a: V, b: V) -> bool {
        s.join(self.g.inst(a).rep, self.g.inst(b).rep).is_some()
    }

    fn charge<S: Source<Language = L>>(&mut self, act: &Act<S>, at: B, to: u32, known: &Known<S>) {
        let fs = self.state(act, to, known);
        self.g.push(at, Op::Charge(1), Rep::None);
        self.g.push(at, Op::Poll(fs), Rep::None);
    }

    /// The instructions of the block that starts at `b`.
    fn block<S: Source<Language = L>>(&mut self, s: &S, act: &mut Act<S>, b: u32, mut at: B, mut known: Known<S>) -> Result<(), String> {
        let mut pc = b;
        loop {
            if self.found.stops.contains(&(act.id, pc)) {
                // The order of the blocks is of code that ends here, so it does, whatever is known of its values in this round
                let fs = self.state(act, pc, &known);
                self.g.push(at, Op::Deopt(fs), Rep::None);
                return Ok(());
            }
            let flow = self.here(s, act, pc, at, &mut known, |h| s.translate(h))?;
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
                        let v = self.here(s, act, pc, at, &mut known, |h| h.flush().and_then(|()| h.real(v)))?;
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
    fn inline<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, pc: u32, way: Edge<S>, callee: &S, args: &[V], ret: usize) -> Result<Option<Place<S>>, String> {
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
        let back = |(mut way, v): (Edge<S>, V)| {
            way.known.registers.truncate(base);
            way.known.registers[act.base + ret] = Some(v);
            act.settle(pc + 1, &mut way.known);
            way
        };
        let ways: Vec<_> = returns.into_iter().map(back).collect();
        if ways.is_empty() { Ok(None) } else { self.meet(s, act, pc + 1, ways, &[]).map(Some) }
    }

    /// Goes from the end of the instruction at `pc` to the one at `to`.
    fn go<S: Source<Language = L>>(&mut self, s: &S, act: &mut Act<S>, pc: u32, from: B, to: u32, mut known: Known<S>) -> Result<(), String> {
        act.settle(to, &mut known);
        if to <= pc {
            self.charge(act, from, to, &known);
        }
        let Some(head) = act.heads.get(&to) else {
            act.edges.entry(to).or_default().push(Edge { from, known });
            return Ok(());
        };
        // Back to a loop's head
        let Some(objects) = self.carry(s, act, to, from, head, &mut known)? else {
            self.found.real.insert((act.id, to));
            // The spots after the registers are others now
            self.found.wider.retain(|k, _| k.2 < Spot::REST);
            self.again = true;
            return Ok(());
        };
        let mut inputs = Vec::with_capacity(head.phis.len());
        for (i, &(spot, phi)) in head.phis.iter().enumerate() {
            let v = known.at(Self::carried(&objects, spot)).ok_or_else(|| format!("value {i} is missing on the way to {to}"))?;
            let (want, have) = (self.g.inst(phi).rep, self.g.inst(v).rep);
            let joined = s.join(want, have).ok_or_else(|| format!("value {i} is {want:?} and {have:?} at {to}"))?;
            if joined == want {
                inputs.push(self.convert(s, act, to, from, &mut known, v, want)?);
            } else {
                self.found.wider.insert((act.id, to, spot.number(i)), joined);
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

    /// The spot on the way back that is `spot` at the head, where `objects` are the objects of both.
    fn carried(objects: &[(V, V)], spot: Spot) -> Spot {
        match spot {
            Spot::Field(id, i) => Spot::Field(objects.iter().find(|x| x.0 == id).map_or(id, |x| x.1), i),
            spot => spot,
        }
    }

    /// Which object that is not made on the way back is which at the head, when each round has the same there; what else goes into a phi is made.
    fn carry<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, to: u32, from: B, head: &Head<S>, known: &mut Known<S>) -> Result<Option<Vec<(V, V)>>, String> {
        if head.known.writes.is_empty() {
            self.flush(s, act, to, from, known)?;
        }
        if !head.known.same_writes(known, |a, b| self.fit(s, a, b)) {
            return Ok(None);
        }
        let mut pairs: Vec<(V, V)> = Vec::new();
        // An object's fields come to be looked at once it has a partner
        let mut work = head.known.spots();
        work.retain(|x| !matches!(x, Spot::Field(..)));
        while let Some(spot) = work.pop() {
            let Some(h) = head.known.at(spot).and_then(|h| head.known.object(h)) else { continue };
            let Some(b) = known.at(Self::carried(&pairs, spot)).and_then(|b| known.object(b)) else { return Ok(None) };
            match pairs.iter().find(|x| x.0 == h.id || x.1 == b.id) {
                Some(&pair) if pair == (h.id, b.id) => {}
                None if h.kind == b.kind && h.fields.len() == b.fields.len() => {
                    pairs.push((h.id, b.id));
                    work.extend((0..h.fields.len()).map(|i| Spot::Field(h.id, i)));
                }
                // One of the head would be two, or two one
                _ => return Ok(None),
            }
        }
        for &(spot, _) in &head.phis {
            if let Some(v) = known.at(Self::carried(&pairs, spot)) {
                self.here(s, act, to, from, known, |h| h.real(v))?;
            }
            // It was also, or was in, something that had to be made
            if pairs.iter().any(|x| known.object(x.1).is_none()) {
                return Ok(None);
            }
        }
        Ok(Some(pairs))
    }

    /// `v` as `to` at the end of block `at`, on the way to `pc`.
    #[expect(clippy::too_many_arguments, reason = "the parts of a way")]
    fn convert<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, pc: u32, at: B, known: &mut Known<S>, v: V, to: Rep) -> Result<V, String> {
        if self.g.inst(v).rep == to {
            return Ok(v);
        }
        self.here(s, act, pc, at, known, |h| s.convert(h, v, to))
    }

    /// The block of the graph the code at `to` starts in, and what is known there.
    fn enter<S: Source<Language = L>>(&mut self, s: &S, act: &mut Act<S>, to: u32, mut edges: Vec<Edge<S>>, head: bool) -> Result<Place<S>, String> {
        if head && (self.careful || self.found.real.contains(&(act.id, to))) {
            for e in &mut edges {
                self.here(s, act, to, e.from, &mut e.known, |h| {
                    h.flush()?;
                    while let Some(id) = h.known.objects.first().map(|o| o.id) {
                        h.real(id)?;
                    }
                    Ok::<_, String>(())
                })?;
            }
        }
        let wider: Vec<(usize, Rep)> = self.found.wider.range((act.id, to, 0)..=(act.id, to, usize::MAX)).map(|(k, rep)| (k.2, *rep)).collect();
        let (before, mut known) = self.meet(s, act, to, edges, &wider)?;
        if !head {
            return Ok((before, known));
        }
        let state = self.state(act, to, &known);
        let block = self.g.add_block();
        self.g.push(before, Op::Jump(block), Rep::None);
        let mut phis = Vec::new();
        for spot in known.spots() {
            if let Some(v) = known.at(spot).filter(|&v| known.object(v).is_none()) {
                let phi = self.g.push_phi(block, vec![v], self.g.inst(v).rep);
                known.put(spot, phi);
                phis.push((spot, phi));
            }
        }
        known.facts.retain(Fact::lasts);
        self.g.add_loop(Loop { header: block, preheader: before, state });
        act.heads.insert(to, Head { block, known: known.clone(), phis });
        Ok((block, known))
    }

    /// One block where these ways meet; each has a value for every register that is read there. One of `wider` is of the type there at least.
    fn meet<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, to: u32, mut edges: Vec<Edge<S>>, wider: &[(usize, Rep)]) -> Result<Place<S>, String> {
        self.unite(s, act, to, &mut edges)?;
        let mut known = edges[0].known.clone();
        known.facts.retain(|f| edges.iter().all(|e| e.known.facts.contains(f)));
        let mut phis = Vec::new();
        // Counted as the phis of a loop's head are: only values that are there
        let real = known.spots().into_iter().filter(|&x| known.at(x).is_some_and(|v| known.object(v).is_none()));
        for (i, spot) in real.enumerate() {
            let vs: Vec<V> = edges.iter().filter_map(|e| e.known.at(spot)).collect();
            let mut rep = wider.iter().find(|x| x.0 == spot.number(i)).map_or(self.g.inst(vs[0]).rep, |x| x.1);
            for &v in &vs {
                let have = self.g.inst(v).rep;
                rep = s.join(rep, have).ok_or_else(|| format!("value {i} is {rep:?} and {have:?} at {to}"))?;
            }
            if vs.iter().any(|&v| v != vs[0] || self.g.inst(v).rep != rep) {
                let mut inputs = Vec::with_capacity(vs.len());
                for (e, v) in edges.iter_mut().zip(vs) {
                    inputs.push(self.convert(s, act, to, e.from, &mut e.known, v, rep)?);
                }
                phis.push((spot, rep, inputs));
            }
        }
        if let [_] = edges[..] {
            let from = edges.remove(0).from;
            for (spot, _, inputs) in phis {
                known.put(spot, inputs[0]);
            }
            // Where only one way leads, no new block is needed
            return Ok((from, known));
        }
        let block = self.g.add_block();
        for e in &edges {
            self.g.push(e.from, Op::Jump(block), Rep::None);
        }
        for (spot, rep, inputs) in phis {
            let phi = self.g.push_phi(block, inputs, rep);
            known.put(spot, phi);
        }
        Ok((block, known))
    }

    /// Has the ways that meet agree on what is not made and what is put off: every spot has the same object on all of them, or a real value.
    fn unite<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, to: u32, edges: &mut [Edge<S>]) -> Result<(), String> {
        if edges.iter().any(|e| !e.known.same_writes(&edges[0].known, |a, b| self.fit(s, a, b))) {
            for e in &mut *edges {
                self.flush(s, act, to, e.from, &mut e.known)?;
            }
        }
        if let Some(r) = (0..edges[0].known.registers.len()).find(|&r| edges.iter().any(|e| e.known.registers[r].is_some() != edges[0].known.registers[r].is_some())) {
            return Err(format!("register {r} has no value on some way to {to}"));
        }
        loop {
            let mut changed = false;
            for e in &mut *edges {
                e.known.prune();
            }
            for spot in edges[0].known.spots() {
                let vs: Vec<Option<V>> = edges.iter().map(|e| e.known.at(spot)).collect();
                // Of a field: the object is made on another way, so whoever has it differs, too
                if vs.iter().any(Option::is_none) || vs.iter().all(|v| *v == vs[0]) {
                    continue;
                }
                for (e, v) in edges.iter_mut().zip(vs) {
                    if let Some(v) = v.filter(|&v| e.known.object(v).is_some()) {
                        self.here(s, act, to, e.from, &mut e.known, |h| h.real(v))?;
                        changed = true;
                    }
                }
            }
            if !changed {
                return Ok(());
            }
        }
    }
}
