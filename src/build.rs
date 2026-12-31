//! From the bytecode of a language to a graph: the way through the code, what each register is on it, loops, calls gone into, and the frames to go back to.
//!
//! The language says of an instruction what it reads and writes and where it goes ([`Source::step`]), and makes nodes of it ([`Source::translate`]). It may
//! keep facts about values, which go from block to block with them.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::flow::{self, Bits};
use crate::frame::Frame;
use crate::graph::{FrameState, Graph, Language, Loop, Object, Slot};
use crate::op::{self, B, Compare, Fs, Op, Rep, V};
use crate::source::{Fact, Flow, Inlining, Source, Step};

type Func<S> = <<S as Source>::Language as Language>::Func;
type Node<S> = <<S as Source>::Language as Language>::Node;
type Kind<S> = <<S as Source>::Language as Language>::Object;

/// A place in a function as the graph has it: the number of the stage ([`Stage`]) and the instruction.
type At = (u32, u32);

/// A part of a function. One that is entered in the middle of loops can have for each of them, from the inside out, the first round and then the loop, and
/// last the rest; any other has only that.
#[derive(Default)]
struct Stage {
    /// Where the blocks start that are in it; without them it is all.
    blocks: Option<BTreeSet<u32>>,
    /// The head of the loop whose first round it is.
    first: Option<u32>,
}

/// An object nobody has seen: it is only its fields.
struct Virtual<O> {
    /// The value that stands for it.
    id: V,
    kind: O,
    /// Real values, or others that are not made.
    fields: Vec<V>,
}

/// What a place in memory has, mostly as its store is put off.
#[derive(Clone, Copy)]
struct Write {
    address: V,
    offset: i32,
    value: V,
    /// Memory has it already.
    done: bool,
}

impl Write {
    fn place(&self) -> (V, i32) {
        (self.address, self.offset)
    }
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

/// The end of a block that has none yet, and what is known there: where code goes on, or a way to an instruction.
struct Place<S: Source> {
    at: B,
    known: Known<S>,
    /// The price of what ran and is not charged yet.
    owed: u32,
}

/// A loop's head, whose phis wait for the ways back to it.
struct Head<S: Source> {
    block: B,
    /// With the phis.
    known: Known<S>,
    phis: Vec<(Spot, V)>,
    /// The facts it is entered with that a way back may make wrong, and their numbers.
    facts: Vec<(usize, S::Fact)>,
}

impl<S: Source> Head<S> {
    /// What `v` is on a way back, where the spots have the values `at` gives.
    fn back(&self, v: V, at: impl Fn(Spot) -> Option<V>) -> V {
        self.phis.iter().find(|x| x.1 == v).and_then(|x| at(x.0)).unwrap_or(v)
    }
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
    stages: Vec<Stage>,
    /// The ways to the blocks that are not built yet.
    edges: BTreeMap<At, Vec<Place<S>>>,
    heads: BTreeMap<At, Head<S>>,
    /// The ways out of a function that is called, with what they return.
    returns: Vec<(Place<S>, V)>,
}

impl<S: Source> Act<S> {
    /// `stops`: the instructions nothing goes on after.
    fn new(s: &S, id: u32, entered: &[u32], stops: &BTreeSet<(u32, u32)>) -> Self {
        let mut steps: Vec<Step> = (0..op::index(s.instructions())).map(|pc| s.step(pc)).collect();
        // The interpreter does go on after them: what it reads there is live before
        let live = flow::live(&steps, s.registers());
        let around = if let &[at] = entered
            && s.peels()
        {
            flow::around(&steps, at)
        } else {
            Vec::new()
        };
        for &(_, pc) in stops.range((id, 0)..=(id, u32::MAX)) {
            let step = &mut steps[pc as usize];
            step.targets.clear();
            step.next = false;
        }
        let order = if around.is_empty() { flow::blocks(&steps, entered) } else { flow::blocks(&steps, &[0, entered[0]]) };
        let parts = around.into_iter().flat_map(|(head, blocks)| [Stage { blocks: Some(blocks.clone()), first: Some(head) }, Stage { blocks: Some(blocks), first: None }]);
        let stages = parts.chain([Stage::default()]).collect();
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
            stages,
            edges: BTreeMap::new(),
            heads: BTreeMap::new(),
            returns: Vec::new(),
        }
    }

    /// Where code of stage `stage` that goes on at `to` does so.
    fn target(&self, stage: u32, to: u32) -> At {
        let has = |i: &u32| {
            let s = &self.stages[*i as usize];
            s.blocks.as_ref().is_none_or(|b| b.contains(&to)) && !(*i == stage && s.first == Some(to))
        };
        ((stage..op::index(self.stages.len())).find(has).expect("the last stage has everything"), to)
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
        let writes = known.writes.iter().filter(|w| !w.done).map(|w| (w.address, w.offset, slot(Some(w.value)))).collect();
        FrameState { frames, objects, writes, awaits: None, owed: 0 }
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
    /// The ends of `Here::stop_if`, by why and what they charge.
    ends: BTreeMap<(u64, u32), B>,
    /// The first block, when it is of all ways, and the frames at its end.
    first: Option<(B, Fs)>,
}

/// What one round of building finds that the next has to know from the start.
#[derive(Default)]
struct Found {
    /// The types of registers at the heads of loops that turned out to be others than those the loop is entered with, by function on its way, place and spot.
    wider: BTreeMap<(u32, At, usize), Rep>,
    /// By function on its way and place: the loops nothing is put off around, neither objects nor stores.
    real: BTreeSet<(u32, At)>,
    /// The same: those where on a way back nobody knows any more what a place in memory has.
    lost: BTreeSet<(u32, At)>,
    /// With the number of a place in memory: one a loop stores to and puts that off, though nothing is put off when it is entered.
    stored: BTreeSet<(u32, At, usize)>,
    /// With the number of a fact: one that is wrong on a way back.
    wrong: BTreeSet<(u32, At, usize)>,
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
    /// What ran and is not charged yet; besides, the price of this instruction, and of what is left of its block with it.
    owed: u32,
    price: u32,
    rest: u32,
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
        self.walk.state(self.act, self.pc, &self.known, self.owed)
    }

    /// The frames after this instruction, when it has set its registers, to go on with the next one.
    pub fn state_after(&mut self) -> Fs {
        self.walk.state(self.act, self.pc + 1, &self.known, self.owed + self.price)
    }

    /// The frames after a call that sets the register `ret`, before it is set: they wait for the result, or have what is read where something thrown is
    /// caught.
    pub fn state_called(&mut self, ret: usize) -> Fs {
        let (act, pc) = (self.act, self.pc);
        let after = &act.live[pc as usize + 1];
        let state = act.state(pc + 1, &self.known, |r| r != ret && after.has(r) || act.caught(pc, r));
        self.walk.g.add_state(FrameState { awaits: Some(op::index(ret)), owed: self.owed + self.price, ..state })
    }

    /// Notes why the guard `v` goes back ([`Graph::note`]).
    pub fn note(&mut self, v: V, why: u32) {
        self.walk.g.note(v, why);
    }

    /// The node of the language that `v` is, to say more of it than when it was pushed.
    pub fn node_mut(&mut self, v: V) -> Option<&mut Node<S>> {
        self.walk.g.node_mut(v)
    }

    /// Has every register, field and place that has `v` have `to` from now on, which says more of the same value.
    pub fn refine(&mut self, v: V, to: V) {
        self.known.replace(v, to);
    }

    /// Has `f` push instructions at the end of the first block, which everything comes after, with the frames there; `None` when the code is entered at
    /// several places. It may read what was there then, and nothing that is known here.
    pub fn early<T>(&mut self, f: impl FnOnce(&mut Self, Fs) -> T) -> Option<T> {
        let (first, state) = self.walk.first?;
        let end = self.walk.g.block_mut(first).insts.pop().expect("a block with an end");
        let at = core::mem::replace(&mut self.at, first);
        let x = f(self, state);
        assert_eq!(core::mem::replace(&mut self.at, at), first, "the first block is one");
        self.walk.g.block_mut(first).insts.push(end);
        Some(x)
    }

    /// The code is right only as long as this holds.
    pub fn assume(&mut self, a: <S::Language as Language>::Assumption) {
        self.walk.g.assume(a);
    }

    /// Whether a call of `callee` may be gone into: it is small, and so is everything that was.
    pub fn may_inline(&self, callee: &S) -> bool {
        let n = callee.instructions();
        let most: Inlining = self.source.inlining();
        let mut same = u32::from(self.act.func == callee.func());
        let mut caller = &self.act.caller;
        while let Some(c) = caller {
            same += u32::from(c.func == callee.func());
            caller = &c.next;
        }
        self.act.level < most.depth && n <= most.size && self.walk.inlined + n <= most.total && same <= most.same
    }

    /// Has the function have at least so many words on the stack, for `Op::Reserved`.
    pub fn reserve(&mut self, words: u32) {
        self.walk.g.reserve(words);
    }

    // ---- ways within an instruction ----

    /// Ends the block: goes on here when `c` is set, and else, which seldom happens, in the block it gives.
    fn fork(&mut self, c: V) -> B {
        let (on, off) = (self.walk.g.add_block(), self.walk.g.add_block());
        self.walk.g.block_mut(off).cold = true;
        self.walk.g.push(self.at, Op::Branch(c, on, off), Rep::None);
        self.at = on;
        off
    }

    /// Does `f` first unless `c` is set, which it mostly is.
    pub fn unless(&mut self, c: V, f: impl FnOnce(&mut Self) -> Result<(), String>) -> Result<(), String> {
        self.either(c, |_| Ok(()), f)
    }

    /// Does the first when `c` is set and else the second, which seldom happens. The registers they leave meet after that.
    pub fn either(&mut self, c: V, often: impl FnOnce(&mut Self) -> Result<(), String>, seldom: impl FnOnce(&mut Self) -> Result<(), String>) -> Result<(), String> {
        if !(self.known.objects.is_empty() && self.known.writes.is_empty()) {
            return Err(format!("something is put off at {}, and two ways do not part around that", self.pc));
        }
        let known = self.known.clone();
        let off = self.fork(c);
        often(self)?;
        let (on, known) = (core::mem::replace(&mut self.at, off), core::mem::replace(&mut self.known, known));
        seldom(self)?;
        let ways = vec![Place { at: on, known, owed: self.owed }, Place { at: self.at, known: core::mem::take(&mut self.known), owed: self.owed }];
        let place = self.walk.meet(self.source, self.act, self.pc, ways, &[])?;
        (self.at, self.known) = (place.at, place.known);
        Ok(())
    }

    /// Has the function return what `f` gives unless `c` is set, which it mostly is.
    pub fn return_unless(&mut self, c: V, f: impl FnOnce(&mut Self) -> Result<V, String>) -> Result<(), String> {
        let (known, made) = (self.known.clone(), self.made.clone());
        let off = self.fork(c);
        let on = core::mem::replace(&mut self.at, off);
        let v = f(self)?;
        self.walk.pay(self.at, self.owed + self.price);
        self.push(Op::Return(v), Rep::None);
        (self.at, self.known, self.made) = (on, known, made);
        Ok(())
    }

    /// Ends the function for `why` ([`Source::stop`]) when `c` is set, which seldom happens. What the block it is in costs is charged as if all of it
    /// ran, so that it can share the end.
    pub fn stop_if(&mut self, c: V, why: u64) -> Result<(), String> {
        let end = self.end(why)?;
        let on = self.walk.g.add_block();
        self.push(Op::Branch(c, end, on), Rep::None);
        self.at = on;
        Ok(())
    }

    /// The same whatever happens: `Flow::End` comes next.
    pub fn stop(&mut self, why: u64) -> Result<(), String> {
        let end = self.end(why)?;
        self.push(Op::Jump(end), Rep::None);
        Ok(())
    }

    fn end(&mut self, why: u64) -> Result<B, String> {
        let owed = self.owed + self.rest;
        if let Some(&b) = self.walk.ends.get(&(why, owed)) {
            return Ok(b);
        }
        let b = self.walk.g.add_block();
        self.walk.g.block_mut(b).cold = true;
        let mut place = Place { at: b, known: Known { registers: vec![None; self.known.registers.len()], ..Known::default() }, owed };
        let source = self.source;
        let v = self.walk.here(source, self.act, self.pc, &mut place, |h| source.stop(h, why))?;
        self.walk.pay(place.at, owed);
        self.walk.g.push(place.at, Op::Return(v), Rep::None);
        self.walk.ends.insert((why, owed), b);
        Ok(b)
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

    /// Has what is not made be of another kind, with these fields. False when it is made, or had to be now as one of them has it somewhere.
    pub fn change(&mut self, v: V, kind: Kind<S>, fields: Vec<V>) -> Result<bool, String> {
        if self.known.object(v).is_none() {
            return Ok(false);
        }
        if fields.iter().any(|&f| self.known.holds(f, v)) {
            self.real(v)?;
            return Ok(false);
        }
        self.known.objects.iter_mut().filter(|o| o.id == v).for_each(|o| (o.kind, o.fields) = (kind.clone(), fields.clone()));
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
        self.place(Write { address, offset, value, done: false });
    }

    /// The place has this value in memory. Only of [distinct](Source::DISTINCT) places.
    pub fn seen(&mut self, address: V, offset: i32, value: V) {
        assert!(S::DISTINCT, "a store to another address may be to the same place");
        self.place(Write { address, offset, value, done: true });
    }

    fn place(&mut self, write: Write) {
        let writes = &mut self.known.writes;
        match writes.iter_mut().find(|w| w.place() == write.place()) {
            Some(w) if S::DISTINCT => *w = write,
            _ => {
                // Two addresses may be the same place: the last store is the last
                writes.retain(|w| w.place() != write.place());
                writes.push(write);
            }
        }
    }

    /// The places whose value is known: address and offset.
    pub fn places(&self) -> impl Iterator<Item = (V, i32)> {
        self.known.writes.iter().map(Write::place)
    }

    /// Does the store that was put off for this place, if one was.
    pub fn store_now(&mut self, address: V, offset: i32) -> Result<(), String> {
        match self.known.writes.iter().position(|w| w.place() == (address, offset)) {
            Some(i) => self.store_nth(i),
            None => Ok(()),
        }
    }

    fn store_nth(&mut self, i: usize) -> Result<(), String> {
        let w = self.known.writes[i];
        if w.done {
            return Ok(());
        }
        let value = self.real(w.value)?;
        let source = self.source;
        source.write(self, w.address, w.offset, value)?;
        self.known.writes[i].done = true;
        Ok(())
    }

    /// Something happened after which nobody knows what is in places, but for those `keep` says yes to and those whose store is put off.
    pub fn forget_places(&mut self, mut keep: impl FnMut(V, i32) -> bool) {
        self.known.writes.retain(|w| !w.done || keep(w.address, w.offset));
    }

    /// What the place has, when it is known. Stores after it, at other values that may be the same address, may have changed it: `None` then as well.
    pub fn pending(&self, address: V, offset: i32) -> Option<V> {
        let after = if S::DISTINCT { 0 } else { self.known.writes.len().saturating_sub(1) };
        self.known.writes[after..].iter().find(|w| w.place() == (address, offset)).map(|w| w.value)
    }

    /// Does the stores that were put off.
    pub fn flush(&mut self) -> Result<(), String> {
        for i in 0..self.known.writes.len() {
            self.store_nth(i)?;
        }
        if !S::DISTINCT {
            self.known.writes.clear();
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
    /// Entering it or a function it calls, and every jump to the same or an earlier instruction, takes a toll from the budget and polls, with the frames of
    /// where it goes. An interpreter that does the same can stand in at any time.
    pub fn build<S: Source<Language = L>>(s: &S, start: u32) -> Result<Self, String> {
        Self::build_from(s, &[start])
    }

    /// The graph of `s` that is entered at any of these instructions: at the first that [`is_entered`](Source::is_entered), or else the last.
    pub fn build_from<S: Source<Language = L>>(s: &S, starts: &[u32]) -> Result<Self, String> {
        let mut found = Found::default();
        for round in 0..Self::ROUNDS {
            let mut walk = Walk { g: Self::default(), found, again: false, careful: round >= Self::CAREFUL, inlined: 0, ends: BTreeMap::new(), first: None };
            let act = Act::new(s, 0, starts, &walk.found.stops);
            let known = Known { registers: vec![None; s.registers()], ..Known::default() };
            walk.run(s, act, starts, Place { at: Self::ENTRY, known, owed: 0 }, |here| s.enter(here))?;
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
    /// Builds a function that is entered at `place`, where `enter` gives its registers values; the ways it returns by.
    fn run<S: Source<Language = L>>(
        &mut self,
        s: &S,
        mut act: Act<S>,
        starts: &[u32],
        mut place: Place<S>,
        enter: impl Fn(&mut Here<'_, S>) -> Result<(), String>,
    ) -> Result<Vec<(Place<S>, V)>, String> {
        let (&last, others) = starts.split_last().ok_or("a function that is entered nowhere")?;
        for &start in others {
            let c = self.here(s, &act, start, &mut place, |h| s.is_entered(h))?;
            let (yes, no) = (self.g.add_block(), self.g.add_block());
            self.g.push(place.at, Op::Branch(c, yes, no), Rep::None);
            self.start(s, &mut act, start, false, Place { at: yes, known: place.known.clone(), owed: place.owed }, &enter)?;
            place.at = no;
        }
        let only = others.is_empty() && act.level == 0;
        self.start(s, &mut act, last, only, place, &enter)?;
        let heads = act.loops();
        let order = core::mem::take(&mut act.order);
        for stage in 0..op::index(act.stages.len()) {
            let first = act.stages[stage as usize].first;
            for &b in &order {
                let Some(edges) = act.edges.remove(&(stage, b)) else { continue };
                let place = self.enter(s, &mut act, (stage, b), edges, heads.contains(&b) && first != Some(b))?;
                self.block(s, &mut act, (stage, b), place)?;
            }
        }
        // A block came to be reached after its place in the order: some way that was to lead there first does not
        self.again |= !act.edges.is_empty();
        Ok(act.returns)
    }

    /// `only`: nothing is entered anywhere else.
    fn start<S: Source<Language = L>>(&mut self, s: &S, act: &mut Act<S>, at: u32, only: bool, mut place: Place<S>, enter: impl Fn(&mut Here<'_, S>) -> Result<(), String>) -> Result<(), String> {
        self.here(s, act, at, &mut place, enter)?;
        act.settle(at, &mut place.known);
        self.take_toll(s, act, at, &mut place)?;
        if only {
            let state = self.state(act, at, &place.known, place.owed);
            let block = self.g.add_block();
            self.g.push(place.at, Op::Jump(block), Rep::None);
            self.first = Some((core::mem::replace(&mut place.at, block), state));
        }
        act.edges.entry((0, at)).or_default().push(place);
        Ok(())
    }

    /// Has `f` push instructions at `place`, between two of the bytecode.
    fn here<S: Source<Language = L>, T>(&mut self, s: &S, act: &Act<S>, pc: u32, place: &mut Place<S>, f: impl FnOnce(&mut Here<'_, S>) -> T) -> T {
        self.within(s, act, pc, place, (0, 0), f)
    }

    /// The same as the instruction at `pc`, of this price; the other is that of the rest of its block.
    fn within<S: Source<Language = L>, T>(&mut self, s: &S, act: &Act<S>, pc: u32, place: &mut Place<S>, (price, rest): (u32, u32), f: impl FnOnce(&mut Here<'_, S>) -> T) -> T {
        let mut here = Here { source: s, walk: self, act, known: core::mem::take(&mut place.known), at: place.at, pc, made: Vec::new(), owed: place.owed, price, rest };
        let x = f(&mut here);
        (place.at, place.known) = (here.at, here.known);
        x
    }

    #[expect(clippy::redundant_closure_for_method_calls, reason = "the method is of one lifetime only")]
    fn flush<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, pc: u32, place: &mut Place<S>) -> Result<(), String> {
        self.here(s, act, pc, place, |h| h.flush())
    }

    fn state<S: Source<Language = L>>(&mut self, act: &Act<S>, pc: u32, known: &Known<S>, owed: u32) -> Fs {
        let state = act.state(pc, known, |r| act.live[pc as usize].has(r));
        self.g.add_state(FrameState { owed, ..state })
    }

    /// Whether there is a type for both. One address can seem to be of two records where not both ways can be gone.
    fn fit<S: Source<Language = L>>(&self, s: &S, a: V, b: V) -> bool {
        s.join(self.g.inst(a).rep, self.g.inst(b).rep).is_some()
    }

    fn pay(&mut self, at: B, owed: u32) {
        if owed > 0 {
            self.g.push(at, Op::Charge(owed), Rep::None);
        }
    }

    /// Charges what `place` owes, but for `keep`.
    fn settle<S: Source<Language = L>>(&mut self, place: &mut Place<S>, keep: u32) {
        self.pay(place.at, place.owed - keep);
        place.owed = keep;
    }

    fn take_toll<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, to: u32, place: &mut Place<S>) -> Result<(), String> {
        let owed = core::mem::take(&mut place.owed) + s.toll();
        let (at, before) = (place.at, self.g.block_mut(place.at).insts.len());
        self.here(s, act, to, place, |h| s.poll(h))?;
        let insts = &self.g.block_mut(at).insts;
        if place.at == at && insts.len() == before {
            // Nobody asks here
            place.owed = owed;
        } else if owed > 0 {
            self.pay(at, owed);
            self.g.block_mut(at).insts[before..].rotate_right(1);
        }
        Ok(())
    }

    /// The instructions of the block that starts at `b`.
    fn block<S: Source<Language = L>>(&mut self, s: &S, act: &mut Act<S>, (stage, b): At, mut place: Place<S>) -> Result<(), String> {
        let mut pc = b;
        let goes_on = |act: &Act<S>, pc: u32| {
            let step = &act.steps[pc as usize];
            step.next && step.targets.is_empty() && !act.rank.contains_key(&(pc + 1))
        };
        let mut end = b;
        while goes_on(act, end) {
            end += 1;
        }
        let mut rest: u32 = (b..=end).map(|pc| s.price(pc)).sum();
        loop {
            if self.found.stops.contains(&(act.id, pc)) {
                // The order of the blocks is of code that ends here, so it does, whatever is known of its values in this round
                let fs = self.state(act, pc, &place.known, place.owed);
                self.g.push(place.at, Op::Deopt(fs), Rep::None);
                return Ok(());
            }
            let price = s.price(pc);
            let flow = self.within(s, act, pc, &mut place, (price, rest), |h| s.translate(h))?;
            place.owed += price;
            rest = rest.saturating_sub(price);
            match flow {
                Flow::Next => {}
                Flow::Inline { callee, args, ret } => {
                    let Some(on) = self.inline(s, act, pc, place, &callee, &args, ret)? else {
                        self.stop(act, pc);
                        return Ok(());
                    };
                    place = on;
                }
                Flow::Jump(t) => return self.go(s, act, (stage, pc), t, place),
                Flow::Branch(_, x, y) if x == y => return self.go(s, act, (stage, pc), x, place),
                Flow::Branch(c, x, y) => {
                    let (yes, no) = (self.g.add_block(), self.g.add_block());
                    self.g.push(place.at, Op::Branch(c, yes, no), Rep::None);
                    self.go(s, act, (stage, pc), x, Place { at: yes, known: place.known.clone(), owed: place.owed })?;
                    return self.go(s, act, (stage, pc), y, Place { at: no, ..place });
                }
                Flow::Switch(x, runs) => {
                    let mut leaves: BTreeMap<u32, B> = BTreeMap::new();
                    for &(_, t) in &runs {
                        leaves.entry(t).or_insert_with(|| self.g.add_block());
                    }
                    self.search(place.at, x, &runs, &leaves)?;
                    for (t, at) in leaves {
                        self.go(s, act, (stage, pc), t, Place { at, known: place.known.clone(), owed: place.owed })?;
                    }
                    return Ok(());
                }
                Flow::Return(v) => {
                    if act.caller.is_some() {
                        act.returns.push((place, v));
                    } else {
                        let v = self.here(s, act, pc, &mut place, |h| h.flush().and_then(|()| h.real(v)))?;
                        self.settle(&mut place, 0);
                        self.g.push(place.at, Op::Return(v), Rep::None);
                    }
                    return Ok(());
                }
                Flow::End => {
                    self.stop(act, pc);
                    return Ok(());
                }
            }
            if act.rank.contains_key(&(pc + 1)) {
                return self.go(s, act, (stage, pc), pc + 1, place);
            }
            pc += 1;
            act.settle(pc, &mut place.known);
        }
    }

    /// Goes from `at` to the leaf of the run that `x` is in, which it finds by halves.
    fn search(&mut self, at: B, x: V, runs: &[(u32, u32)], leaves: &BTreeMap<u32, B>) -> Result<(), String> {
        let (low, high) = runs.split_at(runs.len() / 2);
        let Some(&(from, to)) = high.first() else { return Err("a switch without a run".into()) };
        if low.is_empty() {
            self.g.push(at, Op::Jump(leaves[&to]), Rep::None);
            return Ok(());
        }
        let k = self.g.push(at, Op::Bits(from.into()), Rep::I32);
        let below = self.g.push(at, Op::Compare(Compare::LtU, x, k), Rep::Bool);
        let (yes, no) = (self.g.add_block(), self.g.add_block());
        self.g.push(at, Op::Branch(below, yes, no), Rep::None);
        self.search(yes, x, low, leaves)?;
        self.search(no, x, high, leaves)
    }

    fn stop<S: Source<Language = L>>(&mut self, act: &Act<S>, pc: u32) {
        let step = &act.steps[pc as usize];
        if step.next || !step.targets.is_empty() {
            self.found.stops.insert((act.id, pc));
        }
    }

    /// Goes into the function `callee`, which the instruction at `pc` calls; where that goes on, unless it never does.
    #[expect(clippy::too_many_arguments, reason = "the parts of a call")]
    fn inline<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, pc: u32, mut place: Place<S>, callee: &S, args: &[V], ret: usize) -> Result<Option<Place<S>>, String> {
        let known = &mut place.known;
        let after = &act.live[pc as usize + 1];
        // The register of the result has the old value where something thrown is caught
        act.retain(known, |r| r != ret && after.has(r) || act.caught(pc, r));
        let next = op::index(self.found.calls.len() + 1);
        let id = *self.found.calls.entry((act.id, pc)).or_insert(next);
        self.inlined += callee.instructions();
        let base = known.registers.len();
        let caller = Caller { func: act.func.clone(), pc: pc + 1, ret: act.ret, registers: act.base..base, next: act.caller.clone() };
        let inner = Act { level: act.level + 1, ret: Some(op::index(ret)), caller: Some(Rc::new(caller)), base, ..Act::new(callee, id, &[0], &self.found.stops) };
        known.registers.resize(base + callee.registers(), None);
        let returns = self.run(callee, inner, &[0], place, |here| callee.enter_inlined(here, args))?;
        let back = |(mut way, v): (Place<S>, V)| {
            way.known.registers.truncate(base);
            way.known.registers[act.base + ret] = Some(v);
            act.settle(pc + 1, &mut way.known);
            way
        };
        let ways: Vec<_> = returns.into_iter().map(back).collect();
        if ways.is_empty() { Ok(None) } else { self.meet(s, act, pc + 1, ways, &[]).map(Some) }
    }

    /// Goes from `way`, after the instruction at `pc`, to the one at `to`.
    fn go<S: Source<Language = L>>(&mut self, s: &S, act: &mut Act<S>, (stage, pc): At, to: u32, mut way: Place<S>) -> Result<(), String> {
        act.settle(to, &mut way.known);
        if to <= pc {
            self.take_toll(s, act, to, &mut way)?;
        }
        let at = act.target(stage, to);
        let Some(head) = act.heads.get(&at) else {
            act.edges.entry(at).or_default().push(way);
            return Ok(());
        };
        // Back to a loop's head
        self.settle(&mut way, 0);
        if S::DISTINCT && !self.bring(s, act, at, head, &mut way)? {
            self.again = true;
            return Ok(());
        }
        let Some(objects) = self.carry(s, act, to, head, &mut way)? else {
            self.found.real.insert((act.id, at));
            // The spots after the registers are others now
            self.found.wider.retain(|k, _| k.2 < Spot::REST);
            self.again = true;
            return Ok(());
        };
        let known = &way.known;
        for (number, fact) in &head.facts {
            let there = fact.map(&|v| head.back(v, |spot| known.at(Self::carried(&objects, spot))));
            if !there.is_some_and(|f| known.facts.contains(&f)) {
                self.found.wrong.insert((act.id, at, *number));
                self.again = true;
            }
        }
        let mut inputs = Vec::with_capacity(head.phis.len());
        for (i, &(spot, phi)) in head.phis.iter().enumerate() {
            let v = way.known.at(Self::carried(&objects, spot)).ok_or_else(|| format!("value {i} is missing on the way to {to}"))?;
            let (want, have) = (self.g.inst(phi).rep, self.g.inst(v).rep);
            let joined = s.join(want, have).ok_or_else(|| format!("value {i} is {want:?} and {have:?} at {to}"))?;
            if joined == want {
                inputs.push(self.convert(s, act, to, &mut way, v, want)?);
            } else {
                self.found.wider.insert((act.id, at, spot.number(i)), joined);
                self.again = true;
                inputs.push(v);
            }
        }
        for (&(_, phi), v) in head.phis.iter().zip(inputs) {
            self.g.phi_mut(phi).expect("a phi").push(v);
        }
        self.g.push(way.at, Op::Jump(head.block), Rep::None);
        Ok(())
    }

    /// Has `place` know of these places alone, in this order; of others that are put off it does the stores. False when it does not know one of them.
    fn line_up<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, to: u32, place: &mut Place<S>, places: &[(V, i32)]) -> Result<bool, String> {
        let mut lined = Vec::with_capacity(places.len());
        for p in places {
            let Some(i) = place.known.writes.iter().position(|w| w.place() == *p) else { return Ok(false) };
            lined.push(place.known.writes.remove(i));
        }
        let n = lined.len();
        lined.append(&mut place.known.writes);
        place.known.writes = lined;
        self.here(s, act, to, place, |h| (n..h.known.writes.len()).try_for_each(|i| h.store_nth(i)))?;
        place.known.writes.truncate(n);
        Ok(true)
    }

    /// Has a way back to a head know the same places as that. False when it can't, or the head has to be entered with others.
    fn bring<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, at: At, head: &Head<S>, way: &mut Place<S>) -> Result<bool, String> {
        let own = |spot| if matches!(spot, Spot::Register(_)) { way.known.at(spot) } else { None };
        let places: Vec<(V, i32)> = head.known.writes.iter().map(|w| (head.back(w.address, own), w.offset)).collect();
        if !self.line_up(s, act, at.1, way, &places)? {
            self.found.lost.insert((act.id, at));
            return Ok(false);
        }
        let more = (0..).zip(head.known.writes.iter().zip(&way.known.writes)).filter(|(_, (h, w))| h.done && !w.done).map(|(i, _)| (act.id, at, i));
        let before = self.found.stored.len();
        self.found.stored.extend(more);
        Ok(self.found.stored.len() == before)
    }

    /// The spot on the way back that is `spot` at the head, where `objects` are the objects of both.
    fn carried(objects: &[(V, V)], spot: Spot) -> Spot {
        match spot {
            Spot::Field(id, i) => Spot::Field(objects.iter().find(|x| x.0 == id).map_or(id, |x| x.1), i),
            spot => spot,
        }
    }

    /// Which object that is not made on the way back is which at the head, when each round has the same there; what else goes into a phi is made.
    fn carry<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, to: u32, head: &Head<S>, way: &mut Place<S>) -> Result<Option<Vec<(V, V)>>, String> {
        if !S::DISTINCT && head.known.writes.is_empty() {
            self.flush(s, act, to, way)?;
        }
        if !S::DISTINCT && !head.known.same_writes(&way.known, |a, b| self.fit(s, a, b)) {
            return Ok(None);
        }
        let mut pairs: Vec<(V, V)> = Vec::new();
        // An object's fields come to be looked at once it has a partner
        let mut work = head.known.spots();
        work.retain(|x| !matches!(x, Spot::Field(..)));
        while let Some(spot) = work.pop() {
            let Some(h) = head.known.at(spot).and_then(|h| head.known.object(h)) else { continue };
            let Some(b) = way.known.at(Self::carried(&pairs, spot)).and_then(|b| way.known.object(b)) else { return Ok(None) };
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
            if let Some(v) = way.known.at(Self::carried(&pairs, spot)) {
                self.here(s, act, to, way, |h| h.real(v))?;
            }
            // It was also, or was in, something that had to be made
            if pairs.iter().any(|x| way.known.object(x.1).is_none()) {
                return Ok(None);
            }
        }
        Ok(Some(pairs))
    }

    /// `v` as `rep`, on `way` to the instruction `to`.
    fn convert<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, to: u32, way: &mut Place<S>, v: V, rep: Rep) -> Result<V, String> {
        if self.g.inst(v).rep == rep {
            return Ok(v);
        }
        self.here(s, act, to, way, |h| s.convert(h, v, rep))
    }

    /// The block of the graph the code at `to` starts in, and what is known there.
    fn enter<S: Source<Language = L>>(&mut self, s: &S, act: &mut Act<S>, at: At, mut edges: Vec<Place<S>>, head: bool) -> Result<Place<S>, String> {
        let to = at.1;
        if head && (self.careful || self.found.lost.contains(&(act.id, at))) {
            for e in &mut edges {
                self.flush(s, act, to, e)?;
                e.known.writes.clear();
            }
        }
        if head && (self.careful || self.found.real.contains(&(act.id, at))) {
            for e in &mut edges {
                self.here(s, act, to, e, |h| {
                    h.flush()?;
                    while let Some(id) = h.known.objects.first().map(|o| o.id) {
                        h.real(id)?;
                    }
                    Ok::<_, String>(())
                })?;
            }
        }
        let wider: Vec<(usize, Rep)> = self.found.wider.range((act.id, at, 0)..=(act.id, at, usize::MAX)).map(|(k, rep)| (k.2, *rep)).collect();
        let met = self.meet(s, act, to, edges, &wider)?;
        if !head {
            return Ok(met);
        }
        let mut met = met;
        self.settle(&mut met, 0);
        let Place { at: before, mut known, .. } = met;
        for (_, w) in (0..).zip(&mut known.writes).filter(|(i, _)| self.found.stored.contains(&(act.id, at, *i))) {
            w.done = false;
        }
        let state = self.state(act, to, &known, 0);
        let block = self.g.add_block();
        self.g.push(before, Op::Jump(block), Rep::None);
        let mut phis = Vec::new();
        let mut into: Vec<(V, V)> = Vec::new();
        for spot in known.spots() {
            if let Some(v) = known.at(spot).filter(|&v| known.object(v).is_none()) {
                let phi = self.g.push_phi(block, vec![v], self.g.inst(v).rep);
                known.put(spot, phi);
                phis.push((spot, phi));
                into.push((v, phi));
            }
        }
        let there = |v: V| into.iter().find(|x| x.0 == v).map_or(v, |x| x.1);
        if S::DISTINCT {
            known.writes.iter_mut().for_each(|w| w.address = there(w.address));
        }
        let mut facts = Vec::new();
        if !self.careful {
            for (i, fact) in known.facts.iter().enumerate() {
                let Some(new) = fact.map(&there) else { continue };
                let changed = new != *fact;
                facts.extend((!fact.lasts()).then(|| (2 * i, fact.clone())));
                facts.extend(changed.then_some((2 * i + 1, new)));
            }
            facts.retain(|(i, _)| !self.found.wrong.contains(&(act.id, at, *i)));
        }
        known.facts.retain(Fact::lasts);
        known.facts.extend(facts.iter().map(|x| x.1.clone()));
        self.g.add_loop(Loop { header: block, preheader: before, state });
        act.heads.insert(at, Head { block, known: known.clone(), phis, facts });
        Ok(Place { at: block, known, owed: 0 })
    }

    /// One block where these ways meet; each has a value for every register that is read there. One of `wider` is of the type there at least.
    fn meet<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, to: u32, mut edges: Vec<Place<S>>, wider: &[(usize, Rep)]) -> Result<Place<S>, String> {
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
                    inputs.push(self.convert(s, act, to, e, v, rep)?);
                }
                phis.push((spot, rep, inputs));
            }
        }
        if let [_] = edges[..] {
            let Place { at, owed, .. } = edges.remove(0);
            for (spot, _, inputs) in phis {
                known.put(spot, inputs[0]);
            }
            // Where only one way leads, no new block is needed
            return Ok(Place { at, known, owed });
        }
        let owed = edges.iter().map(|e| e.owed).min().unwrap_or(0);
        for e in &mut edges {
            self.settle(e, owed);
        }
        let block = self.g.add_block();
        for e in &edges {
            self.g.push(e.at, Op::Jump(block), Rep::None);
        }
        for (spot, rep, inputs) in phis {
            let phi = self.g.push_phi(block, inputs, rep);
            known.put(spot, phi);
        }
        Ok(Place { at: block, known, owed })
    }

    /// Has the ways that meet agree on what is not made and what is put off: every spot has the same object on all of them, or a real value.
    fn unite<S: Source<Language = L>>(&mut self, s: &S, act: &Act<S>, to: u32, edges: &mut [Place<S>]) -> Result<(), String> {
        if S::DISTINCT {
            let everywhere = |w: &&Write| edges.iter().all(|e| e.known.writes.iter().any(|x| x.place() == w.place()));
            let places: Vec<(V, i32)> = edges[0].known.writes.iter().filter(everywhere).map(Write::place).collect();
            for e in &mut *edges {
                self.line_up(s, act, to, e, &places)?;
            }
            for i in 0..places.len() {
                let done = edges.iter().all(|e| e.known.writes[i].done);
                for e in &mut *edges {
                    e.known.writes[i].done = done;
                }
            }
        } else if edges.iter().any(|e| !e.known.same_writes(&edges[0].known, |a, b| self.fit(s, a, b))) {
            for e in &mut *edges {
                self.flush(s, act, to, e)?;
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
            // One that has become something else on one of the ways
            let alike = |o: &Virtual<Kind<S>>| edges.iter().filter_map(|e| e.known.object(o.id)).all(|x| x.kind == o.kind && x.fields.len() == o.fields.len());
            if let Some(id) = edges[0].known.objects.iter().find(|o| !alike(o)).map(|o| o.id) {
                for e in &mut *edges {
                    self.here(s, act, to, e, |h| h.real(id))?;
                }
                continue;
            }
            for spot in edges[0].known.spots() {
                let vs: Vec<Option<V>> = edges.iter().map(|e| e.known.at(spot)).collect();
                // Of a field: the object is made on another way, so whoever has it differs, too
                if vs.iter().any(Option::is_none) || vs.iter().all(|v| *v == vs[0]) {
                    continue;
                }
                for (e, v) in edges.iter_mut().zip(vs) {
                    if let Some(v) = v.filter(|&v| e.known.object(v).is_some()) {
                        self.here(s, act, to, e, |h| h.real(v))?;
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
