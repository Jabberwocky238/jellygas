//! The language's nodes to the engine's.

use std::collections::BTreeMap;

use crate::graph::{Graph, Language};
use crate::op::{self, B, Fs, Node, Op, Rep, V};

/// Where a node was: what is pushed takes its place.
pub struct Cursor<'g, L: Language> {
    g: &'g mut Graph<L>,
    at: B,
    /// The state the node had before it was moved out of its loop.
    was: Option<Fs>,
}

/// The other way of [`Cursor::attempt`].
#[derive(Clone, Copy, Debug)]
pub struct Miss(B);

impl<L: Language> Cursor<'_, L> {
    pub fn graph(&self) -> &Graph<L> {
        self.g
    }

    /// Adds an instruction of the engine; no jump, branch or return.
    pub fn push(&mut self, op: Op<L::Node>, rep: Rep) -> V {
        assert!(!op.is_terminator(), "a cursor's ways part in `either`");
        let guards = op.frame_state().is_some();
        let v = self.g.push(self.at, op, rep);
        if let Some(was) = self.was.filter(|_| guards) {
            self.g.hoisted.push((v, was));
        }
        v
    }

    /// Goes back to the interpreter with `state` unless `c` is `want`; `why` is for who looks at the exit ([`Graph::note`]).
    pub fn check(&mut self, c: V, want: bool, state: Fs, why: u32) {
        let v = self.push(Op::Check(c, want, state), Rep::None);
        self.note(v, why);
    }

    /// Notes why the guard `v`, also a call that may throw, goes back ([`Graph::note`]).
    pub fn note(&mut self, v: V, why: u32) {
        self.g.note(v, why);
    }

    fn block(&mut self, cold: bool) -> B {
        let b = self.g.add_block();
        self.g.block_mut(b).cold = cold;
        b
    }

    /// Does the first when `c` is set and else the second, which seldom happens. What they give, of type `rep`, is the value of the whole; `Rep::None` when
    /// they give nothing.
    pub fn either(&mut self, c: V, rep: Rep, often: impl FnOnce(&mut Self) -> Option<V>, seldom: impl FnOnce(&mut Self) -> Option<V>) -> Option<V> {
        self.part(c, rep, true, often, seldom)
    }

    /// The same where both happen.
    pub fn choose(&mut self, c: V, rep: Rep, yes: impl FnOnce(&mut Self) -> Option<V>, no: impl FnOnce(&mut Self) -> Option<V>) -> Option<V> {
        self.part(c, rep, false, yes, no)
    }

    fn part(&mut self, c: V, rep: Rep, seldom: bool, first: impl FnOnce(&mut Self) -> Option<V>, second: impl FnOnce(&mut Self) -> Option<V>) -> Option<V> {
        let cold = self.g.block(self.at).cold;
        let (yes, no) = (self.block(cold), self.block(cold || seldom));
        self.g.push(self.at, Op::Branch(c, yes, no), Rep::None);
        self.at = yes;
        let x = first(self);
        self.meet(rep, cold, x, no, second)
    }

    /// Does the first, which may go over to the second at any place ([`unless`](Self::unless)). Their values as in [`either`](Self::either).
    pub fn attempt(&mut self, rep: Rep, first: impl FnOnce(&mut Self, Miss) -> Option<V>, second: impl FnOnce(&mut Self) -> Option<V>) -> Option<V> {
        let cold = self.g.block(self.at).cold;
        let miss = self.block(true);
        let x = first(self, Miss(miss));
        assert!(!self.g.block(miss).preds.is_empty(), "an attempt that cannot miss");
        self.meet(rep, cold, x, miss, second)
    }

    /// Goes over to the other way unless `c` is `want`.
    pub fn unless(&mut self, c: V, want: bool, miss: Miss) {
        let on = self.block(self.g.block(self.at).cold);
        let (yes, no) = if want { (on, miss.0) } else { (miss.0, on) };
        self.g.push(self.at, Op::Branch(c, yes, no), Rep::None);
        self.at = on;
    }

    /// Where the way that ends here with `x` and the one that `other` does from block `from` meet.
    fn meet(&mut self, rep: Rep, cold: bool, x: Option<V>, from: B, other: impl FnOnce(&mut Self) -> Option<V>) -> Option<V> {
        let join = self.block(cold);
        self.g.push(self.at, Op::Jump(join), Rep::None);
        self.at = from;
        let y = other(self);
        self.g.push(self.at, Op::Jump(join), Rep::None);
        self.at = join;
        (rep != Rep::None).then(|| self.g.push_phi(join, vec![x.expect("a value"), y.expect("a value")], rep))
    }
}

impl<L: Language> Graph<L> {
    /// Has the frame states read what may stand for a value ([`Node::saved`]) that nothing else reads; those values are then read by nobody.
    fn save_originals(&mut self) -> Vec<bool> {
        let original = |g: &Self, v: V| if let Op::Language(n) = &g.inst(v).op { n.saved() } else { None };
        let mut read = vec![false; self.insts.len()];
        let live = || self.blocks.iter().flat_map(|b| &b.insts).copied();
        let mut work: Vec<V> = live().filter(|&v| original(self, v).is_none()).collect();
        while let Some(v) = work.pop() {
            self.inst(v).op.operands(|x| {
                if !core::mem::replace(&mut read[x as usize], true) && original(self, x).is_some() {
                    work.push(x);
                }
            });
        }
        let unread: Vec<bool> = (0..).zip(read).map(|(v, read)| !read && original(self, v).is_some()).collect();
        let mut states = core::mem::take(&mut self.states);
        for s in &mut states {
            s.values_mut(|v| {
                while unread[*v as usize] {
                    *v = original(self, *v).expect("what may stand for it");
                }
            });
        }
        self.states = states;
        unread
    }

    /// Replaces every node of the language by what `f` pushes for it; `f` gives what stands for the node's value, when it has one.
    pub fn expand(&mut self, mut f: impl FnMut(&L::Node, &mut Cursor<'_, L>) -> Option<V>) {
        let unread = self.save_originals();
        let hoisted: BTreeMap<V, Fs> = self.hoisted.iter().copied().collect();
        let mut is: Vec<Option<V>> = vec![None; self.insts.len()];
        for b in 0..op::index(self.blocks.len()) {
            if !self.blocks[b as usize].insts.iter().any(|&v| matches!(self.inst(v).op, Op::Language(_))) {
                continue;
            }
            let insts = core::mem::take(&mut self.blocks[b as usize].insts);
            let mut at = b;
            for v in insts {
                if unread.get(v as usize) == Some(&true) {
                    continue;
                }
                if let Op::Language(n) = &self.inst(v).op {
                    let n = n.clone();
                    let mut cursor = Cursor { g: self, at, was: hoisted.get(&v).copied() };
                    let value = f(&n, &mut cursor);
                    at = cursor.at;
                    assert!(value.is_some() || self.inst(v).rep == Rep::None, "v{v} has a value, and its expansion none");
                    is[v as usize] = value;
                } else {
                    self.insts[v as usize].block = at;
                    self.blocks[at as usize].insts.push(v);
                }
            }
            if at != b {
                // The end of the block is in another one now
                for s in self.successors(at).collect::<Vec<_>>() {
                    self.blocks[s as usize].preds.iter_mut().filter(|p| **p == b).for_each(|p| *p = at);
                }
                self.loops.iter_mut().filter(|l| l.preheader == b).for_each(|l| l.preheader = at);
            }
        }
        self.replace(|mut v| {
            // What stands for a node may be another node of the language, which something else stands for
            while let Some(to) = is.get(v as usize).copied().flatten() {
                v = to;
            }
            v
        });
    }
}
