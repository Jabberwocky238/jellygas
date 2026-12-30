//! The language's nodes to the engine's.

use crate::graph::{Graph, Language};
use crate::op::{self, B, Op, Rep, V};

/// Where a node was: what is pushed takes its place.
pub struct Cursor<'g, L: Language> {
    g: &'g mut Graph<L>,
    at: B,
}

impl<L: Language> Cursor<'_, L> {
    pub fn graph(&self) -> &Graph<L> {
        self.g
    }

    /// Adds an instruction of the engine; no jump, branch or return.
    pub fn push(&mut self, op: Op<L::Node>, rep: Rep) -> V {
        assert!(!op.is_terminator(), "a cursor's ways part in `either`");
        self.g.push(self.at, op, rep)
    }

    /// Does the first when `c` is set and else the second, which seldom happens. What they give, of type `rep`, is the value of the whole; `Rep::None` when
    /// they give nothing.
    pub fn either(&mut self, c: V, rep: Rep, often: impl FnOnce(&mut Self) -> Option<V>, seldom: impl FnOnce(&mut Self) -> Option<V>) -> Option<V> {
        let (yes, no, join) = (self.g.add_block(), self.g.add_block(), self.g.add_block());
        let cold = self.g.block(self.at).cold;
        for b in [yes, join] {
            self.g.block_mut(b).cold = cold;
        }
        self.g.block_mut(no).cold = true;
        self.g.push(self.at, Op::Branch(c, yes, no), Rep::None);
        self.at = yes;
        let x = often(self);
        self.g.push(self.at, Op::Jump(join), Rep::None);
        self.at = no;
        let y = seldom(self);
        self.g.push(self.at, Op::Jump(join), Rep::None);
        self.at = join;
        (rep != Rep::None).then(|| self.g.push_phi(join, vec![x.expect("a value"), y.expect("a value")], rep))
    }
}

impl<L: Language> Graph<L> {
    /// Replaces every node of the language by what `f` pushes for it; `f` gives what stands for the node's value, when it has one.
    pub fn expand(&mut self, mut f: impl FnMut(&L::Node, &mut Cursor<'_, L>) -> Option<V>) {
        let mut is: Vec<Option<V>> = vec![None; self.insts.len()];
        for b in 0..op::index(self.blocks.len()) {
            if !self.blocks[b as usize].insts.iter().any(|&v| matches!(self.inst(v).op, Op::Language(_))) {
                continue;
            }
            let insts = core::mem::take(&mut self.blocks[b as usize].insts);
            let mut at = b;
            for v in insts {
                if let Op::Language(n) = &self.inst(v).op {
                    let n = n.clone();
                    let mut cursor = Cursor { g: self, at };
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
