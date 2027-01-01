//! Whether a graph is one.

use crate::graph::{Graph, Language};
use crate::op::{Access, B, Memory, Op, V};
use crate::order::Order;

/// What is wrong with a graph, and at which instruction or block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Invalid {
    /// The block does not end with a jump, a branch, a return or a deopt.
    Open(B),
    /// The instruction comes after the end of its block.
    AfterEnd(V),
    /// The phi comes after something that is none, or has not one input for each predecessor.
    Phi(V),
    /// The instruction, or its frame state, reads a value that is not there yet on some way to it.
    Undefined(V, V),
    /// The store is to memory nothing writes to.
    Nowhere(V),
}

impl<L: Language> Graph<L> {
    pub fn verify(&self) -> Result<(), Invalid> {
        let order = Order::new(self);
        let mut done = vec![false; self.insts.len()];
        for &b in &order.blocks {
            let block = &self.blocks[b as usize];
            let Some((&last, before)) = block.insts.split_last() else { return Err(Invalid::Open(b)) };
            if !self.insts[last as usize].op.is_terminator() {
                return Err(Invalid::Open(b));
            }
            if before.iter().any(|&v| self.insts[v as usize].op.is_terminator()) {
                return Err(Invalid::AfterEnd(last));
            }
            let mut phis = true;
            for &v in &block.insts {
                let op = &self.insts[v as usize].op;
                if let Op::Phi(inputs) = op {
                    if !phis || inputs.len() != block.preds.len() {
                        return Err(Invalid::Phi(v));
                    }
                } else {
                    phis = false;
                    if matches!(op, Op::Store(Access { memory: Memory::NONE, .. }, ..)) {
                        return Err(Invalid::Nowhere(v));
                    }
                    // A block comes after what dominates it, so what is not done yet does not
                    let mut bad = None;
                    let mut read = |x: V| {
                        if !done[x as usize] || !order.dominates(self.insts[x as usize].block, b) {
                            bad = bad.or(Some(x));
                        }
                    };
                    op.operands(&mut read);
                    if let Some(fs) = op.frame_state() {
                        self.states[fs as usize].values(&mut read);
                    }
                    if let Some(x) = bad {
                        return Err(Invalid::Undefined(v, x));
                    }
                }
                done[v as usize] = true;
            }
        }
        // The inputs of a phi are read at the end of the block they come from, which may come later
        for &b in &order.blocks {
            let block = &self.blocks[b as usize];
            for &v in &block.insts {
                let Op::Phi(inputs) = &self.insts[v as usize].op else { break };
                for (&x, &p) in inputs.iter().zip(&block.preds) {
                    if order.reaches(p) && !(done[x as usize] && order.dominates(self.insts[x as usize].block, p)) {
                        return Err(Invalid::Undefined(v, x));
                    }
                }
            }
        }
        Ok(())
    }
}
