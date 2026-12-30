//! The optimizer.

use alloc::vec;
use alloc::vec::Vec;

use crate::order::Order;
use crate::{B, Effect, Graph, Language, Loop, Op, V};

impl<L: Language> Graph<L> {
    /// Makes the graph smaller and its loops shorter. It does the same as before.
    pub fn optimize(&mut self) {
        self.drop_trivial_phis();
        self.hoist();
        // Last: a guard that was hoisted reads the state at the loop's head from then on
        self.drop_dead();
    }

    /// A phi of one value and itself is that value.
    fn drop_trivial_phis(&mut self) {
        let mut is: Vec<V> = (0..).take(self.insts.len()).collect();
        let find = |is: &[V], mut v: V| {
            while is[v as usize] != v {
                v = is[v as usize];
            }
            v
        };
        let mut changed = true;
        while changed {
            changed = false;
            for (me, inst) in (0..).zip(&self.insts) {
                let Op::Phi(inputs) = &inst.op else { continue };
                if is[me as usize] != me {
                    continue;
                }
                let mut others = inputs.iter().map(|&x| find(&is, x)).filter(|&x| x != me);
                if let Some(to) = others.next()
                    && others.all(|x| x == to)
                    && self.insts[to as usize].rep == inst.rep
                {
                    is[me as usize] = to;
                    changed = true;
                }
            }
        }
        for b in &mut self.blocks {
            b.insts.retain(|&v| is[v as usize] == v);
        }
        for i in &mut self.insts {
            i.op.operands_mut(|v| *v = find(&is, *v));
        }
        for s in &mut self.states {
            s.values_mut(|v| *v = find(&is, *v));
        }
    }

    /// Moves what every round of a loop works out anew, and gets the same, in front of the loop.
    fn hoist(&mut self) {
        let order = Order::new(self);
        // An inner loop's preheader is in the outer loop: inner loops first, and what leaves one can leave the next
        let mut loops: Vec<(Loop, Vec<bool>)> = self.loops.iter().filter_map(|l| Some((*l, self.body(&order, l)?))).collect();
        loops.sort_by_key(|(_, body)| body.iter().filter(|&&x| x).count());
        for (l, body) in loops {
            self.hoist_from(&order, l, &body);
        }
    }

    /// Which blocks are in the loop; `None` when it is none, or is entered some other way.
    fn body(&self, order: &Order, l: &Loop) -> Option<Vec<bool>> {
        if !order.reaches(l.header) || self.successors(l.preheader).ne([l.header]) {
            return None;
        }
        let mut body = vec![false; self.blocks.len()];
        body[l.header as usize] = true;
        let mut work: Vec<B> = self.latches(order, l).collect();
        if work.is_empty() || self.blocks[l.header as usize].preds.iter().any(|&p| order.reaches(p) && p != l.preheader && !order.dominates(l.header, p)) {
            return None;
        }
        while let Some(b) = work.pop() {
            if order.reaches(b) && !core::mem::replace(&mut body[b as usize], true) {
                work.extend(&self.blocks[b as usize].preds);
            }
        }
        Some(body)
    }

    /// The blocks that go back to the loop's head.
    fn latches<'a>(&'a self, order: &'a Order, l: &Loop) -> impl Iterator<Item = B> + 'a {
        let header = l.header;
        self.blocks[header as usize].preds.iter().copied().filter(move |&p| order.dominates(header, p))
    }

    fn hoist_from(&mut self, order: &Order, l: Loop, body: &[bool]) {
        let inside: Vec<B> = order.blocks.iter().copied().filter(|&b| body[b as usize]).collect();
        let writes = inside.iter().flat_map(|&b| &self.blocks[b as usize].insts).any(|&v| {
            let op = &self.insts[v as usize].op;
            op.effect() == Effect::Write && !op.is_terminator() && !matches!(op, Op::Charge(_) | Op::Poll(_))
        });
        // What is in only some rounds stays: a guard must not fail for a round that would not have come to it
        let always: Vec<B> = inside.into_iter().filter(|&b| self.latches(order, &l).all(|p| order.dominates(b, p))).collect();
        let mut moved = Vec::new();
        for b in always {
            for v in core::mem::take(&mut self.blocks[b as usize].insts) {
                let op = &self.insts[v as usize].op;
                let mut same = match op.effect() {
                    Effect::Pure | Effect::Guard => true,
                    Effect::Read => !writes,
                    Effect::Fixed | Effect::Write => false,
                };
                op.operands(|x| same &= !body[self.insts[x as usize].block as usize]);
                if !same {
                    self.blocks[b as usize].insts.push(v);
                    continue;
                }
                let inst = &mut self.insts[v as usize];
                inst.block = l.preheader;
                if let Some(was) = inst.op.frame_state() {
                    inst.op.set_frame_state(l.state);
                    self.hoisted.push((v, was));
                }
                moved.push(v);
            }
        }
        let insts = &mut self.blocks[l.preheader as usize].insts;
        let end = insts.len() - 1;
        insts.splice(end..end, moved);
    }

    /// Drops what gives a value nobody reads, and does nothing else, and the blocks nothing goes to.
    fn drop_dead(&mut self) {
        let order = Order::new(self);
        let mut live = vec![false; self.insts.len()];
        let mut work: Vec<V> = Vec::new();
        for (b, block) in (0..).zip(&mut self.blocks) {
            if order.reaches(b) {
                work.extend(block.insts.iter().filter(|&&v| matches!(self.insts[v as usize].op.effect(), Effect::Guard | Effect::Write)));
            } else {
                block.insts.clear();
            }
        }
        while let Some(v) = work.pop() {
            if core::mem::replace(&mut live[v as usize], true) {
                continue;
            }
            let op = &self.insts[v as usize].op;
            op.operands(|x| work.push(x));
            if let Some(fs) = op.frame_state() {
                self.states[fs as usize].values(|x| work.push(x));
            }
        }
        for b in 0..self.blocks.len() {
            let gone: Vec<bool> = self.blocks[b].preds.iter().map(|&p| !order.reaches(p)).collect();
            for &v in &self.blocks[b].insts {
                if let Op::Phi(inputs) = &mut self.insts[v as usize].op {
                    let mut gone = gone.iter();
                    inputs.retain(|_| !gone.next().copied().unwrap_or(false));
                }
            }
            let block = &mut self.blocks[b];
            block.preds.retain(|&p| order.reaches(p));
            block.insts.retain(|&v| live[v as usize]);
        }
    }
}
