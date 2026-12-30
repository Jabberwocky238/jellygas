//! The blocks that are reached, in an order, and which dominate which.

use alloc::vec;
use alloc::vec::Vec;

use crate::{B, Graph, Language};

pub(crate) struct Order {
    /// The blocks that are reached, each before what it dominates.
    pub blocks: Vec<B>,
    /// The place of each block in `blocks`.
    rank: Vec<Option<usize>>,
    /// The immediate dominator of each block of `blocks`, by its place there.
    idom: Vec<usize>,
}

impl Order {
    pub fn new<L: Language>(g: &Graph<L>) -> Self {
        let mut seen = vec![false; g.blocks.len()];
        let mut blocks = Vec::new();
        let mut work = vec![(Graph::<L>::ENTRY, g.successors(Graph::<L>::ENTRY))];
        seen[0] = true;
        while let Some((b, next)) = work.last_mut() {
            match next.next() {
                Some(s) if !core::mem::replace(&mut seen[s as usize], true) => work.push((s, g.successors(s))),
                Some(_) => {}
                None => {
                    blocks.push(*b);
                    work.pop();
                }
            }
        }
        blocks.reverse();
        let mut rank = vec![None; g.blocks.len()];
        for (i, &b) in blocks.iter().enumerate() {
            rank[b as usize] = Some(i);
        }
        let idom = Self::dominators(g, &blocks, &rank);
        Self { blocks, rank, idom }
    }

    /// Cooper, Harvey, Kennedy: "A Simple, Fast Dominance Algorithm".
    fn dominators<L: Language>(g: &Graph<L>, blocks: &[B], rank: &[Option<usize>]) -> Vec<usize> {
        let mut idom: Vec<Option<usize>> = vec![None; blocks.len()];
        idom[0] = Some(0);
        let mut changed = true;
        while changed {
            changed = false;
            for (i, &b) in blocks.iter().enumerate().skip(1) {
                let known = g.blocks[b as usize].preds.iter().filter_map(|&p| rank[p as usize]).filter(|&p| idom[p].is_some());
                let new = known.reduce(|mut x, mut y| {
                    while x != y {
                        if x > y {
                            x = idom[x].unwrap_or(0);
                        } else {
                            y = idom[y].unwrap_or(0);
                        }
                    }
                    x
                });
                changed |= new != idom[i];
                idom[i] = new;
            }
        }
        idom.into_iter().map(|i| i.unwrap_or(0)).collect()
    }

    pub fn reaches(&self, b: B) -> bool {
        self.rank[b as usize].is_some()
    }

    /// Whether every way to `b` goes through `a`. Both are reached.
    pub fn dominates(&self, a: B, b: B) -> bool {
        let (Some(a), Some(mut b)) = (self.rank[a as usize], self.rank[b as usize]) else { return false };
        while b > a {
            b = self.idom[b];
        }
        a == b
    }
}
