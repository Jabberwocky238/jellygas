//! What is known of bytecode before a graph is built of it: where blocks start, in which order they come, and which registers are read later.

use std::collections::{BTreeMap, BTreeSet};

use crate::op;
use crate::source::Step;

/// A set of registers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Bits(Vec<u64>);

impl Bits {
    fn new(n: usize) -> Self {
        Self(vec![0; n.div_ceil(64)])
    }

    pub(crate) fn has(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 != 0
    }

    fn put(&mut self, i: usize, yes: bool) {
        self.0[i / 64] = self.0[i / 64] & !(1 << (i % 64)) | u64::from(yes) << (i % 64);
    }

    fn add(&mut self, other: &Self) {
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a |= b);
    }
}

/// Where the block goes that `pc` is in.
fn successors(steps: &[Step], starts: impl Fn(usize) -> bool, mut pc: usize) -> Vec<u32> {
    loop {
        let s = &steps[pc];
        if !s.targets.is_empty() || !s.next || starts(pc + 1) {
            let next = s.next.then(|| op::index(pc + 1));
            return s.targets.iter().copied().chain(next).collect();
        }
        pc += 1;
    }
}

/// The loops around the head of one, which is the first, from the inside out: their heads and their blocks.
pub(crate) fn around(steps: &[Step], head: u32) -> Vec<(u32, BTreeSet<u32>)> {
    let order = blocks(steps, &[0, head]);
    let rank: BTreeMap<u32, usize> = order.iter().copied().zip(0..).collect();
    let mut before: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for &b in &order {
        for t in successors(steps, |pc| rank.contains_key(&op::index(pc)), b as usize) {
            before.entry(t).or_default().push(b);
        }
    }
    let body = |h: u32| {
        let mut work: Vec<u32> = before.get(&h)?.iter().copied().filter(|b| rank[b] >= rank[&h]).collect();
        let mut body = BTreeSet::from([h]);
        while let Some(b) = work.pop() {
            if body.insert(b) {
                work.extend(before.get(&b).into_iter().flatten());
            }
        }
        (body.len() > 1 || before[&h].contains(&h)).then_some((h, body))
    };
    let mut loops: Vec<_> = order.iter().filter_map(|&h| body(h)).filter(|(_, body)| body.contains(&head)).collect();
    loops.sort_by_key(|(h, body)| (body.len(), *h != head));
    if loops.first().is_none_or(|l| l.0 != head) { Vec::new() } else { loops }
}

/// Where blocks start, each after those that lead to it except around a loop.
pub(crate) fn blocks(steps: &[Step], entered: &[u32]) -> Vec<u32> {
    let mut starts = vec![false; steps.len()];
    for &t in entered {
        starts[t as usize] = true;
    }
    for (pc, s) in steps.iter().enumerate() {
        s.targets.iter().for_each(|&t| starts[t as usize] = true);
        if !s.targets.is_empty() && s.next {
            starts[pc + 1] = true;
        }
    }
    let successors = |pc| successors(steps, |pc| starts[pc], pc);
    let mut seen = vec![false; steps.len()];
    let mut order = Vec::new();
    for &start in entered {
        if core::mem::replace(&mut seen[start as usize], true) {
            continue;
        }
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
    }
    order.reverse();
    order
}

/// By instruction, the registers read from there on.
pub(crate) fn live(steps: &[Step], registers: usize) -> Vec<Bits> {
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
