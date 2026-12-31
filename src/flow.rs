//! What is known of bytecode before a graph is built of it: where blocks start, in which order they come, and which registers are read later.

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
    let successors = |mut pc: usize| {
        loop {
            let s = &steps[pc];
            if !s.targets.is_empty() || !s.next || starts[pc + 1] {
                let next = s.next.then(|| op::index(pc + 1));
                return s.targets.iter().copied().chain(next).collect::<Vec<_>>();
            }
            pc += 1;
        }
    };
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
