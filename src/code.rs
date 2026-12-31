//! Machine code that can run, and the way from its exits back to values. Memory, entries and the tables of exits are mliruno's.

use std::collections::BTreeMap;

use functable::SingleThreadExecutor;
use mliruno::target::{Arch, CodeCache, CodeId, CodeTier};

use crate::lower::{Context, Exit};
use crate::native::Compiled;
use crate::op::{Rep, V};

/// The code of one runtime. All of it goes with this, so nothing may run it, or keep an address of it, after that.
pub struct Code {
    cache: CodeCache,
    /// What was installed, by the number of its first exit.
    blocks: BTreeMap<u64, (CodeId, Vec<Exit>)>,
}

/// An exit machine code has left by.
#[derive(Clone, Copy, Debug)]
pub struct Left<'c> {
    pub exit: &'c Exit,
    machine: &'c mliruno::target::Exit,
}

impl Left<'_> {
    /// The value `v`, which the exit's state reads: its bits, the high ones 0, and type.
    pub fn word<T>(&self, cx: &Context<T>, v: V) -> Option<(u64, Rep)> {
        self.exit.word(self.machine, cx, v)
    }
}

impl Code {
    pub fn new() -> Result<Self, String> {
        #[cfg(target_arch = "aarch64")]
        let arch: Arch = mliruno::target::Aarch64::new().into();
        #[cfg(target_arch = "x86_64")]
        let arch: Arch = mliruno::target::X86_64.into();
        #[cfg(target_arch = "riscv64")]
        let arch: Arch = mliruno::target::Riscv::default().into();
        Ok(Self { cache: CodeCache::new(arch).map_err(|e| e.to_string())?, blocks: BTreeMap::new() })
    }

    /// Makes `c` what runs under its name; its entry. A caller of an earlier code of that name gets to this one by the same entry.
    pub fn install(&mut self, c: Compiled) -> Result<*const u8, String> {
        let end = c.first + c.exits.len() as u64;
        if self.blocks.range(..end.max(c.first + 1)).next_back().is_some_and(|(&first, (_, exits))| first >= c.first || first + exits.len() as u64 > c.first) {
            return Err(format!("the exits {}..{end} are another code's", c.first));
        }
        let id = self.cache.install(&SingleThreadExecutor, CodeTier::Optimized, &c.block(), &|_| None).map_err(|e| e.to_string())?;
        for (n, exit) in (0..).zip(&c.exits) {
            self.cache.add_exit(id, exit.machine(n, c.values)).map_err(|e| e.to_string())?;
        }
        if !c.exits.is_empty() {
            self.blocks.insert(c.first, (id, c.exits));
        }
        self.entry(&c.name).ok_or_else(|| format!("{} has no entry", c.name))
    }

    /// Takes away the code whose first exit has this number. Nothing runs it, and nothing enters it again.
    pub fn remove(&mut self, first: u64) {
        if let Some((id, _)) = self.blocks.remove(&first) {
            self.cache.retire(id);
            self.cache.collect();
        }
    }

    /// Where the code itself is whose first exit has this number, for who sees to it that nobody calls it any more when it is replaced: one jump less than by
    /// its entry. Code without exits has only that.
    pub fn start(&self, first: u64) -> Option<*const u8> {
        let (at, _) = self.cache.range(self.blocks.get(&first)?.0)?;
        Some(core::ptr::with_exposed_provenance(usize::try_from(at).expect("an address")))
    }

    /// Where to call what is installed as `name`.
    pub fn entry(&self, name: &str) -> Option<*const u8> {
        self.cache.function(name).map(|f| core::ptr::with_exposed_provenance(usize::try_from(f.addr()).expect("an address")))
    }

    /// The number after those of every exit there is: a [`Host::first`](crate::Host::first) for what is compiled next.
    pub fn next_exit(&self) -> u64 {
        self.blocks.last_key_value().map_or(0, |(first, (_, exits))| first + exits.len() as u64)
    }

    /// The exit the machine code that runs with `cx` has left by last.
    pub fn left<T>(&self, cx: &Context<T>) -> Option<Left<'_>> {
        let (first, (id, exits)) = self.blocks.range(..=cx.exit).next_back()?;
        let n = cx.exit - first;
        Some(Left { exit: exits.get(usize::try_from(n).ok()?)?, machine: self.cache.exit(*id, u32::try_from(n).ok()?)? })
    }
}
