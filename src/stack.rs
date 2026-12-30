//! The stack every function runs on, whatever language it is from.
//!
//! A frame is a window of words. A call's window can start among the caller's own registers, where the caller put the arguments, so nothing is copied to
//! call; the words two windows share belong to the callee until it returns. What a [`Frame`](crate::Frame) of a frame state describes is a frame here.

use crate::frame::Frame;

/// How the collector reads a word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A tagged value, which says itself whether it is a reference.
    Value,
    /// A reference, or null.
    Ref,
    /// A number, whatever it looks like: never read, never changed.
    Raw,
}

/// The code a frame runs, as far as the stack has to know it.
pub trait Layout {
    /// The words of a frame, its arguments among them.
    fn registers(&self) -> usize;

    /// What the registers that are no arguments hold when the frame is entered.
    fn blank(&self) -> u64;

    /// What `register` holds while the frame is at instruction `pc`, a safepoint. A register that is dead there is `Raw`.
    fn kind(&self, pc: u32, register: usize) -> Kind;
}

/// Where the registers of a frame are on its stack.
#[derive(Debug)]
pub struct Window {
    base: usize,
}

/// No room for another frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Full;

#[derive(Debug)]
pub struct Stack<C> {
    words: Vec<u64>,
    frames: Vec<Frame<C, Window>>,
    max_words: usize,
    max_frames: usize,
}

impl<C: Layout> Stack<C> {
    /// A stack that refuses a frame past `max_words` words or `max_frames` frames.
    pub fn new(max_words: usize, max_frames: usize) -> Self {
        Self { words: Vec::new(), frames: Vec::new(), max_words, max_frames }
    }

    pub fn depth(&self) -> usize {
        self.frames.len()
    }

    pub fn frame(&self) -> Option<&Frame<C, Window>> {
        self.frames.last()
    }

    /// Where the running frame goes on, or its call when another runs above it.
    pub fn set_pc(&mut self, pc: u32) {
        self.frames.last_mut().expect("a frame runs").pc = pc;
    }

    /// The registers of the running frame; empty without one.
    pub fn registers(&mut self) -> &mut [u64] {
        let base = self.frames.last().map_or(self.words.len(), |f| f.slots.base);
        &mut self.words[base..]
    }

    /// Enters `code` from outside, over whatever runs, with these arguments; so does an exit of machine code, whose frame has all its registers and goes on
    /// at its `pc`. What it returns is for [`take`](Self::take).
    pub fn enter(&mut self, code: C, args: &[u64]) -> Result<(), Full> {
        let base = self.words.len();
        self.check(base, &code)?;
        self.words.extend_from_slice(args);
        self.push(code, base, args.len(), None);
        Ok(())
    }

    /// Calls `code` from the running frame: its window starts at the caller's register `window`, where `args` arguments are, and its results go to the
    /// caller's registers from `ret` on. The caller has nothing live above the arguments.
    pub fn call(&mut self, code: C, window: usize, args: usize, ret: usize) -> Result<(), Full> {
        let base = self.caller(ret) + window;
        assert!(base + args <= self.words.len(), "a window outside the caller's registers");
        self.check(base, &code)?;
        self.push(code, base, args, Some(u32::try_from(ret).expect("a register")));
        Ok(())
    }

    /// As [`call`](Self::call), with arguments from anywhere: the window comes after the caller's registers, which all stay.
    pub fn call_with(&mut self, code: C, args: &[u64], ret: usize) -> Result<(), Full> {
        self.caller(ret);
        let base = self.words.len();
        self.check(base, &code)?;
        self.words.extend_from_slice(args);
        self.push(code, base, args.len(), Some(u32::try_from(ret).expect("a register")));
        Ok(())
    }

    /// The running frame calls `code` in its own place, with the `args` arguments from its register `from` on.
    pub fn tail_call(&mut self, code: C, from: usize, args: usize) -> Result<(), Full> {
        let (base, ret) = self.frames.last().map(|f| (f.slots.base, f.ret)).expect("a call is made by a frame");
        assert!(base + from + args <= self.words.len(), "arguments outside the caller's registers");
        if base + code.registers() > self.max_words {
            return Err(Full);
        }
        self.words.copy_within(base + from..base + from + args, base);
        self.frames.pop();
        self.push(code, base, args, ret);
        Ok(())
    }

    /// Returns from the running frame with its `count` registers from `from` on. The caller has them in its registers.
    pub fn leave(&mut self, from: usize, count: usize) -> C {
        let done = self.frames.pop().expect("a frame returns");
        let from = done.slots.base + from;
        let to = done.ret.map_or(done.slots.base, |r| self.frames.last().expect("the caller").slots.base + r as usize);
        self.words.copy_within(from..from + count, to);
        self.settle(to + count);
        done.func
    }

    /// Drops the running frame without results: something is thrown through it.
    pub fn unwind(&mut self) -> Option<C> {
        let done = self.frames.pop()?;
        self.settle(done.slots.base);
        Some(done.func)
    }

    /// Takes the `count` words a frame that was entered from outside returned.
    pub fn take(&mut self, count: usize) -> impl Iterator<Item = u64> + '_ {
        let at = self.words.len() - count;
        self.words.drain(at..)
    }

    /// Shows the collector every word that may be a reference, each once; it may write where the object went.
    pub fn roots(&mut self, mut visit: impl FnMut(Kind, &mut u64)) {
        let mut end = self.words.len();
        for f in self.frames.iter().rev() {
            for (r, word) in self.words[f.slots.base..end].iter_mut().enumerate().take(f.func.registers()) {
                match f.func.kind(f.pc, r) {
                    Kind::Raw => {}
                    kind => visit(kind, word),
                }
            }
            end = f.slots.base;
        }
    }

    /// Where the running frame's registers start, of which `ret` is one.
    fn caller(&self, ret: usize) -> usize {
        let base = self.frames.last().expect("a call is made by a frame").slots.base;
        assert!(base + ret <= self.words.len(), "a result outside the caller's registers");
        base
    }

    fn check(&self, base: usize, code: &C) -> Result<(), Full> {
        if self.frames.len() < self.max_frames && base + code.registers() <= self.max_words { Ok(()) } else { Err(Full) }
    }

    /// The words from `base` on become the window of `code`, of which `args` are set.
    fn push(&mut self, code: C, base: usize, args: usize, ret: Option<u32>) {
        assert!(args <= code.registers(), "more arguments than registers");
        self.words.truncate(base + args);
        self.words.resize(base + code.registers(), code.blank());
        self.frames.push(Frame { func: code, pc: 0, ret, slots: Window { base } });
    }

    /// The caller runs again, with its own registers. Without one, or when it did not make the call, `end` words stay.
    fn settle(&mut self, end: usize) {
        let (end, blank) = self.frames.last().map_or((end, 0), |f| ((f.slots.base + f.func.registers()).max(end), f.func.blank()));
        self.words.resize(end, blank);
    }
}
