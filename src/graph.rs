//! A graph: blocks of instructions in SSA form, and the frames to go back to.

use core::fmt::{Debug, Write};
use std::collections::BTreeMap;

use crate::frame::Frame;
use crate::op::{self, B, Fs, Node, Op, Rep, V};

/// What the engine leaves to the language it compiles.
pub trait Language {
    /// Operations of its own.
    type Node: Node + Clone + Debug + Send + Sync;
    /// Names a function of the interpreter.
    type Func: Clone + Debug + PartialEq + Send + Sync;
    /// What an object is besides its fields.
    type Object: Clone + Debug + PartialEq + Send + Sync;
    /// Something machine code may take for granted as long as it holds ([`Graph::assume`]).
    type Assumption: Clone + Debug + Ord + Send + Sync;
}

#[derive(Clone, Debug)]
pub struct Inst<N> {
    pub op: Op<N>,
    pub rep: Rep,
    pub(crate) block: B,
}

#[derive(Clone, Debug, Default)]
pub struct Block {
    pub(crate) insts: Vec<V>,
    pub(crate) preds: Vec<B>,
    /// Seldom runs: its code goes out of the way.
    pub cold: bool,
}

impl Block {
    pub fn insts(&self) -> &[V] {
        &self.insts
    }

    /// Where it is come from, a block that branches here both ways twice.
    pub fn preds(&self) -> &[B] {
        &self.preds
    }
}

/// What a word of the interpreter is when it goes on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    Value(V),
    /// An object of the state that was never made, by its index.
    Object(u32),
    /// Nobody reads it.
    Dead,
}

/// An object compiled code did without, to be made when the interpreter goes on.
#[derive(Clone, Debug)]
pub struct Object<O> {
    pub kind: O,
    pub fields: Vec<Slot>,
}

/// What the interpreter goes on with.
#[derive(Debug)]
pub struct FrameState<L: Language> {
    /// Outermost first. One that has called the next goes on after that call.
    pub frames: Vec<Frame<L::Func, Vec<Slot>>>,
    /// Each after those in its fields.
    pub objects: Vec<Object<L::Object>>,
    /// Stores compiled code has put off, in their order: address, offset and value.
    pub writes: Vec<(V, i32, Slot)>,
    /// The register of the innermost frame that the result of the call it is after goes to: compiled code has it from nobody but the runtime.
    pub awaits: Option<u32>,
    /// The price of what ran and is not charged yet: who goes on from here takes it from the budget.
    pub owed: u32,
}

impl<L: Language> Default for FrameState<L> {
    fn default() -> Self {
        Self { frames: Vec::new(), objects: Vec::new(), writes: Vec::new(), awaits: None, owed: 0 }
    }
}

/// Every value `$state` reads, by reference as `$state` is.
macro_rules! values {
    ($state:ident, $iter:ident, $f:ident) => {{
        let slots = $state.frames.$iter().flat_map(|x| x.slots.$iter()).chain($state.objects.$iter().flat_map(|x| x.fields.$iter()));
        for s in slots {
            if let Slot::Value(v) = s {
                $f(v);
            }
        }
        for (address, _, s) in $state.writes.$iter() {
            $f(address);
            if let Slot::Value(v) = s {
                $f(v);
            }
        }
    }};
}

impl<L: Language> FrameState<L> {
    pub fn values(&self, mut f: impl FnMut(V)) {
        let mut each = |v: &V| f(*v);
        values!(self, iter, each);
    }

    pub fn values_mut(&mut self, mut f: impl FnMut(&mut V)) {
        values!(self, iter_mut, f);
    }
}

/// A loop code may be moved out of.
#[derive(Clone, Copy, Debug)]
pub struct Loop {
    pub header: B,
    /// The one block that enters it, which goes nowhere else.
    pub preheader: B,
    /// The frames at the loop's head before its first round.
    pub state: Fs,
}

#[derive(Debug)]
pub struct Graph<L: Language> {
    pub(crate) insts: Vec<Inst<L::Node>>,
    pub(crate) blocks: Vec<Block>,
    pub(crate) states: Vec<FrameState<L>>,
    pub(crate) loops: Vec<Loop>,
    pub(crate) hoisted: Vec<(V, Fs)>,
    pub(crate) notes: BTreeMap<V, u32>,
    assumed: Vec<L::Assumption>,
    /// The words the function has on the stack.
    pub(crate) reserved: u32,
}

impl<L: Language> Default for Graph<L> {
    /// Only the entry block, 0.
    fn default() -> Self {
        Self { insts: Vec::new(), blocks: vec![Block::default()], states: Vec::new(), loops: Vec::new(), hoisted: Vec::new(), notes: BTreeMap::new(), assumed: Vec::new(), reserved: 0 }
    }
}

impl<L: Language> Graph<L> {
    pub const ENTRY: B = 0;

    pub fn add_block(&mut self) -> B {
        self.blocks.push(Block::default());
        op::index(self.blocks.len() - 1)
    }

    pub fn add_state(&mut self, s: FrameState<L>) -> Fs {
        self.states.push(s);
        op::index(self.states.len() - 1)
    }

    pub fn add_loop(&mut self, l: Loop) {
        self.loops.push(l);
    }

    /// Adds an instruction at the end of `b`. A jump or a branch makes `b` a predecessor of where it goes.
    pub fn push(&mut self, b: B, op: Op<L::Node>, rep: Rep) -> V {
        let v = op::index(self.insts.len());
        for s in op.successors() {
            self.blocks[s as usize].preds.push(b);
        }
        self.insts.push(Inst { op, rep, block: b });
        self.blocks[b as usize].insts.push(v);
        v
    }

    /// A value that is in no block: it stands for something that is not there, and nothing of the graph may read it.
    pub(crate) fn stand_in(&mut self, rep: Rep) -> V {
        self.insts.push(Inst { op: Op::Bits(0), rep, block: Self::ENTRY });
        op::index(self.insts.len() - 1)
    }

    /// Adds a phi to `b`, before what is no phi. Its inputs may come later (`phi_mut`): those of a loop are not known at its head.
    pub fn push_phi(&mut self, b: B, inputs: Vec<V>, rep: Rep) -> V {
        let v = op::index(self.insts.len());
        self.insts.push(Inst { op: Op::Phi(inputs), rep, block: b });
        let insts = &mut self.blocks[b as usize].insts;
        let at = insts.iter().position(|&i| !matches!(self.insts[i as usize].op, Op::Phi(_))).unwrap_or(insts.len());
        insts.insert(at, v);
        v
    }

    /// The inputs of the phi `v`; `None` when it is something else.
    pub fn phi_mut(&mut self, v: V) -> Option<&mut Vec<V>> {
        match &mut self.insts[v as usize].op {
            Op::Phi(inputs) => Some(inputs),
            _ => None,
        }
    }

    pub fn inst(&self, v: V) -> &Inst<L::Node> {
        &self.insts[v as usize]
    }

    pub fn block(&self, b: B) -> &Block {
        &self.blocks[b as usize]
    }

    pub fn block_mut(&mut self, b: B) -> &mut Block {
        &mut self.blocks[b as usize]
    }

    pub fn state(&self, fs: Fs) -> &FrameState<L> {
        &self.states[fs as usize]
    }

    /// The states alone, for an embedder that needs nothing else of a graph it has compiled.
    pub fn into_states(self) -> Vec<FrameState<L>> {
        self.states
    }

    /// The node of the language that `v` is.
    pub fn node_mut(&mut self, v: V) -> Option<&mut L::Node> {
        match &mut self.insts[v as usize].op {
            Op::Language(n) => Some(n),
            _ => None,
        }
    }

    /// Notes why the guard `v` goes back, for whoever looks at its exit ([`Exit::why`](crate::Exit::why)). Guards with the same state and the same note
    /// share an exit.
    pub fn note(&mut self, v: V, why: u32) {
        self.notes.insert(v, why);
    }

    pub fn blocks(&self) -> impl Iterator<Item = (B, &Block)> {
        (0..).zip(&self.blocks)
    }

    /// The guards that were moved out of loops, with the state each had there: one that fails says something about that place.
    pub fn hoisted(&self) -> &[(V, Fs)] {
        &self.hoisted
    }

    /// Has the function have at least so many words on the stack, for `Op::Reserved`. Nobody clears them.
    pub fn reserve(&mut self, words: u32) {
        self.reserved = self.reserved.max(words);
    }

    /// The code is right only as long as this holds.
    pub fn assume(&mut self, a: L::Assumption) {
        if !self.assumed.contains(&a) {
            self.assumed.push(a);
        }
    }

    pub fn assumed(&self) -> &[L::Assumption] {
        &self.assumed
    }

    pub(crate) fn successors(&self, b: B) -> impl Iterator<Item = B> + use<L> {
        self.blocks[b as usize].insts.last().map(|&v| self.insts[v as usize].op.successors()).into_iter().flatten()
    }

    /// Has everything that reads a value read `f` of it.
    pub(crate) fn replace(&mut self, f: impl Fn(V) -> V) {
        for i in &mut self.insts {
            i.op.operands_mut(|v| *v = f(*v));
        }
        for s in &mut self.states {
            s.values_mut(|v| *v = f(*v));
        }
    }

    /// The graph as text, for people.
    pub fn dump(&self) -> String {
        let mut s = String::new();
        for (b, block) in self.blocks().filter(|(_, block)| !block.insts.is_empty()) {
            let _ = writeln!(s, "b{b} from {:?}{}", block.preds, if block.cold { " cold" } else { "" });
            for &v in &block.insts {
                let i = self.inst(v);
                let _ = writeln!(s, "  v{v}: {:?} = {:?}", i.rep, i.op);
            }
        }
        s
    }
}
