//! What a language says of its bytecode to have graphs built from it.

use crate::build::Here;
use crate::graph::Language;
use crate::op::{Op, Rep, V};

type Object<S> = <<S as Source>::Language as Language>::Object;

/// What the walk has to know of an instruction.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Step {
    pub reads: Vec<usize>,
    /// Written on the way to the next instruction; to a target it may be.
    pub writes: Vec<usize>,
    /// Where else it goes.
    pub targets: Vec<u32>,
    /// Where it goes so seldom that compiled code goes back to the interpreter instead; also where what it throws is caught.
    pub seldom: Vec<u32>,
    /// Whether it goes to the next instruction.
    pub next: bool,
}

/// How an instruction ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Flow<S> {
    Next,
    Jump(u32),
    /// The first when the value is set, else the second.
    Branch(V, u32, u32),
    /// By the last of these runs, which begin with one from 0 and go up, that starts at or below the `i32` (unsigned).
    Switch(V, Vec<(u32, u32)>),
    Return(V),
    /// Goes on in this function, called with these arguments, and with the next instruction when it returns, its result in the register `ret`. Only after
    /// [`Here::may_inline`].
    Inline {
        callee: S,
        args: Vec<V>,
        ret: usize,
    },
    /// The instruction has pushed a deopt.
    End,
}

/// Something the language knows of values, or of memory, at a place in the code.
pub trait Fact: Clone + PartialEq {
    /// Whether it is of values alone, so that nothing that happens later can make it wrong. It holds in a loop entered with it; another is forgotten there.
    fn lasts(&self) -> bool;

    /// The same of `f(v)` instead of each value `v`. A loop is entered with a fact that has this, also with that of its phis, until a way back to its head
    /// turns out to have made it wrong.
    fn map(&self, _f: &dyn Fn(V) -> V) -> Option<Self> {
        None
    }
}

/// Of a language without facts.
impl Fact for core::convert::Infallible {
    fn lasts(&self) -> bool {
        match *self {}
    }
}

/// How far calls are gone into.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inlining {
    /// Calls in calls.
    pub depth: u32,
    /// The instructions of a function that is.
    pub size: usize,
    /// And of all of them in a graph.
    pub total: usize,
    /// How often a function may be on the way to its own call.
    pub same: u32,
}

impl Default for Inlining {
    fn default() -> Self {
        Self { depth: 4, size: 80, total: 500, same: 1 }
    }
}

/// A function of a language.
pub trait Source: Sized {
    type Language: Language;
    type Fact: Fact;

    /// Whether no two of the places [`Here`] is told of are one when their addresses are different values: the language has checked that. Then what a place
    /// has is known until [`Here::forget_places`], also after the store.
    const DISTINCT: bool = false;

    fn func(&self) -> <Self::Language as Language>::Func;

    /// The instructions there are.
    fn instructions(&self) -> usize;

    fn registers(&self) -> usize;

    fn step(&self, pc: u32) -> Step;

    /// Gives every register that is live where the code is entered its value.
    fn enter(&self, here: &mut Here<'_, Self>) -> Result<(), String>;

    /// Whether the code is entered at `here.pc()`, when there are several places ([`Graph::build_from`](crate::Graph::build_from)).
    fn is_entered(&self, here: &mut Here<'_, Self>) -> Result<V, String> {
        Err(format!("nothing tells whether {} is entered", here.pc()))
    }

    /// Whether a function that is entered at the head of a loop has the first round of it, and of each loop around it, apart: what that finds out, the types of
    /// values above all, is known in the others.
    fn peels(&self) -> bool {
        false
    }

    fn inlining(&self) -> Inlining {
        Inlining::default()
    }

    /// What the instruction takes from the budget.
    fn price(&self, _pc: u32) -> u32 {
        0
    }

    /// What entering the function, a call that is gone into, and a jump to the same or an earlier instruction take besides.
    fn toll(&self) -> u32 {
        1
    }

    /// Asks whether to go on, where the toll is taken and before the instruction at `here.pc()`. A register it sets is one that is live there.
    fn poll(&self, here: &mut Here<'_, Self>) -> Result<(), String> {
        let state = here.state();
        here.push(Op::Poll(state), Rep::None);
        Ok(())
    }

    /// What the function returns when it stops for `why` ([`Here::stop_if`]). One such end serves several places, so it can read no register.
    fn stop(&self, _: &mut Here<'_, Self>, why: u64) -> Result<V, String> {
        Err(format!("nothing stops for {why}"))
    }

    /// The same for a call in another function's graph.
    fn enter_inlined(&self, here: &mut Here<'_, Self>, args: &[V]) -> Result<(), String>;

    /// Makes nodes of the instruction at `here.pc()`. A state is of before it, so it is asked for before a register is set.
    fn translate(&self, here: &mut Here<'_, Self>) -> Result<Flow<Self>, String>;

    /// Makes an object that did without being made ([`Here::create`]) after all; its value. The fields are real.
    fn make(&self, _: &mut Here<'_, Self>, object: &Object<Self>, _fields: &[V]) -> Result<V, String> {
        Err(format!("{object:?} cannot be made"))
    }

    /// Does a store that was put off ([`Here::put_off`]).
    fn write(&self, _: &mut Here<'_, Self>, _address: V, offset: i32, _value: V) -> Result<(), String> {
        Err(format!("nothing is written at {offset}"))
    }

    /// The type of a register that has values of both types where two ways meet; `None` when there is none.
    fn join(&self, a: Rep, b: Rep) -> Option<Rep> {
        (a == b).then_some(a)
    }

    /// The value `v` as a type `join` gave.
    fn convert(&self, here: &mut Here<'_, Self>, v: V, to: Rep) -> Result<V, String> {
        Err(format!("v{v} of {:?} is no {to:?}", here.graph().inst(v).rep))
    }
}
