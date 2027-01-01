//! A speculative JIT engine for managed languages.
//!
//! It knows values, memory, guards and the frames to go back to, and no language: what an object is, what a call does and how a frame of the interpreter
//! looks are the embedder's, who gives them as a [`Language`].
//!
//! The way of a function: the embedder builds a [`Graph`] from its bytecode, [`Graph::optimize`]s it, [`Graph::expand`]s its own nodes into those of the
//! engine, and has a [`Backend`] [`compile`](Backend::compile) it. [`Code`] holds what runs, and knows its exits.

#![feature(explicit_tail_calls)]
#![expect(incomplete_features, reason = "tail calls, which the interpreter goes from step to step by")]

/// A function machine code calls, or is, in the calling convention it is made for: an item, `native_fn! { fn f(x: u64) -> u64 { … } }`, or the type of a pointer,
/// `native_fn!(fn(u64) -> u64)`. That is C's, except on x86-64 Windows: machine code goes by the System V convention on every x86-64.
#[cfg(not(all(windows, target_arch = "x86_64")))]
#[macro_export]
macro_rules! native_fn {
    (fn $($rest:tt)*) => { extern "C" fn $($rest)* };
}
/// A function machine code calls, or is, in the calling convention it is made for: an item, `native_fn! { fn f(x: u64) -> u64 { … } }`, or the type of a pointer,
/// `native_fn!(fn(u64) -> u64)`. That is C's, except on x86-64 Windows: machine code goes by the System V convention on every x86-64.
#[cfg(all(windows, target_arch = "x86_64"))]
#[macro_export]
macro_rules! native_fn {
    (fn $($rest:tt)*) => { extern "sysv64" fn $($rest)* };
}

mod binary;
mod build;
mod bytecode;
mod check;
mod code;
mod engine;
mod eval;
mod expand;
mod flow;
mod frame;
mod graph;
mod heap;
mod inbox;
// The macro wants each argument on a line of its own
#[rustfmt::skip]
mod instructions;
mod isa;
mod lower;
mod native;
mod op;
mod opt;
mod order;
mod plain;
mod program;
mod source;
mod stack;
mod steps;
mod text;
mod unit;
mod verify;

pub use binary::BadFile;
pub use build::Here;
pub use bytecode::{Module, Trap};
pub use code::{Code, Left};
pub use engine::{After, Background, Caught, Engine, Event, Interpreter, Link, Never, Policy, Running};
pub use expand::{Cursor, Miss};
pub use frame::Frame;
pub use graph::{Block, FrameState, Graph, Inst, Language, Loop, Object, Slot};
pub use lower::{Context, Exit, Host};
pub use native::{Backend, Compiled, Isa};
pub use op::{Access, B, Binary, Compare, Convert, Effect, Fs, Memory, Node, Op, Overflowing, Rep, Unary, V};
pub use plain::{Belief, Is, Known, Plain, PlainFunction};
pub use program::{Numbers, Program, same};
pub use source::{Fact, Flow, Inlining, Source, Step};
pub use stack::{Full, Kind, Layout, Stack, Window};
pub use text::BadText;
pub use verify::Invalid;
