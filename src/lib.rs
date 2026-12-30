//! A speculative JIT engine for managed languages.
//!
//! It knows values, memory, guards and the frames to go back to, and no language: what an object is, what a call does and how a frame of the interpreter
//! looks are the embedder's, who gives them as a [`Language`].
//!
//! The way of a function: the embedder builds a [`Graph`] from its bytecode, [`Graph::optimize`]s it, [`Graph::expand`]s its own nodes into those of the
//! engine, and has a [`Backend`] [`compile`](Backend::compile) it. An [`Arena`] holds the code while it runs.

#[cfg(target_arch = "aarch64")]
mod a64;
mod arena;
mod expand;
mod graph;
mod lower;
mod native;
mod op;
mod opt;
mod order;
mod unit;
mod verify;

pub use arena::Arena;
pub use expand::Cursor;
pub use graph::{Block, Frame, FrameState, Graph, Inst, Language, Loop, Object, Slot};
pub use lower::{Compiled, Context, Exit, Host};
pub use native::{Backend, Isa};
pub use op::{Access, B, Binary, Compare, Convert, Effect, Fs, Node, Op, Overflowing, Rep, Unary, V};
pub use verify::Invalid;
