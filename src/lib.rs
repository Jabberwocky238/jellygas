//! A speculative JIT engine for managed languages.
//!
//! It knows values, memory, guards and the frames to go back to, and no language: what an object is, what a call does and how a frame of the interpreter
//! looks are the embedder's, who gives them as a [`Language`].
//!
//! The way of a function: the embedder builds a [`Graph`] from its bytecode, [`Graph::optimize`]s it, [`Graph::expand`]s its own nodes into those of the
//! engine, and has a [`Backend`] [`compile`](Backend::compile) it. [`Code`] holds what runs, and knows its exits.

mod binary;
mod build;
mod bytecode;
mod check;
mod code;
mod eval;
mod expand;
mod graph;
mod lower;
mod machine;
mod native;
mod op;
mod opt;
mod order;
mod plain;
mod stack;
mod text;
mod unit;
mod verify;

pub use binary::BadFile;
pub use build::{Fact, Flow, Here, Source, Step};
pub use bytecode::{Function, Insn, Module, R, Trap};
pub use check::Unsound;
pub use code::{Code, Left};
pub use expand::Cursor;
pub use graph::{Block, Frame, FrameState, Graph, Inst, Language, Loop, Object, Slot};
pub use lower::{Context, Exit, Host};
pub use machine::{Machine, same};
pub use native::{Backend, Compiled, Isa};
pub use op::{Access, B, Binary, Compare, Convert, Effect, Fs, Node, Op, Overflowing, Rep, Unary, V};
pub use stack::{Activation, Code as StackCode, Full, Kind, Stack};
pub use text::BadText;
pub use verify::Invalid;
