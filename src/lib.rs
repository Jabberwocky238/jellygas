//! A speculative JIT engine for managed languages.
//!
//! It knows values, memory, guards and the frames to go back to, and no language: what an object is, what a call does and how a frame of the interpreter
//! looks are the embedder's, who gives them as a [`Language`].

#![no_std]

extern crate alloc;

mod graph;
mod op;
mod opt;
mod order;
mod verify;

pub use graph::{Block, Frame, FrameState, Graph, Inst, Language, Loop, Object, Slot};
pub use op::{Access, B, Binary, Compare, Convert, Effect, Fs, Node, Op, Overflowing, Rep, Unary, V};
pub use verify::Invalid;
