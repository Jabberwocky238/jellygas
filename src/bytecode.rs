//! The engine's own bytecode: what it runs, and is tested with, without any language.
//!
//! A machine of registers, whose instructions are those of `instructions.rs`. There are no functions, only entries: places that are called. What one takes
//! and gives follows from its code. Speculation is in the code itself: `guard` and the `.try` arithmetic name where to go when what nearly always holds
//! does not; compiled code has no such way and goes back to the interpreter at that instruction.

use crate::isa::Insn;
use crate::op::Rep;

/// A register.
pub type R = u16;

/// Sound bytecode: it runs without anybody looking at types or bounds of the code again.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    pub(crate) file: File,
    /// By entry.
    pub(crate) functions: Vec<Function>,
}

/// What is in a file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct File {
    /// The bytes of the memory, which starts as 0.
    pub(crate) memory: u32,
    /// What objects are made of: a name, and the type of each field; they start as 0.
    pub(crate) records: Vec<(String, Vec<Rep>)>,
    /// Variables all code can reach. They start as 0 and stay between runs. Compiled code takes one for a constant until it has been changed a few times.
    pub(crate) globals: Vec<(String, Rep)>,
    /// Each reaches up to the next one.
    pub(crate) entries: Vec<Entry>,
    /// In the order the code first names them.
    pub(crate) constants: Vec<u64>,
    pub(crate) code: Vec<u64>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Entry {
    pub(crate) name: String,
    /// The first of its instructions.
    pub(crate) start: u32,
    /// The first that has the instruction is the one that catches.
    pub(crate) handlers: Vec<Handler>,
}

/// What is thrown by the instructions from `from` up to `to`, counted from the entry, or by what they call, goes on at `target` with the value in
/// `register`, an `i64`. Catching takes 1 of the fuel. A trap is not caught.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Handler {
    pub(crate) from: u32,
    pub(crate) to: u32,
    pub(crate) target: u32,
    pub(crate) register: R,
}

/// What is known of the code of an entry.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Function {
    /// Targets are counted from the entry.
    pub(crate) code: Vec<Insn>,
    /// Of each register the type it always is read and written as, or one that holds all of them.
    pub(crate) registers: Vec<Rep>,
    /// Up to the last register that is read before it is written: those are the arguments.
    pub(crate) params: u16,
    /// `None` when it never returns.
    pub(crate) result: Option<Rep>,
    pub(crate) handlers: Vec<Handler>,
}

impl Function {
    /// What catches a value thrown at `pc`.
    pub(crate) fn handler(&self, pc: u32) -> Option<&Handler> {
        self.handlers.iter().find(|h| (h.from..h.to).contains(&pc))
    }
}

impl Module {
    /// The number of the entry `name`.
    pub fn entry(&self, name: &str) -> Option<u32> {
        (0..).zip(&self.file.entries).find(|(_, e)| e.name == name).map(|x| x.0)
    }

    /// The names of the entries, in the order of their numbers.
    pub fn entries(&self) -> impl Iterator<Item = &str> {
        self.file.entries.iter().map(|e| &e.name[..])
    }

    /// The types of the arguments of an entry.
    pub fn takes(&self, entry: u32) -> &[Rep] {
        let f = &self.functions[entry as usize];
        &f.registers[..f.params.into()]
    }

    /// The type an entry returns, if it does.
    pub fn gives(&self, entry: u32) -> Option<Rep> {
        self.functions[entry as usize].result
    }

    /// Where the loops of an entry start.
    pub fn loops(&self, entry: u32) -> impl Iterator<Item = u32> {
        (0..).zip(&self.functions[entry as usize].code).filter_map(|(pc, i)| i.target().filter(|&t| t <= pc))
    }
}

/// Why a run ended without a result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trap {
    DivideByZero,
    Overflow,
    OutOfBounds,
    /// The instruction `trap`.
    Unreachable,
    OutOfFuel,
    StackOverflow,
    /// To no object, or one of another record.
    BadReference,
    /// Nobody caught it.
    Thrown(i64),
}

impl core::fmt::Display for Trap {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Thrown(x) => return write!(f, "thrown {x}"),
            Self::DivideByZero => "divide by zero",
            Self::Overflow => "overflow",
            Self::OutOfBounds => "out of bounds",
            Self::Unreachable => "unreachable",
            Self::OutOfFuel => "out of fuel",
            Self::StackOverflow => "stack overflow",
            Self::BadReference => "bad reference",
        })
    }
}
