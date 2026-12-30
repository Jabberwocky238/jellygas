//! The engine's own bytecode: what it runs, and is tested with, without any language.
//!
//! A machine of registers. Each has one type for the whole function, so no instruction names a type: `add r2, r0, r1` adds what the three are. Registers
//! that are no parameters start as 0. Speculation is in the code itself: `guard` and the `.try` arithmetic name where to go when what nearly always holds
//! does not; compiled code has no such way and goes back to the interpreter at that instruction.

use crate::op::{Binary, Compare, Convert, Overflowing, Rep, Unary};

/// A register.
pub type R = u16;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Module {
    /// The bytes of its memory, which starts as 0.
    pub memory: u32,
    /// What objects are made of.
    pub records: Vec<Record>,
    /// They start as 0 and stay between runs.
    pub globals: Vec<Global>,
    pub functions: Vec<Function>,
}

/// The fields of an object, each with its type; they start as 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    /// No other record of the module has it.
    pub name: String,
    pub fields: Vec<Rep>,
}

/// A variable every function can reach. Compiled code takes it for a constant until it has been changed a few times.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Global {
    /// No other global of the module has it.
    pub name: String,
    /// Not a reference.
    pub ty: Rep,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    /// No other function of the module has it.
    pub name: String,
    /// The type of each register: `Bool`, `I32`, `I64`, `F32`, `F64`, or `Word`: a reference to an object of any record, or to none.
    pub registers: Vec<Rep>,
    /// The first registers are the parameters.
    pub params: u16,
    pub result: Rep,
    pub code: Vec<Insn>,
    /// The first that has the instruction is the one that catches.
    pub handlers: Vec<Handler>,
}

/// What is thrown by the instructions from `from` up to `to`, or by what they call, goes on at `target` with the value in `register`, an `i64`. Catching
/// takes 1 of the fuel. A trap is not caught.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Handler {
    pub from: u32,
    pub to: u32,
    pub target: u32,
    pub register: R,
}

impl Function {
    /// What catches a value thrown at `pc`.
    pub(crate) fn handler(&self, pc: u32) -> Option<&Handler> {
        self.handlers.iter().find(|h| (h.from..h.to).contains(&pc))
    }
}

/// Registers in the order they are written: the result first. A target is the index of an instruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Insn {
    /// The bits of the value, the high ones 0.
    Const(R, u64),
    Move(R, R),
    /// The third when the second is set, else the fourth.
    Select(R, R, R, R),
    /// An integer divided by 0, and a quotient that does not fit, trap.
    Binary(Binary, R, R, R),
    /// Goes to the target, with the result as it was, when the arithmetic does not fit.
    Try(Overflowing, R, R, R, u32),
    Unary(Unary, R, R),
    Compare(Compare, R, R, R),
    Convert(Convert, R, R),
    /// Of so many bytes, sign-extended if so, at an unsigned `i32` and an offset; traps outside the memory.
    Load(u8, bool, R, R, u32),
    /// Its first register is the value.
    Store(u8, R, R, u32),
    Jump(u32),
    /// Goes to the target when the register is as told.
    If(bool, R, u32),
    /// Goes to the target unless the register is set, which seldom happens.
    Guard(R, u32),
    /// Calls the function of that index.
    Call(R, u32, Vec<R>),
    Return(R),
    Trap,
    /// Throws an `i64`.
    Throw(R),
    /// A new object of the record.
    New(R, u32),
    /// A field of an object, which traps unless it is of that record.
    Get(R, R, u32, u32),
    /// Its first register is the value.
    Set(R, R, u32, u32),
    /// The value of a global.
    Read(R, u32),
    /// The register is the value.
    Write(R, u32),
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

/// An instruction without its operands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Const,
    Move,
    Select,
    Binary(Binary),
    Try(Overflowing),
    Unary(Unary),
    Compare(Compare),
    Convert(Convert),
    Load(u8, bool),
    Store(u8),
    Jump,
    If(bool),
    Guard,
    Call,
    Return,
    Trap,
    Throw,
    New,
    Get,
    Set,
    Read,
    Write,
}

/// What an operand is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Shape {
    Register,
    /// Of the type of the register before it.
    Constant,
    Offset,
    Record,
    Global,
    /// By its number.
    Field,
    Target,
    Function,
    /// All that are left.
    Arguments,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Operand {
    Register(R),
    Constant(u64),
    Number(u32),
    Arguments(Vec<R>),
}

impl Kind {
    /// The number of each instruction in a file, which never changes, and its name.
    pub(crate) const ALL: [(u8, &str, Self); 70] = [
        (0x00, "const", Self::Const),
        (0x01, "mov", Self::Move),
        (0x02, "select", Self::Select),
        (0x08, "jump", Self::Jump),
        (0x09, "if", Self::If(true)),
        (0x0a, "ifnot", Self::If(false)),
        (0x0b, "guard", Self::Guard),
        (0x0c, "call", Self::Call),
        (0x0d, "ret", Self::Return),
        (0x0e, "trap", Self::Trap),
        (0x0f, "throw", Self::Throw),
        (0x10, "add", Self::Binary(Binary::Add)),
        (0x11, "sub", Self::Binary(Binary::Sub)),
        (0x12, "mul", Self::Binary(Binary::Mul)),
        (0x13, "div", Self::Binary(Binary::Div)),
        (0x14, "div.u", Self::Binary(Binary::DivU)),
        (0x15, "rem", Self::Binary(Binary::Rem)),
        (0x16, "rem.u", Self::Binary(Binary::RemU)),
        (0x17, "and", Self::Binary(Binary::And)),
        (0x18, "or", Self::Binary(Binary::Or)),
        (0x19, "xor", Self::Binary(Binary::Xor)),
        (0x1a, "shl", Self::Binary(Binary::Shl)),
        (0x1b, "shr", Self::Binary(Binary::Shr)),
        (0x1c, "shr.u", Self::Binary(Binary::ShrU)),
        (0x1d, "rotl", Self::Binary(Binary::Rotl)),
        (0x1e, "rotr", Self::Binary(Binary::Rotr)),
        (0x1f, "min", Self::Binary(Binary::Min)),
        (0x20, "max", Self::Binary(Binary::Max)),
        (0x21, "copysign", Self::Binary(Binary::CopySign)),
        (0x28, "add.try", Self::Try(Overflowing::Add)),
        (0x29, "sub.try", Self::Try(Overflowing::Sub)),
        (0x2a, "mul.try", Self::Try(Overflowing::Mul)),
        (0x30, "eq", Self::Compare(Compare::Eq)),
        (0x31, "ne", Self::Compare(Compare::Ne)),
        (0x32, "lt", Self::Compare(Compare::Lt)),
        (0x33, "lt.u", Self::Compare(Compare::LtU)),
        (0x34, "le", Self::Compare(Compare::Le)),
        (0x35, "le.u", Self::Compare(Compare::LeU)),
        (0x40, "neg", Self::Unary(Unary::Neg)),
        (0x41, "abs", Self::Unary(Unary::Abs)),
        (0x42, "sqrt", Self::Unary(Unary::Sqrt)),
        (0x43, "ceil", Self::Unary(Unary::Ceil)),
        (0x44, "floor", Self::Unary(Unary::Floor)),
        (0x45, "trunc", Self::Unary(Unary::Trunc)),
        (0x46, "nearest", Self::Unary(Unary::Nearest)),
        (0x47, "clz", Self::Unary(Unary::Clz)),
        (0x48, "ctz", Self::Unary(Unary::Ctz)),
        (0x49, "popcnt", Self::Unary(Unary::Popcnt)),
        (0x4a, "sext8", Self::Unary(Unary::Sext8)),
        (0x4b, "sext16", Self::Unary(Unary::Sext16)),
        (0x4c, "sext32", Self::Unary(Unary::Sext32)),
        (0x50, "bits", Self::Convert(Convert::Bits)),
        (0x51, "sext", Self::Convert(Convert::Sext)),
        (0x52, "float", Self::Convert(Convert::IntToFloat)),
        (0x53, "float.u", Self::Convert(Convert::UintToFloat)),
        (0x54, "int", Self::Convert(Convert::FloatToInt)),
        (0x55, "int.u", Self::Convert(Convert::FloatToUint)),
        (0x56, "round", Self::Convert(Convert::Float)),
        (0x60, "load8", Self::Load(1, true)),
        (0x61, "load8.u", Self::Load(1, false)),
        (0x62, "load16", Self::Load(2, true)),
        (0x63, "load16.u", Self::Load(2, false)),
        (0x64, "load32", Self::Load(4, true)),
        (0x65, "load32.u", Self::Load(4, false)),
        (0x66, "load64", Self::Load(8, false)),
        (0x70, "new", Self::New),
        (0x71, "get", Self::Get),
        (0x72, "set", Self::Set),
        (0x78, "read", Self::Read),
        (0x79, "write", Self::Write),
    ];
    /// As `ALL`, of the instructions that store.
    pub(crate) const STORES: [(u8, &str, Self); 4] = [(0x68, "store8", Self::Store(1)), (0x69, "store16", Self::Store(2)), (0x6a, "store32", Self::Store(4)), (0x6b, "store64", Self::Store(8))];

    fn find(f: impl Fn(&(u8, &str, Self)) -> bool) -> Option<(u8, &'static str, Self)> {
        Self::ALL.into_iter().chain(Self::STORES).find(f)
    }

    pub(crate) fn from_code(code: u8) -> Option<Self> {
        Self::find(|x| x.0 == code).map(|x| x.2)
    }

    pub(crate) fn from_name(name: &str) -> Option<Self> {
        Self::find(|x| x.1 == name).map(|x| x.2)
    }

    fn entry(self) -> (u8, &'static str, Self) {
        Self::find(|x| x.2 == self).expect("every instruction is in the table")
    }

    pub(crate) fn code(self) -> u8 {
        self.entry().0
    }

    pub(crate) fn name(self) -> &'static str {
        self.entry().1
    }

    pub(crate) fn shape(self) -> &'static [Shape] {
        use Shape::{Arguments, Constant, Field, Function, Global, Offset, Record, Register, Target};
        match self {
            Self::Const => &[Register, Constant],
            Self::Move | Self::Unary(_) | Self::Convert(_) => &[Register, Register],
            Self::Binary(_) | Self::Compare(_) => &[Register, Register, Register],
            Self::Select => &[Register, Register, Register, Register],
            Self::Try(_) => &[Register, Register, Register, Target],
            Self::Load(..) | Self::Store(_) => &[Register, Register, Offset],
            Self::Jump => &[Target],
            Self::If(_) | Self::Guard => &[Register, Target],
            Self::Call => &[Register, Function, Arguments],
            Self::Return | Self::Throw => &[Register],
            Self::Trap => &[],
            Self::New => &[Register, Record],
            Self::Read | Self::Write => &[Register, Global],
            Self::Get | Self::Set => &[Register, Register, Record, Field],
        }
    }
}

impl Insn {
    /// The parts both forms of a file are made of.
    pub(crate) fn parts(&self) -> (Kind, Vec<Operand>) {
        use Operand::{Arguments, Constant, Number, Register as Reg};
        match *self {
            Self::Const(d, x) => (Kind::Const, vec![Reg(d), Constant(x)]),
            Self::Move(d, a) => (Kind::Move, vec![Reg(d), Reg(a)]),
            Self::Select(d, c, a, b) => (Kind::Select, vec![Reg(d), Reg(c), Reg(a), Reg(b)]),
            Self::Binary(op, d, a, b) => (Kind::Binary(op), vec![Reg(d), Reg(a), Reg(b)]),
            Self::Try(op, d, a, b, t) => (Kind::Try(op), vec![Reg(d), Reg(a), Reg(b), Number(t)]),
            Self::Unary(op, d, a) => (Kind::Unary(op), vec![Reg(d), Reg(a)]),
            Self::Compare(op, d, a, b) => (Kind::Compare(op), vec![Reg(d), Reg(a), Reg(b)]),
            Self::Convert(op, d, a) => (Kind::Convert(op), vec![Reg(d), Reg(a)]),
            Self::Load(bytes, signed, d, a, off) => (Kind::Load(bytes, signed), vec![Reg(d), Reg(a), Number(off)]),
            Self::Store(bytes, x, a, off) => (Kind::Store(bytes), vec![Reg(x), Reg(a), Number(off)]),
            Self::Jump(t) => (Kind::Jump, vec![Number(t)]),
            Self::If(want, c, t) => (Kind::If(want), vec![Reg(c), Number(t)]),
            Self::Guard(c, t) => (Kind::Guard, vec![Reg(c), Number(t)]),
            Self::Call(d, f, ref args) => (Kind::Call, vec![Reg(d), Number(f), Arguments(args.clone())]),
            Self::Return(a) => (Kind::Return, vec![Reg(a)]),
            Self::Trap => (Kind::Trap, Vec::new()),
            Self::Throw(a) => (Kind::Throw, vec![Reg(a)]),
            Self::New(d, k) => (Kind::New, vec![Reg(d), Number(k)]),
            Self::Get(d, o, k, i) => (Kind::Get, vec![Reg(d), Reg(o), Number(k), Number(i)]),
            Self::Set(x, o, k, i) => (Kind::Set, vec![Reg(x), Reg(o), Number(k), Number(i)]),
            Self::Read(d, g) => (Kind::Read, vec![Reg(d), Number(g)]),
            Self::Write(x, g) => (Kind::Write, vec![Reg(x), Number(g)]),
        }
    }

    /// The other way round; `None` when the operands are not of the kind's shape.
    pub(crate) fn new(kind: Kind, operands: Vec<Operand>) -> Option<Self> {
        use Operand::{Arguments, Constant, Number, Register as Reg};
        let mut operands = operands.into_iter();
        let four = [operands.next(), operands.next(), operands.next(), operands.next()];
        Some(match (kind, four) {
            (Kind::Const, [Some(Reg(d)), Some(Constant(x)), None, None]) => Self::Const(d, x),
            (Kind::Move, [Some(Reg(d)), Some(Reg(a)), None, None]) => Self::Move(d, a),
            (Kind::Select, [Some(Reg(d)), Some(Reg(c)), Some(Reg(a)), Some(Reg(b))]) => Self::Select(d, c, a, b),
            (Kind::Binary(op), [Some(Reg(d)), Some(Reg(a)), Some(Reg(b)), None]) => Self::Binary(op, d, a, b),
            (Kind::Try(op), [Some(Reg(d)), Some(Reg(a)), Some(Reg(b)), Some(Number(t))]) => Self::Try(op, d, a, b, t),
            (Kind::Unary(op), [Some(Reg(d)), Some(Reg(a)), None, None]) => Self::Unary(op, d, a),
            (Kind::Compare(op), [Some(Reg(d)), Some(Reg(a)), Some(Reg(b)), None]) => Self::Compare(op, d, a, b),
            (Kind::Convert(op), [Some(Reg(d)), Some(Reg(a)), None, None]) => Self::Convert(op, d, a),
            (Kind::Load(bytes, signed), [Some(Reg(d)), Some(Reg(a)), Some(Number(off)), None]) => Self::Load(bytes, signed, d, a, off),
            (Kind::Store(bytes), [Some(Reg(x)), Some(Reg(a)), Some(Number(off)), None]) => Self::Store(bytes, x, a, off),
            (Kind::Jump, [Some(Number(t)), None, None, None]) => Self::Jump(t),
            (Kind::If(want), [Some(Reg(c)), Some(Number(t)), None, None]) => Self::If(want, c, t),
            (Kind::Guard, [Some(Reg(c)), Some(Number(t)), None, None]) => Self::Guard(c, t),
            (Kind::Call, [Some(Reg(d)), Some(Number(f)), Some(Arguments(args)), None]) => Self::Call(d, f, args),
            (Kind::Return, [Some(Reg(a)), None, None, None]) => Self::Return(a),
            (Kind::New, [Some(Reg(d)), Some(Number(k)), None, None]) => Self::New(d, k),
            (Kind::Get, [Some(Reg(d)), Some(Reg(o)), Some(Number(k)), Some(Number(i))]) => Self::Get(d, o, k, i),
            (Kind::Set, [Some(Reg(x)), Some(Reg(o)), Some(Number(k)), Some(Number(i))]) => Self::Set(x, o, k, i),
            (Kind::Read, [Some(Reg(d)), Some(Number(g)), None, None]) => Self::Read(d, g),
            (Kind::Write, [Some(Reg(x)), Some(Number(g)), None, None]) => Self::Write(x, g),
            (Kind::Throw, [Some(Reg(a)), None, None, None]) => Self::Throw(a),
            (Kind::Trap, [None, None, None, None]) => Self::Trap,
            _ => return None,
        })
    }

    /// Where it may go other than to the next instruction.
    pub fn target(&self) -> Option<u32> {
        match *self {
            Self::Jump(t) | Self::If(_, _, t) | Self::Guard(_, t) | Self::Try(.., t) => Some(t),
            _ => None,
        }
    }

    /// Whether the next instruction can come after it.
    pub fn goes_on(&self) -> bool {
        !matches!(self, Self::Jump(_) | Self::Return(_) | Self::Trap | Self::Throw(_))
    }

    /// The register it writes.
    pub fn result(&self) -> Option<R> {
        match *self {
            Self::Store(..) | Self::Set(..) | Self::Write(..) | Self::Jump(_) | Self::If(..) | Self::Guard(..) | Self::Return(_) | Self::Trap | Self::Throw(_) => None,
            _ => self.registers().next(),
        }
    }

    /// The registers it reads.
    pub fn reads(&self) -> impl Iterator<Item = R> {
        self.registers().skip(usize::from(self.result().is_some()))
    }

    pub(crate) fn registers(&self) -> impl Iterator<Item = R> {
        self.parts().1.into_iter().flat_map(|x| match x {
            Operand::Register(r) => vec![r],
            Operand::Arguments(rs) => rs,
            _ => Vec::new(),
        })
    }
}

impl Module {
    /// The index of the function `name`.
    pub fn function(&self, name: &str) -> Option<u32> {
        (0..).zip(&self.functions).find(|(_, f)| f.name == name).map(|x| x.0)
    }
}
