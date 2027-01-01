//! The operations of a graph.

/// An instruction, which is also the value it gives.
pub type V = u32;
/// A block.
pub type B = u32;
/// A frame state.
pub type Fs = u32;

pub(crate) fn index(n: usize) -> u32 {
    u32::try_from(n).expect("fewer than 2^32 of anything in a graph")
}

/// What a value is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rep {
    /// No value.
    None,
    Bool,
    I32,
    I64,
    F32,
    F64,
    /// A word of the language, which the collector looks at.
    Word,
}

/// On integers or floats, as the operands are; shifts take the count modulo the width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binary {
    Add,
    Sub,
    Mul,
    /// Of floats, or of signed integers. The divisor of integers is not zero and the quotient fits: the graph has checked it.
    Div,
    DivU,
    Rem,
    RemU,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    ShrU,
    Rotl,
    Rotr,
    Min,
    Max,
    CopySign,
}

/// Integer arithmetic that goes back to the interpreter when the result does not fit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overflowing {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unary {
    Neg,
    Abs,
    Sqrt,
    Ceil,
    Floor,
    Trunc,
    Nearest,
    Clz,
    Ctz,
    Popcnt,
    /// Of the low 8, 16 or 32 bits.
    Sext8,
    Sext16,
    Sext32,
}

/// Greater is less with the operands exchanged. A NaN is unequal to everything and neither less nor greater.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Compare {
    Eq,
    Ne,
    Lt,
    LtU,
    Le,
    LeU,
}

/// To the instruction's type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Convert {
    /// The same bits: the low ones when it is narrower, zero-extended when it is wider.
    Bits,
    /// Sign-extended.
    Sext,
    /// A signed integer to a float.
    IntToFloat,
    UintToFloat,
    /// A float to a signed integer, saturating; a NaN gives 0.
    FloatToInt,
    FloatToUint,
    /// A float to a signed integer, when it fits; else it gives some integer, not the same on every machine.
    Truncate,
    /// Between floats.
    Float,
}

/// Kinds of memory, which the language tells apart: what is written of one kind leaves what is read of another as it was.
///
/// There are 32. A language with more, say one for each slot of an object, has several share one: that is safe as long as it names a place the same way
/// wherever it is read or written. Less is moved then, and nothing wrongly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Memory(u32);

impl Memory {
    pub const NONE: Self = Self(0);
    /// Also what is of no kind the language has a number for.
    pub const ALL: Self = Self(u32::MAX);

    /// The kind with this number; numbers that are the same modulo 32 share one.
    pub const fn of(kind: u32) -> Self {
        Self(1 << (kind % u32::BITS))
    }

    /// What is of a kind in either.
    #[must_use]
    pub const fn and(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Whether some kind is in both.
    pub const fn meets(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }
}

/// A memory access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Access {
    pub bytes: u8,
    /// A narrow load is sign-extended.
    pub signed: bool,
    /// A load may be made wherever its address is at hand, also ahead of the checks and branches it comes after.
    pub anywhere: bool,
    /// What it may be of. Nothing writes to `Memory::NONE` as long as the code runs, so that a load there that may be made anywhere is no more than a
    /// calculation; a store is never there.
    pub memory: Memory,
}

impl Access {
    /// A word of 8 bytes, in any memory.
    pub const WORD: Self = Self { bytes: 8, signed: false, anywhere: false, memory: Memory::ALL };
}

/// What an operation does besides giving a value, and so what may be done with it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    /// Nothing: it depends on its operands alone and can be anywhere.
    Pure,
    /// It reads this memory, and can be anywhere no write to it is passed.
    Read(Memory),
    /// Nothing, but only what comes before it makes it safe. It goes when nobody uses its value.
    Fixed,
    /// It looks at its operands alone and may go back to the interpreter: it can be earlier, with an earlier state.
    Guard,
    /// A guard that also looks at this memory: it can be earlier where no write to it is passed.
    Look(Memory),
    /// Anything else. It stays where it is, and may write to this memory and no other.
    Write(Memory),
}

/// An operation only the language knows.
pub trait Node {
    fn operands(&self, f: &mut dyn FnMut(V));

    fn operands_mut(&mut self, f: &mut dyn FnMut(&mut V));

    /// Where it goes back to the interpreter, when it can.
    fn frame_state(&self) -> Option<Fs> {
        None
    }

    /// Its frame state is `to` from now on. Only asked of a guard.
    fn set_frame_state(&mut self, _to: Fs) {}

    fn effect(&self) -> Effect {
        Effect::Write(Memory::ALL)
    }

    /// What a frame state may have in its stead when nothing but states reads it: the runtime makes the same of that, of the type that has.
    fn saved(&self) -> Option<V> {
        None
    }
}

/// Of a language without operations of its own.
impl Node for core::convert::Infallible {
    fn operands(&self, _: &mut dyn FnMut(V)) {
        match *self {}
    }

    fn operands_mut(&mut self, _: &mut dyn FnMut(&mut V)) {
        match *self {}
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Op<N> {
    /// These bits, as a value of the instruction's type.
    Bits(u64),
    /// A word the code is entered with.
    Param(u32),
    /// One value for each predecessor of the block, in their order.
    Phi(Vec<V>),
    Binary(Binary, V, V),
    Overflowing(Overflowing, V, V, Fs),
    Unary(Unary, V),
    Compare(Compare, V, V),
    Convert(Convert, V),
    /// The second when the first is set, else the third.
    Select(V, V, V),
    /// The value at an address and an offset.
    Load(Access, V, i32),
    Store(Access, V, i32, V),
    /// Goes back to the interpreter unless the value is as told.
    Check(V, bool, Fs),
    /// Calls the machine code at an address, which writes to this memory and no other. Where there is a state it may throw: the code goes back with that when
    /// [`Context::thrown`](crate::Context::thrown) is not 0 afterwards. The state cannot read what the call gives. A call that neither writes nor throws
    /// goes when nobody uses its value.
    Call(V, Vec<V>, Memory, Option<Fs>),
    /// Takes the price of this many instructions of the interpreter from the budget.
    Charge(u32),
    /// What is left of it: read anew each time, as somebody else may set it.
    Budget,
    /// Goes back to the interpreter when the budget is spent or somebody waits.
    Poll(Fs),
    /// The address of a word the function has on the stack, one of those it has [`reserve`](crate::Graph::reserve)d.
    Reserved(u32),
    /// Whether the machine code's frame on the stack is not below [`Context::floor`](crate::Context::floor), by the address `Op::Reserved(0)` has; what to do
    /// when it is not is up to the language. A call that is gone into has no frame of its own: there it is about the one of the code it is in. The
    /// runtime may set the floor during any call, so it is asked where it stands, neither earlier nor for a later place.
    Room,
    Language(N),
    Jump(B),
    Branch(V, B, B),
    Return(V),
    /// Goes back to the interpreter.
    Deopt(Fs),
}

/// Calls `$f` with each operand of `$op`, by reference as `$op` is; `$language` does it for a node of the language.
macro_rules! operands {
    ($op:expr, $f:ident, $n:ident => $language:expr) => {
        match $op {
            Op::Bits(_) | Op::Param(_) | Op::Charge(_) | Op::Budget | Op::Poll(_) | Op::Reserved(_) | Op::Room | Op::Jump(_) | Op::Deopt(_) => {}
            Op::Phi(vs) => vs.into_iter().for_each(&mut $f),
            Op::Unary(_, a) | Op::Convert(_, a) | Op::Load(_, a, _) | Op::Check(a, ..) | Op::Branch(a, ..) | Op::Return(a) => $f(a),
            Op::Binary(_, a, b) | Op::Overflowing(_, a, b, _) | Op::Compare(_, a, b) | Op::Store(_, a, _, b) => {
                $f(a);
                $f(b);
            }
            Op::Select(c, a, b) => {
                $f(c);
                $f(a);
                $f(b);
            }
            Op::Call(code, args, ..) => {
                $f(code);
                args.into_iter().for_each(&mut $f);
            }
            Op::Language($n) => $language,
        }
    };
}

impl<N: Node> Op<N> {
    pub fn operands(&self, mut f: impl FnMut(V)) {
        let mut each = |v: &V| f(*v);
        operands!(self, each, n => n.operands(&mut |v| each(&v)));
    }

    pub fn operands_mut(&mut self, mut f: impl FnMut(&mut V)) {
        operands!(self, f, n => n.operands_mut(&mut f));
    }

    pub fn frame_state(&self) -> Option<Fs> {
        match self {
            Op::Overflowing(.., fs) | Op::Check(.., fs) | Op::Poll(fs) | Op::Deopt(fs) => Some(*fs),
            Op::Call(.., fs) => *fs,
            Op::Language(n) => n.frame_state(),
            _ => None,
        }
    }

    pub(crate) fn set_frame_state(&mut self, to: Fs) {
        match self {
            Op::Overflowing(.., fs) | Op::Check(.., fs) | Op::Poll(fs) | Op::Deopt(fs) | Op::Call(.., Some(fs)) => *fs = to,
            Op::Language(n) => n.set_frame_state(to),
            _ => {}
        }
    }

    pub fn is_terminator(&self) -> bool {
        matches!(self, Op::Jump(_) | Op::Branch(..) | Op::Return(_) | Op::Deopt(_))
    }

    pub fn successors(&self) -> impl Iterator<Item = B> + use<N> {
        let (a, b) = match self {
            Op::Jump(t) => (Some(*t), None),
            Op::Branch(_, t, f) => (Some(*t), Some(*f)),
            _ => (None, None),
        };
        a.into_iter().chain(b)
    }

    pub fn effect(&self) -> Effect {
        match self {
            Op::Bits(_) | Op::Reserved(_) | Op::Unary(..) | Op::Compare(..) | Op::Convert(..) | Op::Select(..) | Op::Load(Access { anywhere: true, memory: Memory::NONE, .. }, ..) => Effect::Pure,
            Op::Binary(op, ..) if !matches!(op, Binary::Div | Binary::DivU | Binary::Rem | Binary::RemU) => Effect::Pure,
            Op::Load(Access { anywhere: true, memory, .. }, ..) => Effect::Read(*memory),
            Op::Binary(..) | Op::Load(..) | Op::Param(_) | Op::Phi(_) | Op::Room | Op::Call(.., Memory::NONE, None) => Effect::Fixed,
            Op::Overflowing(..) | Op::Check(..) => Effect::Guard,
            Op::Language(n) => n.effect(),
            Op::Store(access, ..) => Effect::Write(access.memory),
            Op::Call(.., memory, _) => Effect::Write(*memory),
            Op::Charge(_) | Op::Budget | Op::Poll(_) | Op::Jump(_) | Op::Branch(..) | Op::Return(_) | Op::Deopt(_) => Effect::Write(Memory::NONE),
        }
    }
}
