//! The instructions of the engine's own bytecode: how each is written and which bits it is.
//!
//! A word is 64 bits: three places of 16, a type, what is particular to the instruction, and its number, which never changes:
//!
//! ```text
//! 63      48 47      32 31      16 15  12 11   8 7      0
//! [  third ] [ second ] [  first ] [ sub ] [ type ] [ number ]
//! ```
//!
//! A register has no type. An operand of the type `T` is the low bits of a register, a result fills it, with the high bits 0. Greater is less with the
//! operands exchanged.

use mliruno::context::{BlockId, Context, StaticSingleAssignment, ValueId};
use mliruno::format::{AsmCursor, AsmParse, AsmPrint, AsmPrinter, MCParse, MCPrint, McCursor, McOut, ParseError, PrintError, mlir};

use crate::isa::{CONSTANT, Cond, ENTRY, FIELD, GLOBAL, JUMP, Mode, Name, Num, Obj, RECORD, Type, Width};

/// A constant.
#[mlir::op(
    "jelly.li",
    asmfmt = "`li` $ty $d `,` $value",
    mcfmt = "value:32 d:16 0000 ty:4 00000001 @fixup(CONSTANT)"
)]
#[derive(PartialEq)]
pub struct Li {
    pub ty: Type,
    pub value: Name,
    #[dtype]
    pub d: Num,
}

/// The reference to nothing.
#[mlir::op(
    "jelly.null",
    asmfmt = "`null` $d",
    mcfmt = "0000000000000000 0000000000000000 d:16 0000 0000 00000010"
)]
#[derive(PartialEq)]
pub struct Null {
    #[dtype]
    pub d: Obj,
}

/// A copy.
#[mlir::op(
    "jelly.mv",
    asmfmt = "`mv` $ty $d `,` $a",
    mcfmt = "0000000000000000 a:16 d:16 0000 ty:4 00000011"
)]
#[derive(PartialEq)]
pub struct Mv {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype]
    pub d: Num,
}

/// A copy of a reference.
#[mlir::op(
    "jelly.mvo",
    asmfmt = "`mvo` $d `,` $a",
    mcfmt = "0000000000000000 a:16 d:16 0000 0000 00000100"
)]
#[derive(PartialEq)]
pub struct Mvo {
    #[dtype(reg = Obj)]
    pub a: ValueId,
    #[dtype]
    pub d: Obj,
}

/// `d` becomes `a` when the lowest bit of `c` is set, and stays what it is otherwise.
#[mlir::op(
    "jelly.sel",
    asmfmt = "`sel` $ty $d `,` $c `,` $a",
    mcfmt = "a:16 c:16 {d,old}:16 0000 ty:4 00000101"
)]
#[derive(PartialEq)]
pub struct Sel {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub old: ValueId,
    #[dtype(reg = Num)]
    pub c: ValueId,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype]
    pub d: Num,
}

/// [`Sel`] of references.
#[mlir::op(
    "jelly.selo",
    asmfmt = "`selo` $d `,` $c `,` $a",
    mcfmt = "a:16 c:16 {d,old}:16 0000 0000 00000110"
)]
#[derive(PartialEq)]
pub struct Selo {
    #[dtype(reg = Obj)]
    pub old: ValueId,
    #[dtype(reg = Num)]
    pub c: ValueId,
    #[dtype(reg = Obj)]
    pub a: ValueId,
    #[dtype]
    pub d: Obj,
}

/// Of integers or floats, as the type is; so are the next ones.
#[mlir::op(
    "jelly.add",
    asmfmt = "`add` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00000111"
)]
#[derive(PartialEq)]
pub struct Add {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// A difference.
#[mlir::op(
    "jelly.sub",
    asmfmt = "`sub` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00001000"
)]
#[derive(PartialEq)]
pub struct Sub {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// A product.
#[mlir::op(
    "jelly.mul",
    asmfmt = "`mul` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00001001"
)]
#[derive(PartialEq)]
pub struct Mul {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// A quotient. An integer divided by 0, and a quotient that does not fit, trap.
#[mlir::op(
    "jelly.div",
    asmfmt = "`div` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00001010"
)]
#[derive(PartialEq)]
pub struct Div {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// A quotient of unsigned integers.
#[mlir::op(
    "jelly.divu",
    asmfmt = "`divu` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00001011"
)]
#[derive(PartialEq)]
pub struct Divu {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// A remainder, which has the sign of `a`.
#[mlir::op(
    "jelly.rem",
    asmfmt = "`rem` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00001100"
)]
#[derive(PartialEq)]
pub struct Rem {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// A remainder of unsigned integers.
#[mlir::op(
    "jelly.remu",
    asmfmt = "`remu` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00001101"
)]
#[derive(PartialEq)]
pub struct Remu {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// Bits that are set in both.
#[mlir::op(
    "jelly.and",
    asmfmt = "`and` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00001110"
)]
#[derive(PartialEq)]
pub struct And {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// Bits that are set in either.
#[mlir::op(
    "jelly.or",
    asmfmt = "`or` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00001111"
)]
#[derive(PartialEq)]
pub struct Or {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// Bits that are set in one.
#[mlir::op(
    "jelly.xor",
    asmfmt = "`xor` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00010000"
)]
#[derive(PartialEq)]
pub struct Xor {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// Shifts take the count modulo the width.
#[mlir::op(
    "jelly.shl",
    asmfmt = "`shl` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00010001"
)]
#[derive(PartialEq)]
pub struct Shl {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// A shift that keeps the sign.
#[mlir::op(
    "jelly.shr",
    asmfmt = "`shr` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00010010"
)]
#[derive(PartialEq)]
pub struct Shr {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// A shift that fills with 0.
#[mlir::op(
    "jelly.shru",
    asmfmt = "`shru` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00010011"
)]
#[derive(PartialEq)]
pub struct Shru {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// A rotation to the left.
#[mlir::op(
    "jelly.rotl",
    asmfmt = "`rotl` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00010100"
)]
#[derive(PartialEq)]
pub struct Rotl {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// A rotation to the right.
#[mlir::op(
    "jelly.rotr",
    asmfmt = "`rotr` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00010101"
)]
#[derive(PartialEq)]
pub struct Rotr {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// The lesser one; a NaN when one is.
#[mlir::op(
    "jelly.min",
    asmfmt = "`min` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00010110"
)]
#[derive(PartialEq)]
pub struct Min {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// The greater one; a NaN when one is.
#[mlir::op(
    "jelly.max",
    asmfmt = "`max` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00010111"
)]
#[derive(PartialEq)]
pub struct Max {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// `a` with the sign of `b`, of floats.
#[mlir::op(
    "jelly.copysign",
    asmfmt = "`copysign` $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 ty:4 00011000"
)]
#[derive(PartialEq)]
pub struct Copysign {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// Adds a small integer.
#[mlir::op(
    "jelly.addi",
    asmfmt = "`addi` $ty $d `,` $a `,` $imm",
    mcfmt = "imm:16 a:16 d:16 0000 ty:4 00011001"
)]
#[derive(PartialEq)]
pub struct Addi {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    pub imm: i16,
    #[dtype]
    pub d: Num,
}

/// Adds `b` to `d`, or jumps with `d` as it is when the sum does not fit. Of signed integers, as are the next two.
#[mlir::op(
    "jelly.add_try",
    asmfmt = "`add.try` $ty $d `,` $b `,` $dest",
    mcfmt = "dest[18:3] b:16 {d,old}:16 0000 ty:4 00011010 @fixup(JUMP)",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct AddTry {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub old: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
    pub dest: BlockId,
    pub dest_args: Vec<ValueId>,
    pub fall: BlockId,
    pub fall_args: Vec<ValueId>,
}

/// Subtracts `b` from `d`, or jumps.
#[mlir::op(
    "jelly.sub_try",
    asmfmt = "`sub.try` $ty $d `,` $b `,` $dest",
    mcfmt = "dest[18:3] b:16 {d,old}:16 0000 ty:4 00011011 @fixup(JUMP)",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct SubTry {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub old: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
    pub dest: BlockId,
    pub dest_args: Vec<ValueId>,
    pub fall: BlockId,
    pub fall_args: Vec<ValueId>,
}

/// Multiplies `d` by `b`, or jumps.
#[mlir::op(
    "jelly.mul_try",
    asmfmt = "`mul.try` $ty $d `,` $b `,` $dest",
    mcfmt = "dest[18:3] b:16 {d,old}:16 0000 ty:4 00011100 @fixup(JUMP)",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct MulTry {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub old: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
    pub dest: BlockId,
    pub dest_args: Vec<ValueId>,
    pub fall: BlockId,
    pub fall_args: Vec<ValueId>,
}

/// The negative.
#[mlir::op(
    "jelly.neg",
    asmfmt = "`neg` $ty $d `,` $a",
    mcfmt = "0000000000000000 a:16 d:16 0000 ty:4 00011101"
)]
#[derive(PartialEq)]
pub struct Neg {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype]
    pub d: Num,
}

/// Without its sign.
#[mlir::op(
    "jelly.abs",
    asmfmt = "`abs` $ty $d `,` $a",
    mcfmt = "0000000000000000 a:16 d:16 0000 ty:4 00011110"
)]
#[derive(PartialEq)]
pub struct Abs {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype]
    pub d: Num,
}

/// The square root of a float.
#[mlir::op(
    "jelly.sqrt",
    asmfmt = "`sqrt` $ty $d `,` $a",
    mcfmt = "0000000000000000 a:16 d:16 0000 ty:4 00011111"
)]
#[derive(PartialEq)]
pub struct Sqrt {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype]
    pub d: Num,
}

/// A float without its fraction.
#[mlir::op(
    "jelly.round",
    asmfmt = "`round` $ty $mode $d `,` $a",
    mcfmt = "0000000000000000 a:16 d:16 mode:4 ty:4 00100000"
)]
#[derive(PartialEq)]
pub struct Round {
    pub ty: Type,
    pub mode: Mode,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype]
    pub d: Num,
}

/// The zeros above the highest set bit.
#[mlir::op(
    "jelly.clz",
    asmfmt = "`clz` $ty $d `,` $a",
    mcfmt = "0000000000000000 a:16 d:16 0000 ty:4 00100001"
)]
#[derive(PartialEq)]
pub struct Clz {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype]
    pub d: Num,
}

/// The zeros below the lowest set bit.
#[mlir::op(
    "jelly.ctz",
    asmfmt = "`ctz` $ty $d `,` $a",
    mcfmt = "0000000000000000 a:16 d:16 0000 ty:4 00100010"
)]
#[derive(PartialEq)]
pub struct Ctz {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype]
    pub d: Num,
}

/// The bits that are set.
#[mlir::op(
    "jelly.popcnt",
    asmfmt = "`popcnt` $ty $d `,` $a",
    mcfmt = "0000000000000000 a:16 d:16 0000 ty:4 00100011"
)]
#[derive(PartialEq)]
pub struct Popcnt {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype]
    pub d: Num,
}

/// The low bits, sign-extended.
#[mlir::op(
    "jelly.sext",
    asmfmt = "`sext` $ty $width $d `,` $a",
    mcfmt = "0000000000000000 a:16 d:16 width:4 ty:4 00100100"
)]
#[derive(PartialEq)]
pub struct Sext {
    pub ty: Type,
    pub width: Width,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype]
    pub d: Num,
}

/// To the first type from the second: between floats, or between a float and a signed integer. To an integer it saturates; a NaN gives 0.
#[mlir::op(
    "jelly.cvt",
    asmfmt = "`cvt` $ty $from $d `,` $a",
    mcfmt = "0000000000000000 a:16 d:16 from:4 ty:4 00100101"
)]
#[derive(PartialEq)]
pub struct Cvt {
    pub ty: Type,
    pub from: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype]
    pub d: Num,
}

/// [`Cvt`] with an unsigned integer.
#[mlir::op(
    "jelly.cvtu",
    asmfmt = "`cvtu` $ty $from $d `,` $a",
    mcfmt = "0000000000000000 a:16 d:16 from:4 ty:4 00100110"
)]
#[derive(PartialEq)]
pub struct Cvtu {
    pub ty: Type,
    pub from: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype]
    pub d: Num,
}

/// 1 when it holds, else 0. A NaN is unequal to everything and neither less nor greater.
#[mlir::op(
    "jelly.cmp",
    asmfmt = "`cmp` $cond $ty $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 cond:4 ty:4 00100111"
)]
#[derive(PartialEq)]
pub struct Cmp {
    pub cond: Cond,
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// 1 when both are the same object, or none.
#[mlir::op(
    "jelly.same",
    asmfmt = "`same` $d `,` $a `,` $b",
    mcfmt = "b:16 a:16 d:16 0000 0000 00101000"
)]
#[derive(PartialEq)]
pub struct Same {
    #[dtype(reg = Obj)]
    pub a: ValueId,
    #[dtype(reg = Obj)]
    pub b: ValueId,
    #[dtype]
    pub d: Num,
}

/// Jumps.
#[mlir::op(
    "jelly.j",
    asmfmt = "`j` $dest",
    mcfmt = "dest[18:3] 0000000000000000 0000000000000000 0000 0000 00101001 @fixup(JUMP)",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct J {
    pub dest: BlockId,
    pub dest_args: Vec<ValueId>,
}

/// Jumps when it holds.
#[mlir::op(
    "jelly.br",
    asmfmt = "`br` $cond $ty $a `,` $b `,` $dest",
    mcfmt = "dest[18:3] b:16 a:16 cond:4 ty:4 00101010 @fixup(JUMP)",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct Br {
    pub cond: Cond,
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
    #[dtype(reg = Num)]
    pub b: ValueId,
    pub dest: BlockId,
    pub dest_args: Vec<ValueId>,
    pub fall: BlockId,
    pub fall_args: Vec<ValueId>,
}

/// Jumps when the lowest bit is set.
#[mlir::op(
    "jelly.brt",
    asmfmt = "`brt` $c `,` $dest",
    mcfmt = "dest[18:3] 0000000000000000 c:16 0000 0000 00101011 @fixup(JUMP)",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct Brt {
    #[dtype(reg = Num)]
    pub c: ValueId,
    pub dest: BlockId,
    pub dest_args: Vec<ValueId>,
    pub fall: BlockId,
    pub fall_args: Vec<ValueId>,
}

/// Jumps when the lowest bit is not set.
#[mlir::op(
    "jelly.brf",
    asmfmt = "`brf` $c `,` $dest",
    mcfmt = "dest[18:3] 0000000000000000 c:16 0000 0000 00101100 @fixup(JUMP)",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct Brf {
    #[dtype(reg = Num)]
    pub c: ValueId,
    pub dest: BlockId,
    pub dest_args: Vec<ValueId>,
    pub fall: BlockId,
    pub fall_args: Vec<ValueId>,
}

/// Jumps when the lowest bit is not set, which seldom happens.
#[mlir::op(
    "jelly.guard",
    asmfmt = "`guard` $c `,` $dest",
    mcfmt = "dest[18:3] 0000000000000000 c:16 0000 0000 00101101 @fixup(JUMP)",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct Guard {
    #[dtype(reg = Num)]
    pub c: ValueId,
    pub dest: BlockId,
    pub dest_args: Vec<ValueId>,
    pub fall: BlockId,
    pub fall_args: Vec<ValueId>,
}

/// Calls an entry, which gives a number. Its registers from 0 on are, to start with, those of the caller from number `base` on.
#[mlir::op(
    "jelly.call",
    asmfmt = "`call` $ty $d `,` $entry `,` $base",
    mcfmt = "entry:16 base:16 d:16 0000 ty:4 00101110 @fixup(ENTRY)"
)]
#[derive(PartialEq)]
pub struct Call {
    pub ty: Type,
    pub entry: Name,
    pub base: u16,
    #[dtype]
    pub d: Num,
}

/// [`Call`] of one that gives a reference.
#[mlir::op(
    "jelly.callo",
    asmfmt = "`callo` $d `,` $entry `,` $base",
    mcfmt = "entry:16 base:16 d:16 0000 0000 00101111 @fixup(ENTRY)"
)]
#[derive(PartialEq)]
pub struct Callo {
    pub entry: Name,
    pub base: u16,
    #[dtype]
    pub d: Obj,
}

/// Returns a number.
#[mlir::op(
    "jelly.ret",
    asmfmt = "`ret` $ty $a",
    mcfmt = "0000000000000000 0000000000000000 a:16 0000 ty:4 00110000",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct Ret {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub a: ValueId,
}

/// Returns a reference.
#[mlir::op(
    "jelly.reto",
    asmfmt = "`reto` $a",
    mcfmt = "0000000000000000 0000000000000000 a:16 0000 0000 00110001",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct Reto {
    #[dtype(reg = Obj)]
    pub a: ValueId,
}

/// Throws an `i64`.
#[mlir::op(
    "jelly.throw",
    asmfmt = "`throw` $a",
    mcfmt = "0000000000000000 0000000000000000 a:16 0000 0000 00110010",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct Throw {
    #[dtype(reg = Num)]
    pub a: ValueId,
}

/// Ends the run.
#[mlir::op(
    "jelly.trap",
    asmfmt = "`trap`",
    mcfmt = "0000000000000000 0000000000000000 0000000000000000 0000 0000 00110011",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct Trap {}

/// Reads memory at an unsigned `i32` and an offset; traps outside.
#[mlir::op(
    "jelly.load",
    asmfmt = "`load` $ty $width $d `,` $a `,` $offset",
    mcfmt = "offset:16 a:16 d:16 width:4 ty:4 00110100"
)]
#[derive(PartialEq)]
pub struct Load {
    pub ty: Type,
    pub width: Width,
    #[dtype(reg = Num)]
    pub a: ValueId,
    pub offset: u16,
    #[dtype]
    pub d: Num,
}

/// Writes `x` there.
#[mlir::op(
    "jelly.store",
    asmfmt = "`store` $ty $width $x `,` $a `,` $offset",
    mcfmt = "offset:16 a:16 x:16 width:4 ty:4 00110101"
)]
#[derive(PartialEq)]
pub struct Store {
    pub ty: Type,
    pub width: Width,
    #[dtype(reg = Num)]
    pub x: ValueId,
    #[dtype(reg = Num)]
    pub a: ValueId,
    pub offset: u16,
}

/// A new object, whose fields are 0.
#[mlir::op(
    "jelly.new",
    asmfmt = "`new` $d `,` $record",
    mcfmt = "record:16 0000000000000000 d:16 0000 0000 00110110 @fixup(RECORD)"
)]
#[derive(PartialEq)]
pub struct New {
    pub record: Name,
    #[dtype]
    pub d: Obj,
}

/// A field of an object, which traps unless it is of that record.
#[mlir::op(
    "jelly.get",
    asmfmt = "`get` $ty $d `,` $o `,` $field",
    mcfmt = "field:16 o:16 d:16 0000 ty:4 00110111 @fixup(FIELD)"
)]
#[derive(PartialEq)]
pub struct Get {
    pub ty: Type,
    #[dtype(reg = Obj)]
    pub o: ValueId,
    pub field: Name,
    #[dtype]
    pub d: Num,
}

/// [`Get`] of a reference.
#[mlir::op(
    "jelly.geto",
    asmfmt = "`geto` $d `,` $o `,` $field",
    mcfmt = "field:16 o:16 d:16 0000 0000 00111000 @fixup(FIELD)"
)]
#[derive(PartialEq)]
pub struct Geto {
    #[dtype(reg = Obj)]
    pub o: ValueId,
    pub field: Name,
    #[dtype]
    pub d: Obj,
}

/// Sets a field to `x`.
#[mlir::op(
    "jelly.set",
    asmfmt = "`set` $ty $x `,` $o `,` $field",
    mcfmt = "field:16 o:16 x:16 0000 ty:4 00111001 @fixup(FIELD)"
)]
#[derive(PartialEq)]
pub struct Set {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub x: ValueId,
    #[dtype(reg = Obj)]
    pub o: ValueId,
    pub field: Name,
}

/// [`Set`] of a reference.
#[mlir::op(
    "jelly.seto",
    asmfmt = "`seto` $x `,` $o `,` $field",
    mcfmt = "field:16 o:16 x:16 0000 0000 00111010 @fixup(FIELD)"
)]
#[derive(PartialEq)]
pub struct Seto {
    #[dtype(reg = Obj)]
    pub x: ValueId,
    #[dtype(reg = Obj)]
    pub o: ValueId,
    pub field: Name,
}

/// The value of a global.
#[mlir::op(
    "jelly.read",
    asmfmt = "`read` $ty $d `,` $global",
    mcfmt = "global:16 0000000000000000 d:16 0000 ty:4 00111011 @fixup(GLOBAL)"
)]
#[derive(PartialEq)]
pub struct Read {
    pub ty: Type,
    pub global: Name,
    #[dtype]
    pub d: Num,
}

/// Gives a global a value.
#[mlir::op(
    "jelly.write",
    asmfmt = "`write` $ty $x `,` $global",
    mcfmt = "global:16 0000000000000000 x:16 0000 ty:4 00111100 @fixup(GLOBAL)"
)]
#[derive(PartialEq)]
pub struct Write {
    pub ty: Type,
    #[dtype(reg = Num)]
    pub x: ValueId,
    pub global: Name,
}

/// To the next block. It is in no file and no text: mliruno puts it where one block ends without going anywhere.
#[mlir::op(
    "jelly.fallthrough",
    format = "$dest (`(` $dest_args^ `:` type($dest_args) `)`)? attr-dict",
    traits(IsTerminator)
)]
#[derive(PartialEq)]
pub struct Fallthrough {
    pub dest: BlockId,
    pub dest_args: Vec<ValueId>,
}

impl AsmParse<'_> for Fallthrough {
    const MNEMONICS: &'static [&'static str] = &[];

    fn asm_parse(_: &Context, _: &mut StaticSingleAssignment<'_>, p: &mut AsmCursor<'_>) -> Result<Self, ParseError> {
        p.err("it is not written")
    }
}

impl AsmPrint for Fallthrough {
    fn asm_print(&self, _: &Context, _: &StaticSingleAssignment<'_>, _: &AsmPrinter) -> Result<String, PrintError> {
        Ok(String::new())
    }
}

impl MCParse<'_> for Fallthrough {
    const MATCH: &'static [(u64, u64)] = &[];

    fn mc_parse(_: &Context, _: &mut StaticSingleAssignment<'_>, p: &mut McCursor<'_>) -> Result<Self, ParseError> {
        p.err("it is not written")
    }
}

impl MCPrint for Fallthrough {
    fn mc_print(&self, _: &Context, _: &StaticSingleAssignment<'_>, out: &mut McOut) -> Result<(), PrintError> {
        out.falls_to(self.dest);
        Ok(())
    }
}
