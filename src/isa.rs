//! What the instructions are made of, the dialect of mliruno they are, and what one means once it is read.

use mliruno::context::{Attr, AttrData, Context, Slot, Ty, TypeData};
use mliruno::format::{AsmCursor, AsmValue, Cursor, Dialect, Dialects, Fixup, FixupKind, Fixups, MCParse, McBits, OpTable, ParseError, PrintError, PropValue, Reg, Target, mlir};

use crate::bytecode::R;
use crate::instructions::{
    Abs, Add, AddTry, Addi, And, Br, Brf, Brt, Call, Callo, Clz, Cmp, Copysign, Ctz, Cvt, Cvtu, Div, Divu, Fallthrough, Get, Geto, Guard, J, Li, Load, Max, Min, Mul, MulTry, Mv, Mvo, Neg, New, Null,
    Or, Popcnt, Read, Rem, Remu, Ret, Reto, Rotl, Rotr, Round, Same, Sel, Selo, Set, Seto, Sext, Shl, Shr, Shru, Sqrt, Store, Sub, SubTry, Throw, Trap, Write, Xor,
};
use crate::op::{Binary, Compare, Convert, Overflowing, Rep, Unary};

// ---- operands ----

/// A register: `o3` is one that has a reference, `r3` one that has a number. It is the same place, so only one of them is in the code of an entry.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Register<const OBJECT: bool>(Option<R>);

pub type Num = Register<false>;
pub type Obj = Register<true>;

impl<const OBJECT: bool> Register<OBJECT> {
    const TYPE: &str = if OBJECT { "jelly.o" } else { "jelly.r" };
    const LETTER: char = if OBJECT { 'o' } else { 'r' };
}

impl<const OBJECT: bool> Reg for Register<OBJECT> {
    fn from_type(ctx: &Context, t: Ty) -> Result<Self, ()> {
        match ctx.ty_data(t) {
            TypeData::Extended { name, params } if ctx.sym_str(*name) == Self::TYPE => match params.first().map(|&n| ctx.attr_data(n)) {
                None => Ok(Self(None)),
                Some(AttrData::Int { value, .. }) => R::try_from(*value).map(|n| Self(Some(n))).map_err(|_| ()),
                _ => Err(()),
            },
            _ => Err(()),
        }
    }

    fn ty(self, ctx: &Context) -> Ty {
        let params = self.0.map(|n| ctx.attr(AttrData::Int { value: n.into(), ty: None })).into_iter().collect();
        ctx.ty(TypeData::Extended { name: ctx.sym(Self::TYPE), params })
    }

    fn asm_name(&self) -> Option<String> {
        self.0.map(|n| format!("{}{n}", Self::LETTER))
    }

    fn from_asm(s: &str) -> Option<Self> {
        s.strip_prefix(Self::LETTER)?.parse().ok().map(|n| Self(Some(n)))
    }

    fn num(&self) -> Option<u32> {
        self.0.map(u32::from)
    }

    fn with_num(self, n: u32) -> Option<Self> {
        R::try_from(n).ok().map(|n| Self(Some(n)))
    }

    fn unit(&self) -> u32 {
        self.0.map_or(u32::MAX, |n| u32::from(n) | u32::from(OBJECT) << 16)
    }

    fn def_unit(&self) -> Option<u32> {
        Some(self.unit())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, mlir::Cases)]
pub enum Type {
    #[case = "i32"]
    I32,
    #[case = "i64"]
    I64,
    #[case = "f32"]
    F32,
    #[case = "f64"]
    F64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, mlir::Cases)]
pub enum Cond {
    #[case = "eq"]
    Eq,
    #[case = "ne"]
    Ne,
    #[case = "lt"]
    Lt,
    #[case = "ltu"]
    Ltu,
    #[case = "le"]
    Le,
    #[case = "leu"]
    Leu,
}

/// So many bits, as a signed or an unsigned integer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, mlir::Cases)]
pub enum Width {
    #[case = "s8"]
    S8,
    #[case = "u8"]
    U8,
    #[case = "s16"]
    S16,
    #[case = "u16"]
    U16,
    #[case = "s32"]
    S32,
    #[case = "u32"]
    U32,
    #[case = "u64"]
    U64,
}

/// Where a float goes to be an integer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, mlir::Cases)]
pub enum Mode {
    #[case = "ceil"]
    Ceil,
    #[case = "floor"]
    Floor,
    #[case = "trunc"]
    Trunc,
    #[case = "near"]
    Near,
}

/// Each of these is a word in text and 4 bits in a file.
macro_rules! words {
    ($($t:ty)*) => {$(
        impl AsmValue for $t {
            fn asm_print(&self) -> Result<String, PrintError> {
                Ok(mliruno::format::Cases::word(*self).into())
            }

            fn asm_parse(p: &mut AsmCursor<'_>) -> Result<Self, ParseError> {
                let w = p.word()?;
                mliruno::format::Cases::from_word(w).map_or_else(|| p.err(format!("`{w}` does not belong here")), Ok)
            }
        }

        impl McBits for $t {
            const SIGNED: bool = false;

            fn to_bits(&self) -> Option<i64> {
                Some(mliruno::format::Cases::index(*self))
            }

            fn from_bits(v: i64) -> Option<Self> {
                mliruno::format::Cases::from_index(v)
            }
        }
    )*};
}

words!(Type Cond Width Mode);

/// Something of the module: its name, or how a constant is written, in text that is read, and its number in a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Name {
    Text(String),
    Number(u32),
}

impl Default for Name {
    fn default() -> Self {
        Self::Number(0)
    }
}

impl AsmValue for Name {
    fn asm_print(&self) -> Result<String, PrintError> {
        match self {
            Self::Text(s) => Ok(s.clone()),
            Self::Number(n) => Ok(format!("#{n}")),
        }
    }

    fn asm_parse(p: &mut AsmCursor<'_>) -> Result<Self, ParseError> {
        let mut text = String::from(if p.eat("-") { "-" } else { "" });
        text += p.ident()?;
        // The sign in 1e-300
        if text.ends_with('e') && text.trim_start_matches('-').starts_with(|c: char| c.is_ascii_digit()) && p.eat("-") {
            text = format!("{text}-{}", p.ident()?);
        }
        Ok(Self::Text(text))
    }
}

impl McBits for Name {
    const SIGNED: bool = false;

    fn to_bits(&self) -> Option<i64> {
        if let Self::Number(n) = self { Some((*n).into()) } else { None }
    }

    fn from_bits(v: i64) -> Option<Self> {
        u32::try_from(v).ok().map(Self::Number)
    }

    fn target(&self) -> Option<(Target, i64)> {
        if let Self::Text(s) = self { Some((Target::Symbol(s.clone()), 0)) } else { None }
    }
}

impl PropValue for Name {
    fn from_attr(ctx: &Context, a: Option<Attr>, _: &Slot) -> Result<Self, ()> {
        match a.map(|a| ctx.attr_data(a)) {
            Some(AttrData::Int { value, .. }) => u32::try_from(*value).map(Self::Number).map_err(|_| ()),
            Some(AttrData::Str { text, .. }) => Ok(Self::Text(ctx.sym_str(*text).into())),
            _ => Err(()),
        }
    }

    fn to_attr(&self, ctx: &Context, _: &Slot) -> Option<Attr> {
        Some(ctx.attr(match self {
            Self::Number(n) => AttrData::Int { value: (*n).into(), ty: None },
            Self::Text(s) => AttrData::Str { text: ctx.sym(s), ty: None },
        }))
    }

    fn parse(p: &mut Cursor<'_, '_>, _: &Slot) -> Result<Self, ParseError> {
        p.number().map(Self::Number)
    }

    fn print(&self, _: &Context, _: &Slot) -> String {
        match self {
            Self::Text(s) => s.clone(),
            Self::Number(n) => n.to_string(),
        }
    }

    fn present(&self, _: &Context, _: &Slot) -> bool {
        true
    }

    fn absent(_: &Context, _: &Slot) -> Self {
        Self::default()
    }

    fn ahead(_: &mut Cursor<'_, '_>, _: &Slot) -> bool {
        true
    }
}

/// So many instructions away, in the third place.
pub const JUMP: FixupKind = FixupKind(0);
/// What a [`Name`] is one of: in the last two places, or in the third.
pub const CONSTANT: FixupKind = FixupKind(1);
pub const ENTRY: FixupKind = FixupKind(2);
pub const RECORD: FixupKind = FixupKind(3);
pub const FIELD: FixupKind = FixupKind(4);
pub const GLOBAL: FixupKind = FixupKind(5);

struct Jumps;

impl Fixups for Jumps {
    fn apply(&self, f: &Fixup, target: i64, insn: &mut [u8]) -> Result<(), PrintError> {
        let by = i16::try_from((target - i64::try_from(f.insn).expect("an offset")) / 8).map_err(|_| PrintError::new("a jump over more than 32767 instructions"))?;
        insn[6..8].copy_from_slice(&by.to_le_bytes());
        Ok(())
    }
}

// ---- the dialect ----

pub(crate) struct Jelly(OpTable);

impl Dialect for Jelly {
    const NAMESPACE: &str = "jelly";

    fn ops(&self) -> &OpTable {
        &self.0
    }

    fn ops_mut(&mut self) -> &mut OpTable {
        &mut self.0
    }

    fn fixups(&self) -> Option<Box<dyn Fixups>> {
        Some(Box::new(Jumps))
    }
}

impl Jelly {
    /// mliruno with this dialect alone, and a context for it.
    pub(crate) fn alone() -> (Dialects, Context) {
        let mut ds = Dialects::new();
        ds.add(Self::all());
        let mut ctx = Context::new();
        ds.declare(&mut ctx);
        (ds, ctx)
    }
}

/// What an instruction does, whatever its type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Const,
    Move,
    Select,
    Binary(Binary),
    AddImmediate,
    Try(Overflowing),
    Unary(Unary),
    Convert(Convert),
    Compare(Compare),
    Same,
    Jump,
    Branch(Compare),
    If(bool),
    Guard,
    Call,
    Return,
    Throw,
    Trap,
    /// So many bytes, and whether they are sign-extended.
    Load(u8, bool),
    Store(u8),
    New,
    Get,
    Set,
    Read,
    Write,
}

pub(crate) const TYPES: [Rep; 4] = [Rep::I32, Rep::I64, Rep::F32, Rep::F64];
const CONDS: [Compare; 6] = [Compare::Eq, Compare::Ne, Compare::Lt, Compare::LtU, Compare::Le, Compare::LeU];
const WIDTHS: [(u8, bool); 7] = [(1, true), (1, false), (2, true), (2, false), (4, true), (4, false), (8, false)];
const MODES: [Unary; 4] = [Unary::Ceil, Unary::Floor, Unary::Trunc, Unary::Nearest];
const EXTENDS: [Option<Unary>; 5] = [Some(Unary::Sext8), None, Some(Unary::Sext16), None, Some(Unary::Sext32)];

/// Between these types; `None` when there is no such conversion.
fn convert(from: Rep, to: Rep, unsigned: bool) -> Option<Kind> {
    Some(Kind::Convert(match (from.is_float(), to.is_float()) {
        (true, true) if from != to && !unsigned => Convert::Float,
        (false, true) if unsigned => Convert::UintToFloat,
        (false, true) => Convert::IntToFloat,
        (true, false) if unsigned => Convert::FloatToUint,
        (true, false) => Convert::FloatToInt,
        _ => return None,
    }))
}

/// Each instruction with what it does: of its type, or of `Rep` when it has none; `$sub` is what is particular to it.
macro_rules! instructions {
    ($sub:ident, $ty:ident: $($op:ident => $kind:expr $(, $rep:expr)?;)*) => {
        impl Jelly {
            fn all() -> Self {
                let mut d = Self(OpTable::new());
                $(
                    d.register_op::<$op>();
                    d.register_asm::<$op>();
                    d.register_mc::<$op>();
                )*
                d.register_op::<Fallthrough>();
                d.register_asm::<Fallthrough>();
                d.register_mc::<Fallthrough>();
                d
            }
        }

        impl Kind {
            /// What the word does and its type.
            pub(crate) fn of(word: u64) -> Option<(Self, Rep)> {
                let ($sub, number) = (usize::try_from(word >> 12 & 15).expect("4 bits"), word & 0xFF);
                let $ty = *TYPES.get(usize::try_from(word >> 8 & 15).expect("4 bits"))?;
                $(if number == const { <$op as MCParse<'_>>::MATCH[0].1 & 0xFF } {
                    let ty = $ty;
                    $(let ty = { let _ = ty; $rep };)?
                    return Some(($kind, ty));
                })*
                None
            }
        }
    };
}

instructions! { sub, ty:
    Li => Kind::Const;
    Null => Kind::Const, Rep::Word;
    Mv => Kind::Move;
    Mvo => Kind::Move, Rep::Word;
    Sel => Kind::Select;
    Selo => Kind::Select, Rep::Word;
    Add => Kind::Binary(Binary::Add);
    Sub => Kind::Binary(Binary::Sub);
    Mul => Kind::Binary(Binary::Mul);
    Div => Kind::Binary(Binary::Div);
    Divu => Kind::Binary(Binary::DivU);
    Rem => Kind::Binary(Binary::Rem);
    Remu => Kind::Binary(Binary::RemU);
    And => Kind::Binary(Binary::And);
    Or => Kind::Binary(Binary::Or);
    Xor => Kind::Binary(Binary::Xor);
    Shl => Kind::Binary(Binary::Shl);
    Shr => Kind::Binary(Binary::Shr);
    Shru => Kind::Binary(Binary::ShrU);
    Rotl => Kind::Binary(Binary::Rotl);
    Rotr => Kind::Binary(Binary::Rotr);
    Min => Kind::Binary(Binary::Min);
    Max => Kind::Binary(Binary::Max);
    Copysign => Kind::Binary(Binary::CopySign);
    Addi => Kind::AddImmediate;
    AddTry => Kind::Try(Overflowing::Add);
    SubTry => Kind::Try(Overflowing::Sub);
    MulTry => Kind::Try(Overflowing::Mul);
    Neg => Kind::Unary(Unary::Neg);
    Abs => Kind::Unary(Unary::Abs);
    Sqrt => Kind::Unary(Unary::Sqrt);
    Round => Kind::Unary(*MODES.get(sub)?);
    Clz => Kind::Unary(Unary::Clz);
    Ctz => Kind::Unary(Unary::Ctz);
    Popcnt => Kind::Unary(Unary::Popcnt);
    Sext => Kind::Unary((*EXTENDS.get(sub)?)?);
    Cvt => convert(*TYPES.get(sub)?, ty, false)?;
    Cvtu => convert(*TYPES.get(sub)?, ty, true)?;
    Cmp => Kind::Compare(*CONDS.get(sub)?);
    Same => Kind::Same, Rep::Word;
    J => Kind::Jump;
    Br => Kind::Branch(*CONDS.get(sub)?);
    Brt => Kind::If(true), Rep::Bool;
    Brf => Kind::If(false), Rep::Bool;
    Guard => Kind::Guard, Rep::Bool;
    Call => Kind::Call;
    Callo => Kind::Call, Rep::Word;
    Ret => Kind::Return;
    Reto => Kind::Return, Rep::Word;
    Throw => Kind::Throw, Rep::I64;
    Trap => Kind::Trap;
    Load => WIDTHS.get(sub).map(|&(bytes, signed)| Kind::Load(bytes, signed))?;
    Store => WIDTHS.get(sub).filter(|w| !w.1).map(|w| Kind::Store(w.0))?;
    New => Kind::New, Rep::Word;
    Get => Kind::Get;
    Geto => Kind::Get, Rep::Word;
    Set => Kind::Set;
    Seto => Kind::Set, Rep::Word;
    Read => Kind::Read;
    Write => Kind::Write;
}

/// A word as what runs and what builds graphs have it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Insn {
    pub(crate) kind: Kind,
    pub(crate) ty: Rep,
    /// Of what is converted.
    pub(crate) from: Rep,
    /// The three places, as registers.
    pub(crate) r: [R; 3],
    /// The bits of the constant, the target, the offset, the record, the global, or the entry that is called.
    pub(crate) x: u64,
    /// The field, or how many registers a call passes on.
    pub(crate) n: u32,
}

impl Insn {
    /// Without what only the module knows.
    pub(crate) fn of(word: u64) -> Option<Self> {
        let (kind, ty) = Kind::of(word)?;
        #[expect(clippy::cast_possible_truncation, reason = "a place")]
        let r = [16, 32, 48].map(|at| (word >> at) as R);
        let x = match kind {
            Kind::Const => word >> 32,
            Kind::AddImmediate => i64::from(r[2].cast_signed()).cast_unsigned(),
            _ => r[2].into(),
        };
        let from = if let Kind::Convert(_) = kind { TYPES[usize::try_from(word >> 12 & 3).expect("2 bits")] } else { ty };
        Some(Self { kind, ty, from, r, x, n: 0 })
    }

    /// Where it may go other than to the next instruction.
    pub(crate) fn target(&self) -> Option<u32> {
        let jumps = matches!(self.kind, Kind::Jump | Kind::Branch(_) | Kind::If(_) | Kind::Guard | Kind::Try(_));
        jumps.then(|| u32::try_from(self.x).expect("a target"))
    }

    /// Whether the next instruction can come after it.
    pub(crate) fn goes_on(&self) -> bool {
        !matches!(self.kind, Kind::Jump | Kind::Return | Kind::Trap | Kind::Throw)
    }

    /// The register it writes, with the type it writes it as.
    pub(crate) fn writes(&self) -> Option<(R, Rep)> {
        let ty = match self.kind {
            Kind::Store(_) | Kind::Set | Kind::Write | Kind::Jump | Kind::Branch(_) | Kind::If(_) | Kind::Guard | Kind::Return | Kind::Trap | Kind::Throw => return None,
            Kind::Compare(_) | Kind::Same => Rep::Bool,
            _ => self.ty,
        };
        Some((self.r[0], ty))
    }

    /// The registers it reads, as what; not those a call passes on.
    pub(crate) fn reads(&self) -> impl Iterator<Item = (R, Rep)> + use<> {
        let ([d, a, b], ty) = (self.r, self.ty);
        let (n, rs) = match self.kind {
            Kind::Const | Kind::New | Kind::Read | Kind::Jump | Kind::Trap | Kind::Call => (0, [(0, ty); 3]),
            Kind::Move | Kind::Unary(_) | Kind::AddImmediate => (1, [(a, ty); 3]),
            Kind::Convert(_) => (1, [(a, self.from); 3]),
            Kind::Select => (3, [(d, ty), (a, Rep::Bool), (b, ty)]),
            Kind::Binary(_) | Kind::Compare(_) | Kind::Same => (2, [(a, ty), (b, ty), (0, ty)]),
            Kind::Try(_) | Kind::Branch(_) => (2, [(d, ty), (a, ty), (0, ty)]),
            Kind::If(_) | Kind::Guard | Kind::Return | Kind::Throw | Kind::Write => (1, [(d, ty); 3]),
            Kind::Load(..) => (1, [(a, Rep::I32); 3]),
            Kind::Store(_) => (2, [(d, ty), (a, Rep::I32), (0, ty)]),
            Kind::Get => (1, [(a, Rep::Word); 3]),
            Kind::Set => (2, [(d, ty), (a, Rep::Word), (0, ty)]),
        };
        rs.into_iter().take(n)
    }
}
