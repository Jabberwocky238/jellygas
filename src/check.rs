//! Whether bytecode is sound: what passes runs without looking at types or bounds of the code again.

use std::collections::BTreeSet;

use crate::bytecode::{Function, Handler, Insn, Module, R};
use crate::op::{Binary, Compare, Convert, Rep, Unary};

/// What is wrong with a module, and where.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unsound {
    pub function: String,
    /// The instruction; `None` when it is the function itself.
    pub pc: Option<u32>,
    pub why: String,
}

impl core::fmt::Display for Unsound {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}", self.function)?;
        if let Some(pc) = self.pc {
            write!(f, " at {pc}")?;
        }
        write!(f, ": {}", self.why)
    }
}

impl core::error::Error for Unsound {}

impl Module {
    pub fn check(&self) -> Result<(), Unsound> {
        let mut names = BTreeSet::new();
        for k in &self.records {
            let why = if !names.insert(&k.name) {
                "there are two records of that name"
            } else if k.fields.contains(&Rep::None) {
                "a field without a type"
            } else {
                continue;
            };
            return Err(Unsound { function: k.name.clone(), pc: None, why: why.into() });
        }
        names.clear();
        for g in &self.globals {
            let why = if !names.insert(&g.name) {
                "there are two globals of that name"
            } else if matches!(g.ty, Rep::None | Rep::Word) {
                "a global is a number or a bool"
            } else {
                continue;
            };
            return Err(Unsound { function: g.name.clone(), pc: None, why: why.into() });
        }
        names.clear();
        for f in &self.functions {
            let bad = |pc, why: String| Unsound { function: f.name.clone(), pc, why };
            if !names.insert(&f.name) {
                return Err(bad(None, "there are two of that name".into()));
            }
            f.check_header().map_err(|why| bad(None, why))?;
            for (pc, i) in (0..).zip(&f.code) {
                self.check_insn(f, i).map_err(|why| bad(Some(pc), why))?;
            }
        }
        Ok(())
    }

    fn record(&self, k: u32) -> Result<&[Rep], String> {
        self.records.get(k as usize).map(|k| &k.fields[..]).ok_or_else(|| format!("there is no record {k}"))
    }

    fn check_insn(&self, f: &Function, i: &Insn) -> Result<(), String> {
        if let Some(r) = i.registers().find(|r| usize::from(*r) >= f.registers.len()) {
            return Err(format!("there is no r{r}"));
        }
        if i.target().is_some_and(|t| t as usize >= f.code.len()) {
            return Err("it goes past the end".into());
        }
        let ty = |r: R| f.registers[usize::from(r)];
        let is = |r: R, want: Rep| if ty(r) == want { Ok(()) } else { Err(format!("r{r} is {}, not {}", ty(r).name(), want.name())) };
        let fits = |yes: bool, r: R| if yes { Ok(()) } else { Err(format!("there is none of {}", ty(r).name())) };
        match *i {
            Insn::Const(d, x) => {
                let high = match ty(d) {
                    Rep::Bool => x >> 1,
                    Rep::I32 | Rep::F32 => x >> 32,
                    // There is only the reference to nothing
                    Rep::Word => x,
                    _ => 0,
                };
                if high == 0 { Ok(()) } else { Err(format!("{x:#x} is no {}", ty(d).name())) }
            }
            Insn::Move(d, a) => is(a, ty(d)),
            Insn::Select(d, c, a, b) => is(c, Rep::Bool).and(is(a, ty(d))).and(is(b, ty(d))),
            Insn::Binary(op, d, a, b) => fits(op.takes(ty(d)), d).and(is(a, ty(d))).and(is(b, ty(d))),
            Insn::Try(_, d, a, b, _) => fits(ty(d).is_integer(), d).and(is(a, ty(d))).and(is(b, ty(d))),
            Insn::Unary(op, d, a) => fits(op.takes(ty(d)), d).and(is(a, ty(d))),
            Insn::Compare(op, d, a, b) => fits(op.takes(ty(a)), a).and(is(d, Rep::Bool)).and(is(b, ty(a))),
            Insn::Convert(op, d, a) if op.takes(ty(a), ty(d)) => Ok(()),
            Insn::Convert(_, d, a) => Err(format!("there is none of {} to {}", ty(a).name(), ty(d).name())),
            Insn::Load(bytes, _, x, a, _) | Insn::Store(bytes, x, a, _) => is(a, Rep::I32).and(fits(ty(x).lies_in(bytes), x)),
            Insn::Jump(_) | Insn::Trap => Ok(()),
            Insn::If(_, c, _) | Insn::Guard(c, _) => is(c, Rep::Bool),
            Insn::Call(d, g, ref args) => {
                let g = self.functions.get(g as usize).ok_or_else(|| format!("there is no function {g}"))?;
                if args.len() != usize::from(g.params) {
                    return Err(format!("{} takes {} arguments, not {}", g.name, g.params, args.len()));
                }
                is(d, g.result)?;
                args.iter().zip(&g.registers).try_for_each(|(&a, &want)| is(a, want))
            }
            Insn::Return(a) => is(a, f.result),
            Insn::Throw(a) => is(a, Rep::I64),
            Insn::Read(x, g) | Insn::Write(x, g) => is(x, self.globals.get(g as usize).ok_or_else(|| format!("there is no global {g}"))?.ty),
            Insn::New(d, k) => self.record(k).and(is(d, Rep::Word)),
            Insn::Get(x, o, k, i) | Insn::Set(x, o, k, i) => {
                let fields = self.record(k)?;
                let ty = fields.get(i as usize).ok_or_else(|| format!("there is no field {i}"))?;
                is(o, Rep::Word).and(is(x, *ty))
            }
        }
    }
}

impl Function {
    /// More parameters are an error.
    pub const MAX_PARAMS: u16 = 255;

    fn check_header(&self) -> Result<(), String> {
        let known = |r: &Rep| *r != Rep::None;
        if !self.registers.iter().chain([&self.result]).all(known) {
            return Err("a register or the result has no type of the bytecode".into());
        }
        if usize::from(self.params) > self.registers.len() || self.params > Self::MAX_PARAMS || self.registers.len() > usize::from(R::MAX) {
            return Err("too many parameters or registers".into());
        }
        if u32::try_from(self.code.len()).is_err() || self.code.last().is_none_or(Insn::goes_on) {
            return Err("it runs past its end".into());
        }
        let end = self.code.len();
        let bad = |h: &Handler| h.from >= h.to || h.to as usize > end || h.target as usize >= end || self.registers.get(usize::from(h.register)) != Some(&Rep::I64);
        if self.handlers.iter().any(bad) {
            return Err("a catch without instructions, or without an i64 for what is thrown".into());
        }
        Ok(())
    }
}

impl Rep {
    /// Its name in bytecode.
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Bool => "bool",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::F32 => "f32",
            Self::F64 => "f64",
            Self::Word => "ref",
        }
    }

    pub(crate) fn is_integer(self) -> bool {
        matches!(self, Self::I32 | Self::I64)
    }

    pub(crate) fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    /// Whether a value of it can be so many bytes in memory.
    fn lies_in(self, bytes: u8) -> bool {
        match self {
            Self::Bool => bytes == 1,
            Self::I32 => bytes <= 4,
            Self::I64 => bytes <= 8,
            Self::F32 => bytes == 4,
            Self::F64 => bytes == 8,
            Self::None | Self::Word => false,
        }
    }
}

impl Binary {
    fn takes(self, ty: Rep) -> bool {
        match self {
            Self::Add | Self::Sub | Self::Mul | Self::Div | Self::Min | Self::Max => ty.is_integer() || ty.is_float(),
            Self::CopySign => ty.is_float(),
            _ => ty.is_integer(),
        }
    }
}

impl Unary {
    fn takes(self, ty: Rep) -> bool {
        match self {
            Self::Neg | Self::Abs => ty.is_integer() || ty.is_float(),
            Self::Sqrt | Self::Ceil | Self::Floor | Self::Trunc | Self::Nearest => ty.is_float(),
            Self::Sext32 => ty == Rep::I64,
            _ => ty.is_integer(),
        }
    }
}

impl Compare {
    fn takes(self, ty: Rep) -> bool {
        ty.is_integer() || matches!(self, Self::Eq | Self::Ne) || ty.is_float() && matches!(self, Self::Lt | Self::Le)
    }
}

impl Convert {
    fn takes(self, from: Rep, to: Rep) -> bool {
        match self {
            Self::Bits => from != to && from != Rep::Word && to != Rep::Word,
            Self::Sext => (from, to) == (Rep::I32, Rep::I64),
            Self::IntToFloat | Self::UintToFloat => from.is_integer() && to.is_float(),
            Self::FloatToInt | Self::FloatToUint => from.is_float() && to.is_integer(),
            Self::Float => from.is_float() && to.is_float() && from != to,
        }
    }
}
