//! Whether bytecode is sound, and what follows from the code of an entry: its registers, its arguments and its result.

use std::collections::BTreeSet;

use crate::bytecode::{File, Function, Module, R};
use crate::flow;
use crate::isa::{Insn, Kind};
use crate::op::{Binary, Compare, Rep, Unary};
use crate::source::Step;

/// What is wrong, and with which instruction, when it is with one.
pub(crate) type Unsound = (Option<usize>, String);

/// An entry has no more arguments.
const MAX_PARAMS: usize = 255;

impl Module {
    pub(crate) fn new(file: File) -> Result<Self, Unsound> {
        file.check_tables().map_err(|why| (None, why))?;
        let mut functions = Vec::new();
        for (e, next) in file.entries.iter().zip(file.entries.iter().skip(1).map(|e| e.start).chain([u32::try_from(file.code.len()).map_err(|e| (None, e.to_string()))?])) {
            let (start, end) = (e.start as usize, next as usize);
            let words = file.code.get(start..end).filter(|w| !w.is_empty()).ok_or_else(|| (Some(start), format!("{} has no instructions", e.name)))?;
            let code = (start..).zip(words).map(|(at, &w)| file.insn(at - start, words.len(), w).map_err(|why| (Some(at), why))).collect::<Result<Vec<_>, _>>()?;
            if code.last().is_none_or(Insn::goes_on) {
                return Err((Some(end - 1), format!("{} runs past its end", e.name)));
            }
            let bad = |h: &&crate::bytecode::Handler| h.from >= h.to || h.to as usize > code.len() || h.target as usize >= code.len();
            if e.handlers.iter().any(|h| bad(&h)) {
                return Err((Some(start), "a catch without instructions, or out of its entry".into()));
            }
            functions.push(Function { code, handlers: e.handlers.clone(), ..Function::default() });
        }
        // What one passes on depends on what the other takes, and both only grow
        loop {
            let mut changed = false;
            for (f, e) in file.entries.iter().enumerate() {
                let now = functions[f].with_types(&functions).map_err(|(pc, why)| (Some(e.start as usize + pc), why))?;
                changed |= now != functions[f];
                functions[f] = now;
            }
            if !changed {
                break;
            }
        }
        for (f, e) in functions.iter().zip(&file.entries) {
            for (pc, i) in f.code.iter().enumerate().filter(|(_, i)| i.kind == Kind::Call) {
                let g = usize::try_from(i.x).expect("an entry");
                if let Some(ty) = functions[g].result.filter(|&ty| ty != i.ty) {
                    return Err((Some(e.start as usize + pc), format!("{} gives {}, not {}", file.entries[g].name, ty.name(), i.ty.name())));
                }
            }
        }
        Ok(Self { file, functions })
    }
}

impl File {
    fn check_tables(&self) -> Result<(), String> {
        let names = self.records.iter().map(|x| (0, &x.0)).chain(self.globals.iter().map(|x| (1, &x.0))).chain(self.entries.iter().map(|e| (2, &e.name)));
        let mut all = BTreeSet::new();
        for (kind, name) in names {
            if !is_name(name) {
                return Err(format!("`{name}` is no name"));
            }
            if !all.insert((kind, name)) {
                return Err(format!("there are two {} `{name}`", ["records", "globals", "entries"][kind]));
            }
        }
        if self.globals.iter().any(|g| g.1 == Rep::Word) {
            return Err("a global is a number".into());
        }
        if self.entries.first().map_or(!self.code.is_empty(), |e| e.start != 0) || !self.entries.is_sorted_by(|a, b| a.start < b.start) {
            return Err("an instruction of no entry, or an entry without any".into());
        }
        // There is one way to write them down
        let mut named = 0;
        for w in &self.code {
            if let Some(Insn { kind: Kind::Const, ty, x, .. }) = Insn::of(*w)
                && ty != Rep::Word
            {
                if x > named {
                    return Err("the constants are not in the order of the code".into());
                }
                named = named.max(x + 1);
            }
        }
        if named != self.constants.len() as u64 || self.constants.iter().collect::<BTreeSet<_>>().len() != self.constants.len() {
            return Err("a constant nobody names, or one that is there twice".into());
        }
        Ok(())
    }

    /// The instruction at `pc` of an entry of `len` instructions.
    fn insn(&self, pc: usize, len: usize, word: u64) -> Result<Insn, String> {
        let mut i = Insn::of(word).ok_or("no instruction does that")?;
        let at = usize::try_from(i.x).map_err(|e| e.to_string())?;
        let (ty, none) = (i.ty, format!("there is none of {}", i.ty.name()));
        let fits = match i.kind {
            Kind::Binary(op) => op.takes(ty),
            Kind::AddImmediate | Kind::Try(_) => ty.is_integer(),
            Kind::Unary(op) => op.takes(ty),
            Kind::Compare(op) | Kind::Branch(op) => op.takes(ty),
            Kind::Load(bytes, signed) => ty.lies_in(bytes) && !(signed && ty.is_float()),
            Kind::Store(bytes) => ty.lies_in(bytes),
            _ => true,
        };
        if !fits {
            return Err(none);
        }
        match i.kind {
            Kind::Const if ty != Rep::Word => {
                i.x = *self.constants.get(at).ok_or("no such constant")?;
                if crate::eval::low(ty, i.x) != i.x {
                    return Err(format!("{:#x} is no {}", i.x, ty.name()));
                }
            }
            Kind::Jump | Kind::Branch(_) | Kind::If(_) | Kind::Guard | Kind::Try(_) => {
                let to = isize::try_from(pc).ok().and_then(|pc| pc.checked_add(i.r[2].cast_signed().into())).and_then(|t| usize::try_from(t).ok()).filter(|&t| t < len);
                i.x = to.ok_or("it goes out of its entry")? as u64;
            }
            Kind::Call if at >= self.entries.len() => return Err("no such entry".into()),
            Kind::New if at >= self.records.len() => return Err("no such record".into()),
            Kind::Read | Kind::Write => {
                let g = self.globals.get(at).ok_or("no such global")?;
                same_type(g.1, ty)?;
            }
            Kind::Get | Kind::Set => {
                let (k, n) = self.field(at).ok_or("no such field")?;
                same_type(self.records[k].1[n], ty)?;
                (i.x, i.n) = (k as u64, u32::try_from(n).map_err(|e| e.to_string())?);
            }
            _ => {}
        }
        Ok(i)
    }

    /// The record of a field and which one it is there, by its number among those of all records.
    pub(crate) fn field(&self, mut at: usize) -> Option<(usize, usize)> {
        for (k, (_, fields)) in self.records.iter().enumerate() {
            if at < fields.len() {
                return Some((k, at));
            }
            at -= fields.len();
        }
        None
    }
}

fn same_type(is: Rep, ty: Rep) -> Result<(), String> {
    if is == ty { Ok(()) } else { Err(format!("it is {}, not {}", is.name(), ty.name())) }
}

/// Letters, digits, `_` and `.`, not starting with a digit or a `.`.
pub(crate) fn is_name(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
}

impl Function {
    /// What the walk has to know of the instruction at `pc`; `seldom`: whether it goes seldom where it speculates that it does not.
    pub(crate) fn step(&self, pc: u32, seldom: bool) -> Step {
        let i = &self.code[pc as usize];
        let (target, seldom) = if seldom && matches!(i.kind, Kind::Guard | Kind::Try(_)) { (None, i.target()) } else { (i.target(), None) };
        let caught = self.handler(pc).filter(|_| matches!(i.kind, Kind::Call | Kind::Throw)).map(|h| h.target);
        let passed = if i.kind == Kind::Call { i.window() } else { 0..0 };
        Step {
            reads: i.reads().map(|x| x.0.into()).chain(passed).collect(),
            writes: i.writes().map(|x| x.0.into()).into_iter().collect(),
            targets: target.into_iter().collect(),
            seldom: seldom.into_iter().chain(caught).collect(),
            next: i.goes_on(),
        }
    }

    /// The same code with what follows from it, as far as `all` is known.
    fn with_types(&self, all: &[Self]) -> Result<Self, (usize, String)> {
        let mut f = Self { code: self.code.clone(), handlers: self.handlers.clone(), ..Self::default() };
        // As bits, the types each register is used as, and whether it is passed on
        let mut used: Vec<(u8, bool)> = Vec::new();
        let mut put = |pc: usize, r: usize, ty: Option<Rep>| {
            if used.len() <= r {
                used.resize(r + 1, (0, false));
            }
            let (types, passed) = &mut used[r];
            *types |= ty.map_or(0, |ty| 1 << ty as u8);
            *passed |= ty.is_none();
            if *types & WORD != 0 && (*types != WORD || *passed) { Err((pc, format!("register {r} has a number and a reference"))) } else { Ok(()) }
        };
        for h in &f.handlers {
            put(h.target as usize, h.register.into(), Some(Rep::I64))?;
        }
        for (pc, i) in f.code.iter_mut().enumerate() {
            for (r, ty) in i.reads().chain(i.writes()) {
                put(pc, r.into(), Some(ty))?;
            }
            match i.kind {
                Kind::Call => {
                    let g = &all[usize::try_from(i.x).expect("an entry")];
                    i.n = g.params.into();
                    for (r, ty) in i.window().zip(&g.registers) {
                        if r > R::MAX.into() {
                            return Err((pc, "there are not so many registers".into()));
                        }
                        put(pc, r, (*ty == Rep::Word).then_some(Rep::Word))?;
                    }
                }
                Kind::Return if f.result.is_some_and(|ty| ty != i.ty) => return Err((pc, "it returns another type elsewhere".into())),
                Kind::Return => f.result = Some(i.ty),
                _ => {}
            }
        }
        let steps: Vec<Step> = (0..).zip(&f.code).map(|(pc, _)| f.step(pc, false)).collect();
        let live = &flow::live(&steps, used.len())[0];
        let params = (0..used.len()).rev().find(|&r| live.has(r)).map_or(0, |r| r + 1);
        f.params = R::try_from(params).ok().filter(|_| params <= MAX_PARAMS).ok_or((0, format!("it takes {params} arguments")))?;
        // An argument can have more bits than anybody reads here, and then so has what is passed on
        f.registers = used.iter().enumerate().map(|(r, &(types, passed))| holds(if passed && r < params { types | 1 << Rep::I64 as u8 } else { types })).collect();
        Ok(f)
    }
}

const WORD: u8 = 1 << Rep::Word as u8;

/// The type of a register that is used as these.
fn holds(types: u8) -> Rep {
    let bit = |ty: Rep| 1u8 << ty as u8;
    let one = [Rep::Bool, Rep::I32, Rep::I64, Rep::F32, Rep::F64, Rep::Word].into_iter().find(|&ty| types == bit(ty));
    let narrow = types != 0 && types & !(bit(Rep::Bool) | bit(Rep::I32) | bit(Rep::F32)) == 0;
    one.unwrap_or(if narrow { Rep::I32 } else { Rep::I64 })
}

impl Insn {
    /// The registers a call passes on.
    pub(crate) fn window(&self) -> core::ops::Range<usize> {
        let base = usize::from(self.r[1]);
        base..base + self.n as usize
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
            Self::I32 => bytes <= 4,
            Self::I64 => true,
            Self::F32 => bytes == 4,
            Self::F64 => bytes == 8,
            _ => false,
        }
    }
}

impl Binary {
    fn takes(self, ty: Rep) -> bool {
        match self {
            Self::Add | Self::Sub | Self::Mul | Self::Div | Self::Min | Self::Max => true,
            Self::CopySign => ty.is_float(),
            _ => ty.is_integer(),
        }
    }
}

impl Unary {
    fn takes(self, ty: Rep) -> bool {
        match self {
            Self::Neg | Self::Abs => true,
            Self::Sqrt | Self::Ceil | Self::Floor | Self::Trunc | Self::Nearest => ty.is_float(),
            Self::Sext32 => ty == Rep::I64,
            _ => ty.is_integer(),
        }
    }
}

impl Compare {
    fn takes(self, ty: Rep) -> bool {
        ty.is_integer() || !matches!(self, Self::LtU | Self::LeU)
    }
}
