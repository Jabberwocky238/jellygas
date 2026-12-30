//! `.j8c`: bytecode as bytes.
//!
//! ```text
//! file     = "j8c\0" version:u8 memory:uint count:uint record* count:uint global* count:uint function*
//! record   = name:(uint bytes) count:uint type*
//! global   = name:(uint bytes) type
//! function = name:(uint bytes) params:uint result:type count:uint type* count:uint insn* count:uint handler*
//! handler  = from:uint to:uint target:uint register:uint
//! type     = 0 bool | 1 i32 | 2 i64 | 3 f32 | 4 f64 | 5 ref
//! insn     = number:u8 operand*           numbers and operands: `Kind`
//! operand  = register, function, offset, record, global, field:uint | target:int, from the instruction itself
//!          | constant: a byte of a bool, an int of an integer, the bytes of a float, lowest first, nothing of a ref
//!          | arguments: count:uint register*
//! uint     = LEB128, 7 bits a byte, lowest first; int = a uint of 2n, or -2n - 1 of a negative n
//! ```
//!
//! A module has exactly one such form: what differs from it, as a number with needless bytes, is no file.

use crate::bytecode::{Function, Global, Handler, Insn, Kind, Module, Operand, Record, Shape};
use crate::check::Unsound;
use crate::op::Rep;

const MAGIC: &[u8; 4] = b"j8c\0";
const VERSION: u8 = 1;
const TYPES: [Rep; 6] = [Rep::Bool, Rep::I32, Rep::I64, Rep::F32, Rep::F64, Rep::Word];

/// Why bytes are no `.j8c`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BadFile {
    /// They do not start as one.
    NotOne,
    /// It is of another version.
    Version(u8),
    /// At this byte: it ends, or has something there is not.
    Malformed(usize),
    /// Something is not written the one way it can be, or something follows the module.
    NotCanonical,
    Unsound(Unsound),
}

impl core::fmt::Display for BadFile {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::NotOne => f.write_str("not a j8c file"),
            Self::Version(v) => write!(f, "version {v}, not {VERSION}"),
            Self::Malformed(at) => write!(f, "malformed at byte {at}"),
            Self::NotCanonical => f.write_str("not in its one form"),
            Self::Unsound(e) => e.fmt(f),
        }
    }
}

impl core::error::Error for BadFile {}

impl Module {
    /// The `.j8c` of a sound module.
    pub fn encode(&self) -> Result<Vec<u8>, Unsound> {
        self.check()?;
        Ok(self.write())
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, BadFile> {
        let Some((magic, rest)) = bytes.split_first_chunk() else { return Err(BadFile::NotOne) };
        if magic != MAGIC {
            return Err(BadFile::NotOne);
        }
        match rest.first() {
            Some(&VERSION) => {}
            Some(&v) => return Err(BadFile::Version(v)),
            None => return Err(BadFile::Malformed(bytes.len())),
        }
        let mut r = Reader { bytes, at: MAGIC.len() + 1 };
        let module = r.module().ok_or(BadFile::Malformed(r.at))?;
        module.check().map_err(BadFile::Unsound)?;
        if module.write() == bytes { Ok(module) } else { Err(BadFile::NotCanonical) }
    }

    fn write(&self) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        out.push(VERSION);
        uint(&mut out, self.memory.into());
        uint(&mut out, self.records.len() as u64);
        for k in &self.records {
            name(&mut out, &k.name);
            types(&mut out, &k.fields);
        }
        uint(&mut out, self.globals.len() as u64);
        for g in &self.globals {
            name(&mut out, &g.name);
            out.push(type_number(g.ty));
        }
        uint(&mut out, self.functions.len() as u64);
        for f in &self.functions {
            name(&mut out, &f.name);
            uint(&mut out, f.params.into());
            out.push(type_number(f.result));
            types(&mut out, &f.registers);
            uint(&mut out, f.code.len() as u64);
            for (pc, i) in (0..).zip(&f.code) {
                insn(&mut out, f, pc, i);
            }
            uint(&mut out, f.handlers.len() as u64);
            for h in &f.handlers {
                for n in [h.from, h.to, h.target, h.register.into()] {
                    uint(&mut out, n.into());
                }
            }
        }
        out
    }
}

fn type_number(ty: Rep) -> u8 {
    (0..).zip(TYPES).find(|x| x.1 == ty).map_or(u8::MAX, |x| x.0)
}

#[expect(clippy::cast_possible_truncation, reason = "the low bits are what is wanted")]
fn uint(out: &mut Vec<u8>, mut n: u64) {
    while n >= 0x80 {
        out.push(n as u8 | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

fn name(out: &mut Vec<u8>, name: &str) {
    uint(out, name.len() as u64);
    out.extend(name.as_bytes());
}

fn types(out: &mut Vec<u8>, types: &[Rep]) {
    uint(out, types.len() as u64);
    out.extend(types.iter().map(|&t| type_number(t)));
}

fn int(out: &mut Vec<u8>, n: i64) {
    uint(out, (n << 1 ^ n >> 63).cast_unsigned());
}

#[expect(clippy::cast_possible_truncation, reason = "a constant's high bits are 0")]
fn insn(out: &mut Vec<u8>, f: &Function, pc: i64, i: &Insn) {
    let (kind, operands) = i.parts();
    out.push(kind.code());
    let mut ty = Rep::None;
    for (shape, x) in kind.shape().iter().zip(operands) {
        match x {
            Operand::Register(r) => {
                ty = f.registers[usize::from(r)];
                uint(out, r.into());
            }
            Operand::Constant(x) => match ty {
                Rep::Word => {}
                Rep::Bool => out.push(x as u8),
                Rep::I32 => int(out, (x as u32).cast_signed().into()),
                Rep::F32 => out.extend((x as u32).to_le_bytes()),
                Rep::F64 => out.extend(x.to_le_bytes()),
                _ => int(out, x.cast_signed()),
            },
            Operand::Number(n) if *shape == Shape::Target => int(out, i64::from(n) - pc),
            Operand::Number(n) => uint(out, n.into()),
            Operand::Arguments(rs) => {
                uint(out, rs.len() as u64);
                for r in rs {
                    uint(out, r.into());
                }
            }
        }
    }
}

struct Reader<'b> {
    bytes: &'b [u8],
    at: usize,
}

impl Reader<'_> {
    fn take(&mut self, n: usize) -> Option<&[u8]> {
        let bytes = self.bytes.get(self.at..self.at.checked_add(n)?)?;
        self.at += n;
        Some(bytes)
    }

    fn byte(&mut self) -> Option<u8> {
        self.take(1).map(|b| b[0])
    }

    fn uint(&mut self) -> Option<u64> {
        let mut n = 0;
        for shift in (0..64).step_by(7) {
            let b = u64::from(self.byte()?);
            // Of the tenth byte there is room for one bit
            if shift == 63 && b > 1 {
                return None;
            }
            n |= (b & 0x7F) << shift;
            if b < 0x80 {
                return Some(n);
            }
        }
        None
    }

    fn int(&mut self) -> Option<i64> {
        let n = self.uint()?;
        Some((n >> 1).cast_signed() ^ -(n & 1).cast_signed())
    }

    fn small<T: TryFrom<u64>>(&mut self) -> Option<T> {
        self.uint()?.try_into().ok()
    }

    /// So many of something, each of a byte at least: no more than are there are made room for.
    fn many<T>(&mut self, mut one: impl FnMut(&mut Self, u32) -> Option<T>) -> Option<Vec<T>> {
        let n: u32 = self.small()?;
        if n as usize > self.bytes.len() - self.at {
            return None;
        }
        (0..n).map(|i| one(self, i)).collect()
    }

    fn ty(&mut self) -> Option<Rep> {
        self.byte().and_then(|b| TYPES.get(usize::from(b)).copied())
    }

    fn module(&mut self) -> Option<Module> {
        Some(Module {
            memory: self.small()?,
            records: self.many(|r, _| Some(Record { name: r.name()?, fields: r.many(|r, _| r.ty())? }))?,
            globals: self.many(|r, _| Some(Global { name: r.name()?, ty: r.ty()? }))?,
            functions: self.many(|r, _| r.function())?,
        })
    }

    fn name(&mut self) -> Option<String> {
        let n = self.small()?;
        core::str::from_utf8(self.take(n)?).ok().map(Into::into)
    }

    fn function(&mut self) -> Option<Function> {
        let name = self.name()?;
        let (params, result) = (self.small()?, self.ty()?);
        let registers = self.many(|r, _| r.ty())?;
        let code = self.many(|r, pc| r.insn(&registers, pc))?;
        let handlers = self.many(|r, _| Some(Handler { from: r.small()?, to: r.small()?, target: r.small()?, register: r.small()? }))?;
        Some(Function { name, registers, params, result, code, handlers })
    }

    fn insn(&mut self, registers: &[Rep], pc: u32) -> Option<Insn> {
        let kind = Kind::from_code(self.byte()?)?;
        let mut ty = Rep::None;
        let mut operands = Vec::with_capacity(4);
        for shape in kind.shape() {
            operands.push(match shape {
                Shape::Register => {
                    let r = self.small()?;
                    ty = *registers.get(usize::from(r))?;
                    Operand::Register(r)
                }
                Shape::Constant => Operand::Constant(match ty {
                    Rep::Word => 0,
                    Rep::Bool => self.byte()?.into(),
                    Rep::I32 => u64::from(i32::try_from(self.int()?).ok()?.cast_unsigned()),
                    Rep::F32 => u32::from_le_bytes(self.take(4)?.try_into().ok()?).into(),
                    Rep::F64 => u64::from_le_bytes(self.take(8)?.try_into().ok()?),
                    _ => self.int()?.cast_unsigned(),
                }),
                Shape::Target => Operand::Number(u32::try_from(self.int()?.checked_add(pc.into())?).ok()?),
                Shape::Offset | Shape::Function | Shape::Record | Shape::Global | Shape::Field => Operand::Number(self.small()?),
                Shape::Arguments => Operand::Arguments(self.many(|r, _| r.small())?),
            });
        }
        Insn::new(kind, operands)
    }
}
