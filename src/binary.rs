//! `.j8c`: bytecode as a file.
//!
//! `j8c`, 0, the version, then the parts of the module in the order of `File`, the code last: words of 8 bytes, the low byte first. A number is in groups of 7
//! bits, the low ones first, each but the last with its high bit set, in as few bytes as it takes; a list or a name is its length and what is in it. A
//! module has one file, and nothing else is taken for one.

use mliruno::context::{ControlFlowGraph, StaticSingleAssignment};

use crate::bytecode::{Entry, File, Handler, Module};
use crate::isa::Jelly;
use crate::op::Rep;

const MAGIC: [u8; 4] = *b"j8c\0";
const VERSION: u8 = 2;

/// Why bytes are no `.j8c`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BadFile {
    /// It does not start as one.
    NotOne,
    /// Of another version.
    Version(u8),
    /// It ends early, goes on too long, or something is not written the way it is.
    Malformed,
    /// The code is wrong.
    Unsound(String),
}

impl core::fmt::Display for BadFile {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::NotOne => f.write_str("not a .j8c"),
            Self::Version(v) => write!(f, "version {v}, not {VERSION}"),
            Self::Malformed => f.write_str("malformed"),
            Self::Unsound(why) => f.write_str(why),
        }
    }
}

impl core::error::Error for BadFile {}

/// Something that is in a file.
trait Part: Sized {
    fn put(&self, out: &mut Vec<u8>);

    /// Takes it from the front.
    fn take(from: &mut &[u8]) -> Option<Self>;
}

impl Part for u8 {
    fn put(&self, out: &mut Vec<u8>) {
        out.push(*self);
    }

    fn take(from: &mut &[u8]) -> Option<Self> {
        from.split_off_first().copied()
    }
}

impl Part for u32 {
    fn put(&self, out: &mut Vec<u8>) {
        let mut x = *self;
        while x > 0x7F {
            out.push(x.to_le_bytes()[0] | 0x80);
            x >>= 7;
        }
        out.push(x.to_le_bytes()[0]);
    }

    fn take(from: &mut &[u8]) -> Option<Self> {
        let mut x = 0;
        for shift in (0..35).step_by(7) {
            let b = u8::take(from)?;
            x |= u64::from(b & 0x7F) << shift;
            if b < 0x80 {
                return Self::try_from(x).ok().filter(|_| b != 0 || shift == 0);
            }
        }
        None
    }
}

impl Part for u16 {
    fn put(&self, out: &mut Vec<u8>) {
        u32::from(*self).put(out);
    }

    fn take(from: &mut &[u8]) -> Option<Self> {
        u32::take(from)?.try_into().ok()
    }
}

impl Part for u64 {
    fn put(&self, out: &mut Vec<u8>) {
        out.extend(self.to_le_bytes());
    }

    fn take(from: &mut &[u8]) -> Option<Self> {
        from.split_off(..8)?.try_into().ok().map(Self::from_le_bytes)
    }
}

impl Part for Rep {
    fn put(&self, out: &mut Vec<u8>) {
        (0..).zip(Self::ALL).filter(|(_, t)| t == self).for_each(|(n, _): (u8, _)| out.push(n));
    }

    fn take(from: &mut &[u8]) -> Option<Self> {
        Self::ALL.get(usize::from(u8::take(from)?)).copied()
    }
}

impl Rep {
    /// What a field can be; the place is its number in a file.
    pub(crate) const ALL: [Self; 5] = [Self::I32, Self::I64, Self::F32, Self::F64, Self::Word];
}

impl<T: Part> Part for Vec<T> {
    fn put(&self, out: &mut Vec<u8>) {
        u32::try_from(self.len()).expect("fewer than 2^32 of anything").put(out);
        for x in self {
            x.put(out);
        }
    }

    fn take(from: &mut &[u8]) -> Option<Self> {
        (0..u32::take(from)?).map(|_| T::take(from)).collect()
    }
}

impl Part for String {
    fn put(&self, out: &mut Vec<u8>) {
        self.as_bytes().to_vec().put(out);
    }

    fn take(from: &mut &[u8]) -> Option<Self> {
        Self::from_utf8(Vec::take(from)?).ok()
    }
}

impl<A: Part, B: Part> Part for (A, B) {
    fn put(&self, out: &mut Vec<u8>) {
        self.0.put(out);
        self.1.put(out);
    }

    fn take(from: &mut &[u8]) -> Option<Self> {
        Some((A::take(from)?, B::take(from)?))
    }
}

/// The parts of a struct, one after the other.
macro_rules! parts {
    ($($t:ident { $($field:ident)* })*) => {$(
        impl Part for $t {
            fn put(&self, out: &mut Vec<u8>) {
                $(self.$field.put(out);)*
            }

            fn take(from: &mut &[u8]) -> Option<Self> {
                Some(Self { $($field: Part::take(from)?),* })
            }
        }
    )*};
}

parts! {
    File { memory records globals entries constants code }
    Entry { name start handlers }
    Handler { from to target register }
}

impl Module {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = [&MAGIC[..], &[VERSION]].concat();
        self.file.put(&mut out);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, BadFile> {
        let (&version, mut rest) = bytes.strip_prefix(&MAGIC).and_then(<[u8]>::split_first).ok_or(BadFile::NotOne)?;
        if version != VERSION {
            return Err(BadFile::Version(version));
        }
        let file = File::take(&mut rest).filter(|_| rest.is_empty()).ok_or(BadFile::Malformed)?;
        let module = Self::new(file).map_err(|(at, why)| BadFile::Unsound(at.map_or(why.clone(), |at| format!("instruction {at}: {why}"))))?;
        module.file.words(|_, _| ()).map_err(BadFile::Unsound)?;
        Ok(module)
    }
}

impl File {
    /// Has mliruno read the code, which refuses what is no instruction, and shows it as text.
    pub(crate) fn words<T>(&self, mut show: impl FnMut(usize, &str) -> T) -> Result<Vec<T>, String> {
        let (dialects, ctx) = Jelly::alone();
        let mut cfg = ControlFlowGraph::new(&ctx);
        let mut ssa = StaticSingleAssignment::new(&mut cfg);
        let region = ssa.create_region();
        let bytes: Vec<u8> = self.code.iter().flat_map(|w| w.to_le_bytes()).collect();
        dialects.parse_mc("jelly", &ctx, &mut ssa, region, &bytes).map_err(|e| format!("instruction {}: {e}", e.offset() / 8))?;
        let text = dialects.print_asm(&ctx, &ssa, region).map_err(|e| e.to_string())?;
        Ok(text.lines().filter(|l| !l.ends_with(':')).enumerate().map(|(at, line)| show(at, line)).collect())
    }
}
