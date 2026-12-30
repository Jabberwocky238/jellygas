//! `.j8s`: bytecode as text.
//!
//! ```text
//! memory 65536                      // bytes; none when it is left out
//! record point i64, ref             // what an object of it has: point.0 and point.1
//! global limit i64                  // a variable all code can reach
//!
//! sum:                              // an entry: it takes r0, which it reads before anything is written there
//!   li i64 r1, 0
//!   catch .loop, .done, .late, r4   // what is thrown from `.loop` up to `.done` goes on at `.late`, in r4
//! .loop:                            // a label that starts with a point belongs to the entry it is in
//!   br le i32 r0, r2, .done
//!   ...
//!   j .loop
//! .done:
//!   ret i64 r1
//! ```
//!
//! The instructions are those of `instructions.rs`, which say themselves how they are written. A constant is written as its type is: `-5` or `0xff`, `0.1`,
//! `inf`, `nan`, or the bits of another NaN: `nan.0x7ff8000000000001`.

use core::fmt::Write;
use std::collections::BTreeMap;

use mliruno::context::{ControlFlowGraph, StaticSingleAssignment};
use mliruno::format::{Fixup, FixupKind, Target};

use crate::bytecode::{Entry, File, Handler, Module, R};
use crate::isa::{CONSTANT, ENTRY, FIELD, GLOBAL, Insn, Jelly, Kind, RECORD};
use crate::op::Rep;

/// Why text is no `.j8s`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BadText {
    /// From 1; 0 when it is of no line in particular.
    pub line: usize,
    pub why: String,
}

impl core::fmt::Display for BadText {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "line {}: {}", self.line, self.why)
    }
}

impl core::error::Error for BadText {}

const NAN32: u32 = f32::NAN.to_bits();
const NAN64: u64 = f64::NAN.to_bits();

// ---- to text ----

impl core::fmt::Display for Module {
    /// The `.j8s` of the module.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let file = &self.file;
        if file.memory != 0 {
            writeln!(f, "memory {}", file.memory)?;
        }
        for (name, fields) in &file.records {
            writeln!(f, "record {name} {}", fields.iter().map(|t| t.name()).collect::<Vec<_>>().join(", "))?;
        }
        for (name, ty) in &file.globals {
            writeln!(f, "global {name} {}", ty.name())?;
        }
        let mut words = file.words(|at, line| self.line(at, line)).map_err(|_| core::fmt::Error)?.into_iter();
        for (e, function) in file.entries.iter().zip(&self.functions) {
            writeln!(f, "\n{}:", e.name)?;
            for h in &e.handlers {
                writeln!(f, "  catch .L{}, .L{}, .L{}, r{}", h.from, h.to, h.target, h.register)?;
            }
            let caught = e.handlers.iter().flat_map(|h| [h.from, h.to, h.target]);
            let labels: Vec<u32> = function.code.iter().filter_map(Insn::target).chain(caught).collect();
            for (pc, line) in (0..).zip(words.by_ref().take(function.code.len())) {
                if labels.contains(&pc) {
                    writeln!(f, ".L{pc}:")?;
                }
                writeln!(f, "  {line}")?;
            }
            // A catch may go up to the end
            if labels.iter().any(|&t| t as usize == function.code.len()) {
                writeln!(f, ".L{}:", function.code.len())?;
            }
        }
        Ok(())
    }
}

impl Module {
    /// The instruction `at`, which mliruno wrote without knowing any name.
    fn line(&self, at: usize, line: &str) -> String {
        let f = self.file.entries.partition_point(|e| e.start as usize <= at) - 1;
        let i = &self.functions[f].code[at - self.file.entries[f].start as usize];
        if let (Some(to), Some((start, _))) = (i.target(), line.split_once(".LBB")) {
            return format!("{start}.L{to}");
        }
        let Some((start, rest)) = line.split_once('#') else { return line.into() };
        let end = rest.trim_start_matches(|c: char| c.is_ascii_digit());
        let x = usize::try_from(i.x).unwrap_or(usize::MAX);
        let name = match i.kind {
            Kind::Const => constant(i.ty, i.x),
            Kind::Call => self.file.entries[x].name.clone(),
            Kind::New => self.file.records[x].0.clone(),
            Kind::Read | Kind::Write => self.file.globals[x].0.clone(),
            _ => format!("{}.{}", self.file.records[x].0, i.n),
        };
        format!("{start}{name}{end}")
    }
}

/// The bits `x` as a value of a type.
#[expect(clippy::cast_possible_truncation, reason = "the high bits are 0")]
pub(crate) fn constant(ty: Rep, x: u64) -> String {
    let nan = |canonical| if canonical { "nan".into() } else { format!("nan.{x:#x}") };
    match ty {
        Rep::Word => "null".into(),
        Rep::Bool | Rep::I32 => (x as u32).cast_signed().to_string(),
        Rep::F32 if f32::from_bits(x as u32).is_nan() => nan(x as u32 == NAN32),
        Rep::F32 => format!("{:?}", f32::from_bits(x as u32)),
        Rep::F64 if f64::from_bits(x).is_nan() => nan(x == NAN64),
        Rep::F64 => format!("{:?}", f64::from_bits(x)),
        _ => x.cast_signed().to_string(),
    }
}

// ---- from text ----

impl Rep {
    /// The bits of the value `text` is, as a `.j8s` writes it.
    pub fn parse(self, text: &str) -> Option<u64> {
        fn integer(text: &str, bits: u32) -> Option<u64> {
            let (negative, digits) = text.strip_prefix('-').map_or((false, text), |t| (true, t));
            let n = if let Some(hex) = digits.strip_prefix("0x") { u64::from_str_radix(hex, 16).ok()? } else { digits.parse().ok()? };
            let mask = u64::MAX >> (64 - bits);
            let fits = if negative { n <= 1 << (bits - 1) } else { n <= mask };
            fits.then(|| if negative { n.wrapping_neg() & mask } else { n })
        }
        if let Some(bits) = text.strip_prefix("nan.") {
            let x = integer(bits, if self == Self::F32 { 32 } else { 64 })?;
            // It is written so only if there is no shorter way
            return (self.is_float() && constant(self, x) == text).then_some(x);
        }
        let number = |inf_or_nan: bool| inf_or_nan || text.trim_start_matches('-').starts_with(|c: char| c.is_ascii_digit());
        match self {
            Self::Word => (text == "null").then_some(0),
            Self::Bool => integer(text, 1),
            Self::I32 => integer(text, 32),
            Self::I64 => integer(text, 64),
            Self::F32 | Self::F64 if text == "nan" => Some(if self == Self::F32 { NAN32.into() } else { NAN64 }),
            Self::F32 if number(matches!(text, "inf" | "-inf")) => text.parse().ok().map(|x: f32| x.to_bits().into()),
            Self::F64 if number(matches!(text, "inf" | "-inf")) => text.parse().ok().map(f64::to_bits),
            _ => None,
        }
    }
}

/// Text on its way to a module: the tables are read, the instructions are for mliruno.
#[derive(Default)]
struct Reader {
    file: File,
    /// A line for each line of the text, with full names of labels.
    code: String,
    /// The line of each instruction, from 0.
    lines: Vec<usize>,
    /// The instruction after each, by its full name.
    labels: BTreeMap<String, u32>,
    /// Each with its line and its entry.
    catches: Vec<(usize, usize, Vec<String>)>,
}

/// The words, and by instruction the names in them.
type Assembled = (Vec<u64>, Vec<(usize, FixupKind, String)>);

impl Reader {
    /// The full names of the labels in a line.
    fn full(&self, line: &str) -> String {
        let mut full = String::new();
        let mut before = ' ';
        for c in line.chars() {
            if c == '.' && !(before.is_ascii_alphanumeric() || before == '_' || before == '.') {
                full += self.file.entries.last().map_or("", |e| &e.name);
            }
            full.push(c);
            before = c;
        }
        full
    }

    fn line(&mut self, number: usize, line: &str) -> Result<(), String> {
        let mut line = line.split("//").next().unwrap_or("").trim();
        while let Some((label, rest)) = line.split_once(':') {
            let at = u32::try_from(self.lines.len()).map_err(|e| e.to_string())?;
            if !label.starts_with('.') {
                self.file.entries.push(Entry { name: label.into(), start: at, handlers: Vec::new() });
            }
            let label = self.full(label);
            write!(self.code, "{label}:").map_err(|e| e.to_string())?;
            if self.labels.insert(label.clone(), at).is_some() {
                return Err(format!("there are two labels `{label}`"));
            }
            line = rest.trim_start();
        }
        let words: Vec<&str> = line.split([' ', '\t', ',']).filter(|w| !w.is_empty()).collect();
        let types = |words: &[&str]| words.iter().map(|w| Rep::ALL.into_iter().find(|t| t.name() == *w).ok_or_else(|| format!("`{w}` is no type"))).collect::<Result<Vec<_>, _>>();
        match words[..] {
            [] => {}
            ["memory", n] => self.file.memory = n.parse().map_err(|_| format!("`{n}` is no number of bytes"))?,
            ["record", name, ref fields @ ..] => self.file.records.push((name.into(), types(fields)?)),
            ["global", name, ty] => self.file.globals.push((name.into(), types(&[ty])?[0])),
            ["catch", _, _, _, _] if !self.file.entries.is_empty() => {
                self.catches.push((number, self.file.entries.len() - 1, words[1..].iter().map(|w| self.full(w)).collect()));
            }
            ["memory" | "global" | "catch", ..] => return Err(format!("a `{}` is not written so", words[0])),
            _ => {
                self.code += &self.full(line);
                self.lines.push(number);
            }
        }
        Ok(())
    }

    fn handler(&self, entry: usize, words: &[String]) -> Result<Handler, String> {
        let label = |i: usize| self.labels.get(&words[i]).and_then(|at| at.checked_sub(self.file.entries[entry].start)).ok_or_else(|| format!("there is no label `{}` here", words[i]));
        let register = words[3].strip_prefix('r').and_then(|n| n.parse::<R>().ok()).ok_or_else(|| format!("`{}` is no register for a number", words[3]))?;
        Ok(Handler { from: label(0)?, to: label(1)?, target: label(2)?, register })
    }

    /// The code as mliruno has it, with nothing yet where a name is.
    fn assemble(&self) -> Result<Assembled, BadText> {
        let (dialects, ctx) = Jelly::alone();
        let mut cfg = ControlFlowGraph::new(&ctx);
        let mut ssa = StaticSingleAssignment::new(&mut cfg);
        let region = ssa.create_region();
        dialects.parse_asm("jelly", &ctx, &mut ssa, region, &self.code).map_err(|e| BadText { line: self.code[..e.offset()].matches('\n').count() + 1, why: e.to_string() })?;
        let (bytes, names) = dialects.print_mc(&ctx, &ssa, region, 0, 0).map_err(|e| BadText { line: 0, why: e.to_string() })?.into_parts();
        let words = bytes.as_chunks().0.iter().map(|w| u64::from_le_bytes(*w)).collect();
        let named = |f: Fixup| if let Target::Symbol(name) = f.target { Some((f.insn / 8, f.kind, name)) } else { None };
        Ok((words, names.into_iter().filter_map(named).collect()))
    }

    /// The number of what an instruction names.
    fn number(&mut self, word: u64, kind: FixupKind, name: &str) -> Result<usize, String> {
        let file = &mut self.file;
        let (what, found) = match kind {
            CONSTANT => {
                let ty = Insn::of(word).map_or(Rep::None, |i| i.ty);
                let x = ty.parse(name).ok_or_else(|| format!("`{name}` is no {}", ty.name()))?;
                let at = file.constants.iter().position(|c| *c == x).unwrap_or_else(|| {
                    file.constants.push(x);
                    file.constants.len() - 1
                });
                return Ok(at);
            }
            ENTRY => ("entry", file.entries.iter().position(|e| e.name == name)),
            RECORD => ("record", file.records.iter().position(|x| x.0 == name)),
            GLOBAL => ("global", file.globals.iter().position(|x| x.0 == name)),
            FIELD => (
                "field",
                name.rsplit_once('.').and_then(|(record, i)| {
                    let (k, i) = (file.records.iter().position(|x| x.0 == record)?, i.parse::<usize>().ok()?);
                    (i < file.records[k].1.len()).then(|| file.records[..k].iter().map(|x| x.1.len()).sum::<usize>() + i)
                }),
            ),
            _ => ("name", None),
        };
        found.filter(|&n| u16::try_from(n).is_ok()).ok_or_else(|| format!("there is no {what} `{name}`"))
    }
}

impl Module {
    /// Reads a `.j8s`.
    pub fn parse(text: &str) -> Result<Self, BadText> {
        let mut r = Reader::default();
        for (number, line) in text.lines().enumerate() {
            r.line(number, line).map_err(|why| BadText { line: number + 1, why })?;
            r.code.push('\n');
        }
        for (number, entry, words) in core::mem::take(&mut r.catches) {
            let handler = r.handler(entry, &words).map_err(|why| BadText { line: number + 1, why })?;
            r.file.entries[entry].handlers.push(handler);
        }
        let (mut code, names) = r.assemble()?;
        for (at, kind, name) in names {
            let n = r.number(code[at], kind, &name).map_err(|why| BadText { line: r.lines[at] + 1, why })?;
            code[at] |= (n as u64) << if kind == CONSTANT { 32 } else { 48 };
        }
        r.file.code = code;
        let lines = r.lines;
        Self::new(r.file).map_err(|(at, why)| BadText { line: at.and_then(|at| lines.get(at)).map_or(0, |l| l + 1), why })
    }
}
