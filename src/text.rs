//! `.j8s`: bytecode as text.
//!
//! ```text
//! memory 65536                     ; bytes; none when it is left out
//!
//! record point(i64, ref)           ; what an object of it has
//!
//! global limit: i64                ; a variable of all functions
//!
//! fn sum(r0: i32) -> i32 {         ; a name that is no word is quoted: "a b"
//!   reg r1, r2: i32                ; the other registers, in order
//!   reg r3: bool
//!   catch loop, done, late, r4     ; what is thrown from `loop` up to `done` goes on at `late`, in r4
//!
//! loop:
//!   lt r3, r1, r0
//!   ifnot r3, done
//!   ...
//!   jump loop
//! done:
//!   ret r2
//! }
//! ```
//!
//! A line is one of these; `;` starts a comment. Constants are written as the register's type is: `-5` or `0xff`, `true`, `0.1`, `inf`, `null`, `nan`, or the bits
//! of another NaN: `nan.0x7ff8000000000001`.

use core::fmt::Write;
use std::collections::BTreeMap;

use crate::bytecode::{Function, Global, Handler, Insn, Kind, Module, Operand, R, Record, Shape};
use crate::check::Unsound;
use crate::op::Rep;

/// Why text is no `.j8s`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BadText {
    /// From 1.
    pub line: usize,
    pub why: String,
}

impl core::fmt::Display for BadText {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "line {}: {}", self.line, self.why)
    }
}

impl core::error::Error for BadText {}

type Read<T> = Result<T, String>;

const NAN32: u32 = f32::NAN.to_bits();
const NAN64: u64 = f64::NAN.to_bits();

// ---- to text ----

impl core::fmt::Display for Module {
    /// The `.j8s` of a sound module.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        if self.memory != 0 {
            writeln!(f, "memory {}", self.memory)?;
        }
        for k in &self.records {
            let fields: Vec<_> = k.fields.iter().map(|t| t.name()).collect();
            writeln!(f, "record {}({})", quoted(&k.name), fields.join(", "))?;
        }
        for g in &self.globals {
            writeln!(f, "global {}: {}", quoted(&g.name), g.ty.name())?;
        }
        for (i, function) in self.functions.iter().enumerate() {
            if i != 0 || self.memory != 0 || !self.records.is_empty() || !self.globals.is_empty() {
                writeln!(f)?;
            }
            self.function_text(function, f)?;
        }
        Ok(())
    }
}

impl Module {
    fn function_text(&self, function: &Function, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let types = &function.registers;
        let params: Vec<_> = types.iter().take(function.params.into()).enumerate().map(|(r, t)| format!("r{r}: {}", t.name())).collect();
        writeln!(f, "fn {}({}) -> {} {{", quoted(&function.name), params.join(", "), function.result.name())?;
        let mut r = usize::from(function.params);
        for same in types[r..].chunk_by(|a, b| a == b) {
            let names: Vec<_> = (r..r + same.len()).map(|r| format!("r{r}")).collect();
            writeln!(f, "  reg {}: {}", names.join(", "), same[0].name())?;
            r += same.len();
        }
        for h in &function.handlers {
            writeln!(f, "  catch L{}, L{}, L{}, r{}", h.from, h.to, h.target, h.register)?;
        }
        let caught = function.handlers.iter().flat_map(|h| [h.from, h.to, h.target]);
        let mut targets: Vec<u32> = function.code.iter().filter_map(Insn::target).chain(caught).collect();
        targets.sort_unstable();
        for (pc, i) in (0..).zip(&function.code) {
            if targets.binary_search(&pc).is_ok() {
                writeln!(f, "L{pc}:")?;
            }
            let (kind, operands) = i.parts();
            let mut line = format!("  {}", kind.name());
            let mut ty = Rep::None;
            let mut sep = " ";
            for (shape, x) in kind.shape().iter().zip(operands) {
                let text = match (shape, x) {
                    (_, Operand::Register(r)) => {
                        ty = types[usize::from(r)];
                        format!("r{r}")
                    }
                    (_, Operand::Constant(x)) => constant(ty, x),
                    (_, Operand::Arguments(rs)) => {
                        for r in rs {
                            write!(line, "{sep}r{r}")?;
                        }
                        continue;
                    }
                    (Shape::Target, Operand::Number(t)) => format!("L{t}"),
                    (Shape::Function, Operand::Number(g)) => quoted(&self.functions[g as usize].name),
                    (Shape::Record, Operand::Number(k)) => quoted(&self.records[k as usize].name),
                    (Shape::Global, Operand::Number(g)) => quoted(&self.globals[g as usize].name),
                    (_, Operand::Number(n)) => n.to_string(),
                };
                write!(line, "{sep}{text}")?;
                sep = ", ";
            }
            writeln!(f, "{line}")?;
        }
        // A catch may go up to the end
        if targets.last().is_some_and(|&t| t as usize == function.code.len()) {
            writeln!(f, "L{}:", function.code.len())?;
        }
        writeln!(f, "}}")
    }
}

fn is_word(s: &str) -> bool {
    let mut c = s.chars();
    c.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_') && c.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
}

fn quoted(name: &str) -> String {
    if is_word(name) { name.into() } else { format!("{name:?}") }
}

/// The bits `x` as a value of a type.
#[expect(clippy::cast_possible_truncation, reason = "the high bits are 0")]
pub(crate) fn constant(ty: Rep, x: u64) -> String {
    let nan = |canonical| if canonical { "nan".into() } else { format!("nan.{x:#x}") };
    match ty {
        Rep::Word => "null".into(),
        Rep::Bool => (x != 0).to_string(),
        Rep::I32 => (x as u32).cast_signed().to_string(),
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
            Self::Bool => text.parse::<bool>().ok().map(u64::from),
            Self::I32 => integer(text, 32),
            Self::I64 => integer(text, 64),
            Self::F32 | Self::F64 if text == "nan" => Some(if self == Self::F32 { NAN32.into() } else { NAN64 }),
            Self::F32 if number(matches!(text, "inf" | "-inf")) => text.parse().ok().map(|x: f32| x.to_bits().into()),
            Self::F64 if number(matches!(text, "inf" | "-inf")) => text.parse().ok().map(f64::to_bits),
            _ => None,
        }
    }

    fn from_name(name: &str) -> Option<Self> {
        [Self::Bool, Self::I32, Self::I64, Self::F32, Self::F64, Self::Word].into_iter().find(|r| r.name() == name)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Word(String),
    Quoted(String),
    /// `->` or a character by itself.
    Mark(&'static str),
}

impl Token {
    fn all(line: &str) -> Read<Vec<Self>> {
        const MARKS: [&str; 7] = ["->", "(", ")", "{", "}", ":", ","];
        let mut tokens = Vec::new();
        let mut rest = line.trim_start();
        while !rest.is_empty() && !rest.starts_with(';') {
            if let Some(m) = MARKS.into_iter().find(|m| rest.starts_with(m)) {
                tokens.push(Self::Mark(m));
                rest = &rest[m.len()..];
            } else if rest.starts_with('"') {
                let (name, after) = Self::unquote(&rest[1..])?;
                tokens.push(Self::Quoted(name));
                rest = after;
            } else {
                let end = rest.find(|c: char| !(c.is_ascii_alphanumeric() || "_.+-".contains(c))).unwrap_or(rest.len());
                if end == 0 {
                    return Err(format!("what is `{}`?", &rest[..rest.chars().next().map_or(0, char::len_utf8)]));
                }
                tokens.push(Self::Word(rest[..end].into()));
                rest = &rest[end..];
            }
            rest = rest.trim_start();
        }
        Ok(tokens)
    }

    /// What is before the closing quote, written as `{:?}` does, and what is after it.
    fn unquote(s: &str) -> Read<(String, &str)> {
        let mut name = String::new();
        let mut chars = s.char_indices();
        while let Some((at, c)) = chars.next() {
            match c {
                '"' => return Ok((name, &s[at + 1..])),
                '\\' => name.push(match chars.next().map(|x| x.1) {
                    Some('n') => '\n',
                    Some('r') => '\r',
                    Some('t') => '\t',
                    Some('0') => '\0',
                    Some(c @ ('"' | '\\' | '\'')) => c,
                    Some('u') => {
                        let hex: String = chars.by_ref().map(|x| x.1).skip_while(|c| *c == '{').take_while(|c| *c != '}').collect();
                        u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32).ok_or_else(|| format!("no character \\u{{{hex}}}"))?
                    }
                    _ => return Err("an unknown escape".into()),
                }),
                c => name.push(c),
            }
        }
        Err("a name without its closing quote".into())
    }
}

/// The tokens of a line.
struct Line {
    tokens: std::vec::IntoIter<Token>,
}

impl Line {
    fn is(&mut self, mark: &str) -> bool {
        let yes = matches!(self.tokens.as_slice().first(), Some(Token::Mark(m)) if *m == mark);
        if yes {
            self.tokens.next();
        }
        yes
    }

    fn want(&mut self, mark: &str) -> Read<()> {
        if self.is(mark) { Ok(()) } else { Err(format!("`{mark}` is missing")) }
    }

    fn word(&mut self, what: &str) -> Read<String> {
        if let Some(Token::Word(w)) = self.tokens.next() { Ok(w) } else { Err(format!("{what} is missing")) }
    }

    fn name(&mut self) -> Read<String> {
        match self.tokens.next() {
            Some(Token::Quoted(name)) => Ok(name),
            Some(Token::Word(w)) if is_word(&w) => Ok(w),
            _ => Err("a name is missing".into()),
        }
    }

    fn register(&mut self) -> Read<R> {
        let w = self.word("a register")?;
        w.strip_prefix('r').and_then(|n| n.parse().ok()).ok_or_else(|| format!("`{w}` is no register"))
    }

    fn ty(&mut self) -> Read<Rep> {
        let w = self.word("a type")?;
        Rep::from_name(&w).ok_or_else(|| format!("`{w}` is no type"))
    }

    fn end(&mut self) -> Read<()> {
        self.tokens.next().map_or(Ok(()), |t| Err(format!("{t:?} is too much")))
    }
}

/// A function whose instructions are not read yet: the names they use may come later.
struct Head {
    function: Function,
    labels: BTreeMap<String, u32>,
    /// Each with its line.
    code: Vec<(usize, Line)>,
    catches: Vec<(usize, Line)>,
}

impl Head {
    fn new(line: &mut Line) -> Read<Self> {
        let name = line.name()?;
        line.want("(")?;
        let mut registers = Vec::new();
        while !line.is(")") {
            if !registers.is_empty() {
                line.want(",")?;
            }
            let r = line.register()?;
            Self::declare(&mut registers, r)?;
            line.want(":")?;
            registers.push(line.ty()?);
        }
        line.want("->")?;
        let result = line.ty()?;
        line.want("{")?;
        let params = u16::try_from(registers.len()).map_err(|e| e.to_string())?;
        Ok(Self { function: Function { name, registers, params, result, code: Vec::new(), handlers: Vec::new() }, labels: BTreeMap::new(), code: Vec::new(), catches: Vec::new() })
    }

    fn declare(registers: &mut [Rep], r: R) -> Read<()> {
        if usize::from(r) == registers.len() { Ok(()) } else { Err(format!("the next register is r{}, not r{r}", registers.len())) }
    }

    fn registers(&mut self, line: &mut Line) -> Read<()> {
        let from = self.function.registers.len();
        loop {
            let r = line.register()?;
            Self::declare(&mut self.function.registers, r)?;
            self.function.registers.push(Rep::None);
            if !line.is(",") {
                break;
            }
        }
        line.want(":")?;
        let ty = line.ty()?;
        self.function.registers[from..].fill(ty);
        Ok(())
    }

    fn label(&self, line: &mut Line) -> Read<u32> {
        let w = line.word("a label")?;
        self.labels.get(&w).copied().ok_or_else(|| format!("there is no label `{w}`"))
    }

    fn handler(&self, line: &mut Line) -> Read<Handler> {
        let from = self.label(line)?;
        line.want(",")?;
        let to = self.label(line)?;
        line.want(",")?;
        let target = self.label(line)?;
        line.want(",")?;
        let register = line.register()?;
        line.end()?;
        Ok(Handler { from, to, target, register })
    }

    fn insn(&self, line: &mut Line, functions: &BTreeMap<String, u32>, module: &Module) -> Read<Insn> {
        let place = |i: Option<usize>, what: &str, name: &str| i.map(|i| Operand::Number(crate::op::index(i))).ok_or_else(|| format!("there is no {what} `{name}`"));
        let name = line.word("an instruction")?;
        let kind = Kind::from_name(&name).ok_or_else(|| format!("there is no instruction `{name}`"))?;
        let mut ty = Rep::None;
        let mut operands = Vec::new();
        for shape in kind.shape() {
            if *shape == Shape::Arguments {
                let mut rs = Vec::new();
                while line.is(",") {
                    rs.push(line.register()?);
                }
                operands.push(Operand::Arguments(rs));
                continue;
            }
            if !operands.is_empty() {
                line.want(",")?;
            }
            operands.push(match shape {
                Shape::Register => {
                    let r = line.register()?;
                    ty = *self.function.registers.get(usize::from(r)).ok_or_else(|| format!("there is no r{r}"))?;
                    Operand::Register(r)
                }
                Shape::Constant => {
                    let w = line.word("a constant")?;
                    Operand::Constant(ty.parse(&w).ok_or_else(|| format!("`{w}` is no {}", ty.name()))?)
                }
                Shape::Target => Operand::Number(self.label(line)?),
                Shape::Function => {
                    let name = line.name()?;
                    Operand::Number(*functions.get(&name).ok_or_else(|| format!("there is no function `{name}`"))?)
                }
                Shape::Record => {
                    let name = line.name()?;
                    place(module.records.iter().position(|k| k.name == name), "record", &name)?
                }
                Shape::Global => {
                    let name = line.name()?;
                    place(module.globals.iter().position(|g| g.name == name), "global", &name)?
                }
                Shape::Offset | Shape::Field | Shape::Arguments => {
                    let w = line.word("an offset")?;
                    Operand::Number(Rep::I32.parse(&w).filter(|_| !w.starts_with('-')).and_then(|n| u32::try_from(n).ok()).ok_or_else(|| format!("`{w}` is no offset"))?)
                }
            });
        }
        line.end()?;
        Ok(Insn::new(kind, operands).expect("operands of the kind's shape"))
    }
}

impl Module {
    /// Reads a `.j8s`; what it gives is sound.
    pub fn parse(text: &str) -> Result<Self, BadText> {
        let mut module = Self::default();
        let mut heads: Vec<(usize, Head)> = Vec::new();
        let mut open: Option<(usize, Head)> = None;
        for (line, text) in (1..).zip(text.lines()) {
            Self::line(text, line, &mut module, &mut open, &mut heads).map_err(|why| BadText { line, why })?;
        }
        if let Some((line, _)) = open {
            return Err(BadText { line, why: "the function has no end".into() });
        }
        let names = (0..).zip(&heads).map(|(i, (_, h))| (h.function.name.clone(), i)).collect();
        let mut lines = Vec::new();
        for (at, mut head) in heads {
            let mut code = Vec::new();
            let mut from = Vec::new();
            for (line, mut tokens) in core::mem::take(&mut head.code) {
                code.push(head.insn(&mut tokens, &names, &module).map_err(|why| BadText { line, why })?);
                from.push(line);
            }
            let mut handlers = Vec::new();
            for (line, mut tokens) in core::mem::take(&mut head.catches) {
                handlers.push(head.handler(&mut tokens).map_err(|why| BadText { line, why })?);
            }
            module.functions.push(Function { code, handlers, ..head.function });
            lines.push((at, from));
        }
        module.check().map_err(|e| Self::unsound(&module, &lines, &e))?;
        Ok(module)
    }

    /// At which line of the text a module is unsound: the last of two functions of one name.
    fn unsound(module: &Self, lines: &[(usize, Vec<usize>)], e: &Unsound) -> BadText {
        let (at, code) = lines.iter().zip(&module.functions).rfind(|(_, f)| f.name == e.function).expect("the function is there").0;
        BadText { line: e.pc.map_or(*at, |pc| code[pc as usize]), why: e.why.clone() }
    }

    fn line(text: &str, number: usize, module: &mut Self, open: &mut Option<(usize, Head)>, heads: &mut Vec<(usize, Head)>) -> Read<()> {
        let tokens = Token::all(text)?;
        let mut line = Line { tokens: tokens.clone().into_iter() };
        match (&tokens[..], open.as_mut()) {
            ([], _) => return Ok(()),
            ([Token::Word(w), ..], None) if w == "memory" => {
                line.tokens.next();
                let n = line.word("a number of bytes")?;
                module.memory = n.parse().map_err(|_| format!("`{n}` is no number of bytes"))?;
            }
            ([Token::Word(w), ..], None) if w == "record" => {
                line.tokens.next();
                let name = line.name()?;
                if module.records.iter().any(|k| k.name == name) {
                    return Err("there are two records of that name".into());
                }
                line.want("(")?;
                let mut fields = Vec::new();
                while !line.is(")") {
                    if !fields.is_empty() {
                        line.want(",")?;
                    }
                    fields.push(line.ty()?);
                }
                module.records.push(Record { name, fields });
            }
            ([Token::Word(w), ..], None) if w == "global" => {
                line.tokens.next();
                let name = line.name()?;
                line.want(":")?;
                let ty = line.ty()?;
                if ty == Rep::Word {
                    return Err("a global is a number or a bool".into());
                }
                if module.globals.iter().any(|g| g.name == name) {
                    return Err("there are two globals of that name".into());
                }
                module.globals.push(Global { name, ty });
            }
            ([Token::Word(w), ..], None) if w == "fn" => {
                line.tokens.next();
                *open = Some((number, Head::new(&mut line)?));
            }
            (_, None) => return Err("neither a function, a global, a record nor a memory".into()),
            ([Token::Mark("}")], Some(_)) => {
                heads.extend(open.take());
                return Ok(());
            }
            ([Token::Word(w), Token::Mark(":")], Some((_, head))) => {
                if !is_word(w) {
                    return Err(format!("`{w}` is no label"));
                }
                let at = u32::try_from(head.code.len()).map_err(|e| e.to_string())?;
                if head.labels.insert(w.clone(), at).is_some() {
                    return Err(format!("there are two labels `{w}`"));
                }
                return Ok(());
            }
            ([Token::Word(w), ..], Some((_, head))) if w == "reg" => {
                line.tokens.next();
                if !head.code.is_empty() {
                    return Err("a register after an instruction".into());
                }
                head.registers(&mut line)?;
            }
            ([Token::Word(w), ..], Some((_, head))) if w == "catch" => {
                line.tokens.next();
                head.catches.push((number, line));
                return Ok(());
            }
            (_, Some((_, head))) => {
                head.code.push((number, line));
                return Ok(());
            }
        }
        line.end()
    }
}
