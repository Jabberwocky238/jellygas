//! The bytecode by its two files, and by what runs: `tests/j8s/*.j8s` say what they give (`;! f(1, 2) fuel 100 = 3 exits 1`), next to each is its `.j8c`.
//!
//! `J8C_BLESS=1 cargo test --test bytecode` writes those again.

use std::cell::RefCell;
use std::mem::ManuallyDrop;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use functable::{Executor, MultiThreadExecutor, SingleThreadExecutor};
use jellygas::{
    After, Backend, Background, BadFile, Belief, Binary, Compare, Convert, Engine, Function, Global, Handler, Insn, Isa, Module, Overflowing, Policy, Program, R, Record, Rep, Trap, Unary, same,
};

/// `;! function(arguments) fuel n = result exits n made n`: how often its machine code goes back, and the objects made then
struct Says {
    line: String,
    f: u32,
    args: Vec<u64>,
    fuel: i64,
    gives: Result<u64, String>,
    exits: Option<u64>,
    made: Option<usize>,
}

struct Fixture {
    path: PathBuf,
    module: Module,
    says: Vec<Says>,
}

fn says(module: &Module, line: &str) -> Option<Says> {
    let (call, gives) = line.rsplit_once(" = ")?;
    let (call, fuel) = call.rsplit_once(" fuel ").map_or(Some((call, i64::MAX)), |(c, n)| Some((c, n.parse().ok()?)))?;
    let (name, args) = call.strip_suffix(')')?.rsplit_once('(')?;
    let f = module.function(name.trim_matches('"'))?;
    let function = &module.functions[f as usize];
    let args = args.split(',').map(str::trim).filter(|a| !a.is_empty()).zip(&function.registers).map(|(a, ty)| ty.parse(a)).collect::<Option<Vec<_>>>()?;
    let (gives, made) = gives.rsplit_once(" made ").map_or(Some((gives, None)), |(g, n)| Some((g, Some(n.parse().ok()?))))?;
    let (gives, exits) = gives.rsplit_once(" exits ").map_or(Some((gives, None)), |(g, n)| Some((g, Some(n.parse().ok()?))))?;
    let gives = if let Some(trap) = gives.strip_prefix("trap ") { Err(trap.into()) } else { Ok(function.result.parse(gives)?) };
    (args.len() == usize::from(function.params)).then(|| Says { line: line.into(), f, args, fuel, gives, exits, made })
}

fn fixtures() -> Vec<Fixture> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/j8s");
    let mut paths: Vec<PathBuf> = std::fs::read_dir(dir).expect("the fixtures").map(|e| e.expect("an entry").path()).filter(|p| p.extension().is_some_and(|x| x == "j8s")).collect();
    paths.sort();
    let all: Vec<Fixture> = paths
        .into_iter()
        .map(|path| {
            let text = std::fs::read_to_string(&path).expect("a file");
            let module = Module::parse(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let says: Vec<Says> = text.lines().filter_map(|l| l.strip_prefix(";! ")).map(|l| says(&module, l).unwrap_or_else(|| panic!("{}: what is `{l}`?", path.display()))).collect();
            assert!(!says.is_empty(), "{} says nothing", path.display());
            Fixture { path, module, says }
        })
        .collect();
    assert!(all.len() >= 6, "the fixtures are not all there");
    all
}

#[test]
fn both_files_are_the_same_module() {
    for Fixture { path, module, .. } in fixtures() {
        let text = module.to_string();
        assert_eq!(Module::parse(&text).as_ref(), Ok(&module), "{}\n{text}", path.display());
        let bytes = module.encode().expect("a sound module");
        assert_eq!(Module::decode(&bytes).as_ref(), Ok(&module), "{}", path.display());
        let file = path.with_extension("j8c");
        if std::env::var_os("J8C_BLESS").is_some() {
            std::fs::write(&file, &bytes).expect("a file that can be written");
        }
        let there = std::fs::read(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
        assert!(there == bytes, "{} is another module, or the format has changed: that needs a new version", file.display());
    }
}

/// How a module is run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum By {
    Interpreter,
    MachineCode,
    /// Functions are interpreted, their loops go over to machine code when they come round.
    Loops,
    /// Every other function is compiled.
    Both,
    /// What is hot is compiled, while it runs.
    Hot,
    /// The same, but what was compiled is there only some time later, or never.
    Late,
}

/// Compiles by itself or not; it is soon tired of going back.
struct Tier(Option<u32>);

impl Policy for Tier {
    fn heat(&self) -> Option<u32> {
        self.0
    }

    fn patience(&self) -> Option<u32> {
        self.0.map(|_| 2)
    }
}

type Task<'s> = Box<dyn FnOnce() + Send + 's>;

/// Runs a task when `self.1` others have come after it. What it borrows may go before it does, so nothing drops the tasks left.
struct Later<'s>(ManuallyDrop<RefCell<Vec<Task<'s>>>>, usize);

impl<'s> Background<'s> for Later<'s> {
    fn run(&'s self, task: Task<'s>) {
        self.0.borrow_mut().push(task);
        self.work(self.1);
    }
}

impl Later<'_> {
    fn work(&self, keep: usize) {
        while self.0.borrow().len() > keep {
            let task = self.0.borrow_mut().remove(0);
            task();
        }
    }
}

type Machine<'b> = Engine<'b, Program, Tier>;

const EVERY: [By; 6] = [By::Interpreter, By::MachineCode, By::Loops, By::Both, By::Hot, By::Late];

fn machine<'b>(exec: &impl Executor, module: &Module, by: By, backend: &'b Backend, name: &str) -> Machine<'b> {
    let tier = Tier(matches!(by, By::Hot | By::Late).then_some(5));
    let m = Engine::new(Program::new(module.clone()).expect("a sound module"), backend, tier).expect("an engine");
    let mut what = Vec::new();
    for (f, function) in (0..).zip(&module.functions) {
        let heads: Vec<u32> = match by {
            By::Interpreter | By::Hot | By::Late => Vec::new(),
            By::Both if f % 2 == 0 => Vec::new(),
            By::MachineCode | By::Both => vec![0],
            By::Loops => (0..).zip(&function.code).filter_map(|(pc, i)| i.target().filter(|&t| t <= pc && t != 0)).collect(),
        };
        what.extend(heads.into_iter().map(|pc| (f, pc)));
    }
    for (done, (f, pc)) in m.compile(exec, &what).into_iter().zip(what) {
        done.unwrap_or_else(|e| panic!("{name}: {} at {pc}: {e}", module.functions[f as usize].name));
    }
    m
}

#[test]
fn what_a_fixture_says_is_what_it_gives_interpreted_and_compiled() {
    // The functions of a module are compiled at the same time
    let exec = MultiThreadExecutor::from(NonZeroUsize::new(4).expect("some"));
    let backend = Isa::default().backend();
    for Fixture { path, module, says } in fixtures() {
        let name = path.display().to_string();
        for says in says {
            let mut before: Option<(i64, Vec<u8>)> = None;
            for by in EVERY {
                let mut m = machine(&exec, &module, by, &backend, &name);
                let got = m.run(says.f, &says.args, says.fuel);
                let ty = module.functions[says.f as usize].result;
                let right = match (&got, &says.gives) {
                    (Ok(a), Ok(b)) => same(ty, *a, *b),
                    (Err(a), Err(b)) => a.to_string() == *b,
                    _ => false,
                };
                assert!(right, "{name}: {} by {by:?} gives {got:x?}", says.line);
                if let (By::MachineCode, Some(n)) = (by, says.exits) {
                    assert_eq!(m.exits(), n, "{name}: {}", says.line);
                }
                if let (By::MachineCode, Some(n)) = (by, says.made) {
                    assert_eq!(m.interpreter().objects(), n, "{name}: {}", says.line);
                }
                let after = (m.fuel(), m.interpreter().memory().iter().map(core::cell::Cell::get).collect());
                if let Some(before) = &before {
                    assert!(*before == after, "{name}: {} by {by:?} leaves {} fuel, not {}, or another memory", says.line, after.0, before.0);
                }
                before = Some(after);
            }
        }
    }
}

#[test]
fn a_machine_runs_again_after_a_trap() {
    let module = Module::parse("fn f(r0: i32) -> i32 {\n  reg r1: i32\n  const r1, 6\n  div r1, r1, r0\n  ret r1\n}\n").expect("a module");
    let backend = Isa::default().backend();
    for by in [By::Interpreter, By::MachineCode] {
        let mut m = machine(&SingleThreadExecutor, &module, by, &backend, "f");
        assert_eq!([0, 3, 0, 2].map(|x| m.run(0, &[x], 100)), [Err(Trap::DivideByZero), Ok(2), Err(Trap::DivideByZero), Ok(3)]);
    }
}

#[test]
fn text_that_is_none_is_refused_where_it_is_wrong() {
    let f = |body: &str| format!("fn f(r0: i32) -> i32 {{\n{body}\n}}\n");
    let cases: Vec<(String, usize, &str)> = vec![
        ("what".into(), 1, "neither"),
        ("memory -1".into(), 1, "number of bytes"),
        ("memory 1 2".into(), 1, "too much"),
        ("fn f(r0: i32) -> i32 {\nret r0".into(), 1, "no end"),
        ("fn f(r1: i32) -> i32 {\nret r0\n}".into(), 1, "next register is r0"),
        ("fn f(r0: i31) -> i32 {\nret r0\n}".into(), 1, "no type"),
        ("fn f(r0: i32) {\nret r0\n}".into(), 1, "`->` is missing"),
        ("fn a b() -> i32 {\nret r0\n}".into(), 1, "`(` is missing"),
        ("fn \"a() -> i32 {".into(), 1, "closing quote"),
        (f("ret r0") + &f("ret r0"), 4, "two of that name"),
        (f(""), 1, "past its end"),
        (f("add r0, r0, r0"), 1, "past its end"),
        (f("  ; a comment\n  frob r0\n  ret r0"), 3, "no instruction `frob`"),
        (f("ret r7"), 2, "no r7"),
        (f("ret r0, r0"), 2, "too much"),
        (f("ret"), 2, "a register is missing"),
        (f("add r0, r0\nret r0"), 2, "`,` is missing"),
        (f("jump away"), 2, "no label `away`"),
        (f("a:\na:\nret r0"), 3, "two labels"),
        (f("a:"), 1, "past its end"),
        (f("jump end\nend:"), 2, "past the end"),
        (f("ret r0\nreg r1: i32"), 3, "after an instruction"),
        (f("const r0, 0.5\nret r0"), 2, "no i32"),
        (f("const r0, 4294967296\nret r0"), 2, "no i32"),
        (f("const r0, -2147483649\nret r0"), 2, "no i32"),
        (f("reg r1: f64\nconst r1, NaN\nret r0"), 3, "no f64"),
        (f("reg r1: f64\nconst r1, nan.0x1\nret r0"), 3, "no f64"),
        (f("reg r1: f64\nadd r0, r1, r0\nret r0"), 3, "r1 is f64, not i32"),
        (f("reg r1: f64\nand r1, r1, r1\nret r0"), 3, "none of f64"),
        (f("reg r1: f64\nret r1"), 3, "r1 is f64, not i32"),
        (f("if r0, a\na:\nret r0"), 2, "r0 is i32, not bool"),
        (f("lt r0, r0, r0\nret r0"), 2, "r0 is i32, not bool"),
        (f("sext r0, r0\nret r0"), 2, "none of i32 to i32"),
        (f("load64 r0, r0, 0\nret r0"), 2, "none of i32"),
        (f("load8 r0, r0, -1\nret r0"), 2, "no offset"),
        (f("call r0, g, r0\nret r0"), 2, "no function `g`"),
        (f("call r0, f\nret r0"), 2, "takes 1 arguments, not 0"),
        (f("throw r0\nret r0"), 2, "r0 is i32, not i64"),
        (f("reg r1: i64\na:\nret r0\nb:\ncatch a, b, b, r1"), 1, "a catch without"),
        (f("reg r1: i64\na:\nret r0\nb:\ncatch b, a, a, r1"), 1, "a catch without"),
        (f("a:\nret r0\nb:\ncatch a, b, a, r0"), 1, "a catch without"),
        (f("a:\nret r0\ncatch a, c, a, r0"), 4, "no label `c`"),
        ("record p(i32)\nrecord p()".into(), 2, "two records"),
        ("record p(i32".into(), 1, "is missing"),
        ("global g: i32\nglobal g: i64".into(), 2, "two globals"),
        ("global g: ref".into(), 1, "a number or a bool"),
        ("global g i32".into(), 1, "`:` is missing"),
        (f("read r0, g\nret r0"), 2, "no global `g`"),
        ("global g: i64\n".to_string() + &f("read r0, g\nret r0"), 3, "r0 is i32, not i64"),
        (f("reg r1: ref\nnew r1, p\nret r0"), 3, "no record `p`"),
        ("record p(i32)\n".to_string() + &f("reg r1: ref\nget r0, r1, p, 1\nret r0"), 4, "no field 1"),
        ("record p(i64)\n".to_string() + &f("reg r1: ref\nget r0, r1, p, 0\nret r0"), 4, "r0 is i32, not i64"),
        ("record p(i32)\n".to_string() + &f("set r0, r0, p, 0\nret r0"), 3, "r0 is i32, not ref"),
        (f("reg r1: ref\nconst r1, 1\nret r0"), 3, "no ref"),
        (f("reg r1: ref\nbits r0, r1\nret r0"), 3, "none of ref to i32"),
        (f("reg r1: ref\nstore64 r1, r0, 0\nret r0"), 3, "none of ref"),
        (f("ret r0 !"), 2, "what is `!`?"),
    ];
    for (text, line, why) in cases {
        let e = Module::parse(&text).expect_err(&text);
        assert!(e.line == line && e.why.contains(why), "{text}\nat {line} `{why}`, not at {e}");
    }
    assert!(Module::parse(&f("ret r0")).is_ok());
}

#[test]
fn bytes_that_are_none_are_refused_and_what_is_taken_has_one_form() {
    let empty = Module::default().encode().expect("a sound module");
    assert_eq!(empty, b"j8c\0\x01\0\0\0\0");
    assert_eq!(Module::decode(b"j8s\0\x01\0\0"), Err(BadFile::NotOne));
    assert_eq!(Module::decode(b"j8"), Err(BadFile::NotOne));
    assert_eq!(Module::decode(b"j8c\0\x02\0\0"), Err(BadFile::Version(2)));
    assert_eq!(Module::decode(b"j8c\0\x01\x80\0\0\0\0"), Err(BadFile::NotCanonical), "0 in two bytes");
    assert_eq!(Module::decode(b"j8c\0\x01\0\0\0\0\0"), Err(BadFile::NotCanonical), "a byte after the module");
    assert!(matches!(Module::decode(b"j8c\0\x01\0\0\0\xFF\xFF\xFF\xFF\x0F"), Err(BadFile::Malformed(_))), "functions there is no room for");
    for Fixture { path, module, .. } in fixtures() {
        let bytes = module.encode().expect("a sound module");
        for end in 0..bytes.len() {
            assert!(Module::decode(&bytes[..end]).is_err(), "{} without its end from {end}", path.display());
        }
        for at in 0..bytes.len() {
            for flip in [1, 0x10, 0x80, 0xFF] {
                let mut other = bytes.clone();
                other[at] ^= flip;
                if let Ok(m) = Module::decode(&other) {
                    assert_eq!(m.encode().as_ref(), Ok(&other), "{} with byte {at} changed", path.display());
                    assert_ne!(m, module);
                }
            }
        }
    }
}

#[test]
fn an_unsound_module_has_no_file() {
    let f = |code| Module {
        memory: 0,
        records: Vec::new(),
        globals: Vec::new(),
        functions: vec![Function { name: "f".into(), registers: vec![Rep::I32], params: 0, result: Rep::I32, code, handlers: Vec::new() }],
    };
    assert!(f(vec![Insn::Return(0)]).encode().is_ok());
    for code in [vec![], vec![Insn::Const(0, 1 << 32), Insn::Return(0)], vec![Insn::Jump(1)], vec![Insn::Return(1)], vec![Insn::Const(0, 1)]] {
        let m = f(code);
        assert!(m.encode().is_err() && Program::new(m).is_err());
    }
}

// ---- programs nobody wrote ----

/// xorshift64*
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() >> 33).expect("31 bits") % n
    }

    fn of<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len())]
    }
}

const TYPES: [Rep; 6] = [Rep::Bool, Rep::I32, Rep::I64, Rep::F32, Rep::F64, Rep::Word];
const RECORDS: [(&str, &[Rep]); 2] = [("pair", &[Rep::I64, Rep::Word]), ("mixed", &[Rep::Word, Rep::F32, Rep::Bool, Rep::I32, Rep::F64])];
const GLOBALS: [Rep; 4] = [Rep::I64, Rep::I32, Rep::Bool, Rep::F64];
const EACH: usize = 3;

/// Three registers of each type; the first of each are the parameters.
fn register(r: &mut Random, ty: Rep) -> R {
    let i = TYPES.iter().position(|t| *t == ty).expect("a type");
    R::try_from(i + TYPES.len() * r.below(EACH)).expect("a few registers")
}

fn constant(r: &mut Random, ty: Rep) -> u64 {
    let float = r.of(&[0.0, -0.0, 1.0, -1.5, 0.1, 1e10, -1e30, 2.5, f64::INFINITY, f64::NAN]);
    let int = r.of(&[0, 1, 2, 7, 31, 100, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF, 1 << 63, u64::MAX, u64::MAX / 3]);
    match ty {
        Rep::Word => 0,
        Rep::Bool => int & 1,
        Rep::I32 => int & 0xFFFF_FFFF,
        #[expect(clippy::cast_possible_truncation, reason = "any value does")]
        Rep::F32 => (float as f32).to_bits().into(),
        Rep::F64 => float.to_bits(),
        _ => int,
    }
}

fn insn(r: &mut Random, functions: u32, len: usize) -> Insn {
    use Binary::{Add, And, CopySign, Div, DivU, Max, Min, Mul, Or, Rem, RemU, Rotl, Rotr, Shl, Shr, ShrU, Sub, Xor};
    let number = r.of(&TYPES[1..5]);
    let integer = r.of(&[Rep::I32, Rep::I64]);
    let float = r.of(&[Rep::F32, Rep::F64]);
    let any = r.of(&TYPES);
    let target = u32::try_from(r.below(len)).expect("a short function");
    let mut reg = |ty| register(r, ty);
    match reg(Rep::Bool) as usize + reg(Rep::I32) as usize * 7 + reg(Rep::F64) as usize * 13 {
        k if k % 29 == 0 => Insn::Return(reg(Rep::I64)),
        k if k % 31 == 1 => Insn::Jump(target),
        k if k % 5 == 3 => {
            let k = u32::from(r.below(4) == 0);
            let fields = RECORDS[k as usize].1;
            let i = r.below(fields.len());
            let (o, x) = (register(r, Rep::Word), register(r, fields[i]));
            let i = u32::try_from(i).expect("a few fields");
            match r.below(4) {
                0 => Insn::New(o, k),
                1 | 2 => Insn::Set(x, o, k, i),
                _ => Insn::Get(x, o, k, i),
            }
        }
        k if k % 17 == 5 => {
            let g = r.below(GLOBALS.len());
            let (x, i) = (register(r, GLOBALS[g]), u32::try_from(g).expect("a few globals"));
            if r.below(3) == 0 { Insn::Write(x, i) } else { Insn::Read(x, i) }
        }
        k if k % 41 == 4 => Insn::Compare(r.of(&[Compare::Eq, Compare::Ne]), register(r, Rep::Bool), register(r, Rep::Word), register(r, Rep::Word)),
        k if k % 37 == 2 => Insn::Throw(reg(Rep::I64)),
        _ => match r.below(20) {
            0..=2 => Insn::Const(register(r, any), constant(r, any)),
            3 => Insn::Move(register(r, any), register(r, any)),
            4 => Insn::Select(register(r, any), register(r, Rep::Bool), register(r, any), register(r, any)),
            5 | 6 => Insn::Binary(r.of(&[Add, Sub, Mul, Div, Min, Max]), register(r, number), register(r, number), register(r, number)),
            7 | 8 => Insn::Binary(r.of(&[DivU, Rem, RemU, And, Or, Xor, Shl, Shr, ShrU, Rotl, Rotr]), register(r, integer), register(r, integer), register(r, integer)),
            9 => Insn::Binary(CopySign, register(r, float), register(r, float), register(r, float)),
            10 => {
                let (op, ty) = r.of(&[(Overflowing::Add, integer), (Overflowing::Sub, integer), (Overflowing::Mul, integer)]);
                Insn::Try(op, register(r, ty), register(r, ty), register(r, ty), target)
            }
            11 => Insn::Unary(r.of(&[Unary::Neg, Unary::Abs]), register(r, number), register(r, number)),
            12 => {
                let (op, ty) = if r.below(2) == 0 {
                    (r.of(&[Unary::Clz, Unary::Ctz, Unary::Popcnt, Unary::Sext8, Unary::Sext16]), integer)
                } else {
                    (r.of(&[Unary::Sqrt, Unary::Ceil, Unary::Floor, Unary::Trunc, Unary::Nearest]), float)
                };
                Insn::Unary(op, register(r, ty), register(r, ty))
            }
            13 | 14 => Insn::Compare(r.of(&[Compare::Eq, Compare::Ne, Compare::Lt, Compare::Le]), register(r, Rep::Bool), register(r, number), register(r, number)),
            15 => {
                let (op, from, to) = r.of(&[
                    (Convert::Sext, Rep::I32, Rep::I64),
                    (Convert::Bits, Rep::I64, Rep::I32),
                    (Convert::Bits, Rep::I32, Rep::Bool),
                    (Convert::Bits, Rep::Bool, Rep::I64),
                    (Convert::IntToFloat, integer, float),
                    (Convert::UintToFloat, integer, float),
                    (Convert::FloatToInt, float, integer),
                    (Convert::FloatToUint, float, integer),
                    (Convert::Float, Rep::F64, Rep::F32),
                    (Convert::Float, Rep::F32, Rep::F64),
                ]);
                Insn::Convert(op, register(r, to), register(r, from))
            }
            16 => {
                let bytes = r.of(&[1, 2, 4]);
                let (signed, offset) = (r.below(2) == 0, r.of(&[0, 1, 60, 100]));
                // An address that is often inside
                if r.below(2) == 0 { Insn::Load(bytes, signed, register(r, integer), register(r, Rep::I32), offset) } else { Insn::Store(bytes, register(r, integer), register(r, Rep::I32), offset) }
            }
            17 | 18 => Insn::If(r.below(2) == 0, register(r, Rep::Bool), target),
            _ if r.below(3) == 0 && functions > 0 => {
                let args = TYPES.iter().map(|&t| register(r, t)).collect();
                Insn::Call(register(r, Rep::I64), u32::try_from(r.below(functions as usize)).expect("a few"), args)
            }
            _ => Insn::Guard(register(r, Rep::Bool), target),
        },
    }
}

fn program(r: &mut Random) -> Module {
    let records = RECORDS.iter().map(|(name, fields)| Record { name: (*name).into(), fields: fields.to_vec() }).collect();
    let functions = (0..3)
        .map(|i| {
            let len = 4 + r.below(30);
            // A function only calls those before it
            let mut code: Vec<Insn> = (1..len).map(|_| insn(r, i, len)).collect();
            code.push(Insn::Return(register(r, Rep::I64)));
            let registers = (0..EACH).flat_map(|_| TYPES).collect();
            let at = |r: &mut Random| u32::try_from(r.below(len)).expect("a short function");
            let handler = |r: &mut Random| {
                let (from, target) = (at(r), at(r));
                Handler { from, to: from + 1 + u32::try_from(r.below(len - from as usize)).expect("a short function"), target, register: register(r, Rep::I64) }
            };
            let handlers = (0..r.below(3)).map(|_| handler(r)).collect();
            Function { name: format!("f{i}"), registers, params: 6, result: Rep::I64, code, handlers }
        })
        .collect();
    let globals = GLOBALS.iter().map(|&ty| Global { name: format!("{ty:?}"), ty }).collect();
    Module { memory: 128, records, globals, functions }
}

/// The bits of a NaN are not promised, so these never make an integer of a float's bits, nor store a float.
#[test]
fn programs_nobody_wrote_run_the_same_interpreted_and_compiled() {
    let isa = Isa::default();
    let threads = std::thread::available_parallelism().map_or(1, usize::from).min(PROGRAMS);
    let next = AtomicUsize::new(0);
    let work = || {
        let backend = isa.backend();
        let mut seen = Seen::default();
        loop {
            let n = next.fetch_add(1, Ordering::Relaxed);
            if n >= PROGRAMS {
                return seen;
            }
            seen.run(n, &backend);
        }
    };
    let all = std::thread::scope(|s| {
        let threads: Vec<_> = (0..threads).map(|_| s.spawn(work)).collect();
        threads.into_iter().map(|t| t.join().unwrap_or_else(|e| std::panic::resume_unwind(e))).fold(Seen::default(), |a, b| Seen {
            ends: a.ends + b.ends,
            traps: a.traps + b.traps,
            exits: a.exits + b.exits,
            loops: a.loops + b.loops,
        })
    });
    // They do not all end at once in the same way
    assert!(all.ends > 200 && all.traps > 200 && all.exits > 200 && all.loops > 50, "{all:?}");
}

const PROGRAMS: usize = 400;

/// How the programs ended, and how often machine code left.
#[derive(Debug, Default)]
struct Seen {
    ends: usize,
    traps: usize,
    exits: u64,
    loops: u64,
}

impl Seen {
    /// Runs the program that is number `n`, always the same one.
    fn run(&mut self, n: usize, backend: &Backend) {
        let mut r = Random((n as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let module = program(&mut r);
        let text = module.to_string();
        assert_eq!(Module::parse(&text).as_ref(), Ok(&module), "{text}");
        assert_eq!(Module::decode(&module.encode().expect("a sound module")).as_ref(), Ok(&module), "{text}");
        let name = format!("program {n}\n{text}");
        let later = Later(ManuallyDrop::default(), n % 3);
        let made = |by| {
            let m = machine(&SingleThreadExecutor, &module, by, backend, &name);
            (by, if by == By::Late { m.behind(&later) } else { m })
        };
        let mut machines: Vec<(By, Machine<'_>)> = EVERY.map(made).into();
        for _ in 0..6 {
            let args: Vec<u64> = TYPES.iter().map(|&t| constant(&mut r, t)).collect();
            let mut want = None;
            for (by, m) in &mut machines {
                let got = m.run(2, &args, 200);
                let p = m.interpreter();
                let all = (got, m.fuel(), p.memory().iter().map(core::cell::Cell::get).collect::<Vec<_>>(), [0, 1, 2, 3].map(|g| p.global(g)));
                match &want {
                    None => {
                        self.ends += usize::from(got.is_ok());
                        self.traps += usize::from(got.is_err());
                        want = Some(all);
                    }
                    Some(want) => assert!(*want == all, "f2({args:x?}) by {by:?}: {all:x?}\nnot {want:x?}\n{name}"),
                }
            }
        }
        later.work(0);
        self.exits += machines[1].1.exits();
        self.loops += machines[2].1.exits();
    }
}

#[test]
fn what_is_hot_is_compiled_while_it_runs_and_nothing_else() {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/j8s/calls.j8s")).expect("the fixture");
    let module = Module::parse(&text).expect("a module");
    let backend = Isa::default().backend();
    let fib = module.function("fib").expect("it is there");
    let mut m = Engine::new(Program::new(module.clone()).expect("sound"), &backend, After(100)).expect("an engine");
    assert_eq!((m.run(fib, &[5], i64::MAX), m.compiled()), (Ok(5), 0));
    assert_eq!((m.run(fib, &[20], i64::MAX), m.compiled()), (Ok(6765), 1));
    let mut m = machine(&SingleThreadExecutor, &module, By::Interpreter, &backend, "calls");
    assert_eq!((m.run(fib, &[20], i64::MAX), m.compiled()), (Ok(6765), 0));
    // One there is no code for does not keep the others from having some
    let done = m.compile(&SingleThreadExecutor, &[(fib, 0), (fib, 1000), (fib + 1, 0)]);
    assert_eq!(done.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false, true]);
    assert_eq!((m.compiled(), m.run(fib, &[20], i64::MAX)), (2, Ok(6765)));
}

const GUARDED: &str = "
fn f(r0: i32) -> i32 {
  reg r1: i32
  reg r2: bool
  const r1, 10
  lt r2, r0, r1
  guard r2, much
  add r0, r0, r1
  ret r0
much:
  sub r0, r0, r1
  ret r0
}
fn g(r0: i32) -> i32 {
  reg r1: i32
  const r1, 7
  div r0, r1, r0
  ret r0
}
fn over(r0: i32, r1: i32) -> i32 {
  add.try r1, r0, r1, no
  ret r1
no:
  ret r1
}
fn less(r0: i64, r1: i64) -> i64 {
  sub.try r1, r0, r1, no
  ret r1
no:
  ret r1
}
fn times(r0: i32, r1: i32) -> i32 {
  mul.try r1, r0, r1, no
  ret r1
no:
  ret r1
}
fn product(r0: i64, r1: i64) -> i64 {
  mul.try r1, r0, r1, no
  ret r1
no:
  ret r1
}
";

#[test]
fn code_that_goes_back_too_often_is_made_again_without_what_it_took_for_granted() {
    let module = Module::parse(GUARDED).expect("a module");
    let backend = Isa::default().backend();
    let mut m = Engine::new(Program::new(module).expect("sound"), &backend, Tier(Some(1))).expect("an engine");
    // Tired after two exits, it has a way for both then
    for x in 0..50 {
        assert_eq!(m.run(0, &[20 + x], i64::MAX), Ok(10 + x));
    }
    assert_eq!((m.exits(), m.compiled()), (2, 1));
    assert_eq!((m.run(0, &[3], i64::MAX), m.exits()), (Ok(13), 2));
    // What traps does so again: that is no reason
    for n in 3..9 {
        assert_eq!((m.run(1, &[0], i64::MAX), m.exits(), m.compiled()), (Err(Trap::DivideByZero), n, 2));
    }
    // Sums, differences and products that do not fit leave the register as it was
    let cases: [(u32, u64, u64, u64); 6] =
        [(2, 0x7FFF_FFFF, 1, 5), (2, 0x8000_0000, 0xFFFF_FFFF, 0x7FFF_FFF0), (3, 1 << 63, 1, 9), (3, i64::MAX as u64, u64::MAX, 9), (4, 0x10000, 0x8000, 3), (4, 0x8000_0000, 0xFFFF_FFFF, 2)];
    for (f, a, b, small) in cases {
        for _ in 0..6 {
            assert_eq!(m.run(f, &[a, b], i64::MAX), Ok(b), "{f}: {a:#x} {b:#x}");
        }
        let exits = m.exits();
        let want = match f {
            2 => (a + small) & 0xFFFF_FFFF,
            3 => 100 - small,
            _ => (7 * small) & 0xFFFF_FFFF,
        };
        let first = [a, 100, 7][f as usize - 2];
        if f != 2 || a != 0x7FFF_FFFF {
            assert_eq!((m.run(f, &[first, small], i64::MAX), m.exits()), (Ok(want), exits), "{f}: {first:#x} {small:#x}");
        }
        assert_eq!((m.run(f, &[a, b], i64::MAX), m.exits()), (Ok(b), exits), "{f}: it still goes back");
    }
    // Nothing better is known for these
    let exits = m.exits();
    for n in 1..9 {
        assert_eq!((m.run(5, &[1 << 62, 2], i64::MAX), m.exits() >= exits + n - 1), (Ok(2), true));
    }
}

#[test]
fn code_is_thrown_away_when_what_it_relies_on_holds_no_more_and_only_then() {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/j8s/globals.j8s")).expect("the fixture");
    let module = Module::parse(&text).expect("a module");
    let f = |name| module.function(name).expect("it is there");
    let backend = Isa::default().backend();
    let mut m = machine(&SingleThreadExecutor, &module, By::Interpreter, &backend, "globals");
    let fresh = [(f("fresh"), 0), (f("inner"), 0), (f("far"), 0)];
    assert!(m.compile(&SingleThreadExecutor, &fresh).iter().all(Result::is_ok));
    assert_eq!((m.compiled(), m.run(f("fresh"), &[1], 100)), (3, Ok(1)));
    // Of another global, or an instruction there is no code of
    m.invalidate(&Belief::Constant(1));
    m.invalidate(&Belief::Seldom(f("fresh"), 0));
    assert_eq!(m.compiled(), 3);
    // The value it has
    assert_eq!((m.run(f("put"), &[0], 100), m.compiled()), (Ok(0), 3));
    assert_eq!((m.run(f("put"), &[5], 100), m.compiled()), (Ok(5), 0), "all three put or read it");
    assert_eq!(m.run(f("fresh"), &[1], 100), Ok(6));
    // Changed for the third time it is no constant any more, and code of it stays
    assert_eq!([6, 7].map(|x| m.run(f("put"), &[x], 100)), [Ok(6), Ok(7)]);
    assert!(m.compile(&SingleThreadExecutor, &[(f("fresh"), 0), (f("put"), 0)]).iter().all(Result::is_ok));
    let exits = m.exits();
    for x in 8..20 {
        assert_eq!((m.run(f("put"), &[x], 100), m.run(f("fresh"), &[1], 100)), (Ok(x), Ok(x + 1)));
    }
    assert_eq!((m.compiled(), m.exits()), (2, exits));
}

#[test]
fn what_is_compiled_in_the_background_runs_once_it_is_there_unless_it_is_wrong_by_then() {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/j8s/globals.j8s")).expect("the fixture");
    let module = Module::parse(&text).expect("a module");
    let f = |name| module.function(name).expect("it is there");
    let backend = Isa::default().backend();
    let later = Later(ManuallyDrop::default(), usize::MAX);
    let mut m = Engine::new(Program::new(module.clone()).expect("sound"), &backend, After(3)).expect("an engine").behind(&later);
    let waiting = || later.0.borrow().len();
    for _ in 0..10 {
        assert_eq!((m.run(f("fresh"), &[1], 100), m.compiled()), (Ok(1), 0));
    }
    // Asked for once; the global changes before it is there
    assert_eq!((waiting(), m.run(f("put"), &[4], 100)), (1, Ok(4)));
    later.work(0);
    assert_eq!((m.run(f("fresh"), &[1], 100), m.compiled(), waiting()), (Ok(5), 0, 1), "it is asked for again");
    later.work(0);
    assert_eq!((m.run(f("fresh"), &[2], 100), m.compiled(), waiting()), (Ok(6), 1, 0));
}

#[test]
fn a_loop_goes_over_to_machine_code_other_threads_made() {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/j8s/sum.j8s")).expect("the fixture");
    let module = Module::parse(&text).expect("a module");
    let sum = module.function("sum").expect("it is there");
    let backend = Isa::default().backend();
    let exec = MultiThreadExecutor::from(NonZeroUsize::new(3).expect("some"));
    exec.scope(|s| {
        let mut m = Engine::new(Program::new(module.clone()).expect("sound"), &backend, After(100)).expect("an engine").behind(s);
        // One run is long enough, or some are
        let mut want = Module::parse(&text).map(|module| Engine::new(Program::new(module).expect("sound"), &backend, Tier(None)).expect("an engine")).expect("a module");
        let want = (want.run(sum, &[3_000_000], i64::MAX), want.fuel());
        for _ in 0..1000 {
            assert_eq!((m.run(sum, &[3_000_000], i64::MAX), m.fuel()), want);
            if m.compiled() > 0 {
                return;
            }
        }
        panic!("nobody compiled it");
    });
}
