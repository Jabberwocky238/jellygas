//! The bytecode by its two files, and by what runs: `tests/j8s/*.j8s` say what they give (`//! f(1, 2) fuel 100 = 3 exits 1`), next to each is its `.j8c`.
//!
//! `J8C_BLESS=1 cargo test --test bytecode` writes those again.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::mem::ManuallyDrop;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use functable::{Executor, MultiThreadExecutor, SingleThreadExecutor};
use jellygas::{After, Backend, Background, BadFile, Belief, Engine, Isa, Module, Policy, Program, Rep, Trap, same};

/// `//! entry(arguments) fuel n = result exits n made n`: how often its machine code goes back, and the objects made then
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
    let f = module.entry(name)?;
    let args = args.split(',').map(str::trim).filter(|a| !a.is_empty()).zip(module.takes(f)).map(|(a, ty)| ty.parse(a)).collect::<Option<Vec<_>>>()?;
    let (gives, made) = gives.rsplit_once(" made ").map_or(Some((gives, None)), |(g, n)| Some((g, Some(n.parse().ok()?))))?;
    let (gives, exits) = gives.rsplit_once(" exits ").map_or(Some((gives, None)), |(g, n)| Some((g, Some(n.parse().ok()?))))?;
    let gives = if let Some(trap) = gives.strip_prefix("trap ") { Err(trap.into()) } else { Ok(module.gives(f)?.parse(gives)?) };
    (args.len() == module.takes(f).len()).then(|| Says { line: line.into(), f, args, fuel, gives, exits, made })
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
            let says: Vec<Says> = text.lines().filter_map(|l| l.strip_prefix("//! ")).map(|l| says(&module, l).unwrap_or_else(|| panic!("{}: what is `{l}`?", path.display()))).collect();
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
        let bytes = module.encode();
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
    let m = Engine::new(Program::new(module.clone()), backend, tier).expect("an engine");
    let mut what = Vec::new();
    for f in (0..).take(module.entries().count()) {
        let heads: Vec<u32> = match by {
            By::Interpreter | By::Hot | By::Late => Vec::new(),
            By::Both if f % 2 == 0 => Vec::new(),
            By::MachineCode | By::Both => vec![0],
            By::Loops => module.loops(f).filter(|&t| t != 0).collect(),
        };
        what.extend(heads.into_iter().map(|pc| (f, pc)));
    }
    for (done, (f, pc)) in m.compile(exec, &what).into_iter().zip(what) {
        done.unwrap_or_else(|e| panic!("{name}: {} at {pc}: {e}", module.entries().nth(f as usize).expect("it is there")));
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
                let ty = module.gives(says.f).unwrap_or(Rep::I64);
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

/// `dive` calls itself so deep that it is not all in one graph, and throws at the bottom what is below 0; `around` catches that and dives again.
const DIVES: &str = "\
dive:
  li i64 r2, 0
  br lt i64 r2, r0, .on
  br lt i64 r1, r2, .bad
  ret i64 r1
.bad:
  throw r1
.on:
  li i64 r3, 1
  sub i64 r4, r0, r3
  mv i64 r5, r1
  call i64 r4, dive, 4
  add i64 r4, r4, r3
  ret i64 r4

around:
  li i64 r2, 0
  catch .from, .to, .caught, r2
.from:
  call i64 r2, dive, 0
.to:
.caught:
  li i64 r1, 5
  call i64 r3, dive, 0
  add i64 r2, r2, r3
  ret i64 r2
";

#[test]
fn what_is_thrown_goes_through_machine_code_that_called_machine_code_and_nothing_is_left_of_it() {
    let module = Module::parse(DIVES).expect("a module");
    let backend = Isa::default().backend();
    let bad = (-3i64).cast_unsigned();
    for by in EVERY {
        let mut m = machine(&SingleThreadExecutor, &module, by, &backend, "dives");
        for _ in 0..3 {
            let before = m.exits();
            assert_eq!(m.run(0, &[9, bad], i64::MAX).map_err(|t| t.to_string()), Err("thrown -3".into()), "{by:?}");
            if by == By::MachineCode {
                assert!(m.exits() - before > 2, "several went back, one in the other: {}", m.exits() - before);
            }
            assert_eq!(m.run(0, &[9, 2], i64::MAX), Ok(11), "{by:?}");
            assert_eq!(m.run(1, &[9, bad], i64::MAX), Ok(11), "{by:?}: -3 is caught, and 14 comes after");
            assert_eq!(m.run(1, &[9, 2], i64::MAX), Ok(25), "{by:?}");
        }
    }
}

#[test]
fn a_machine_runs_again_after_a_trap() {
    let module = Module::parse("f:\n  li i32 r1, 6\n  div i32 r1, r1, r0\n  ret i32 r1\n").expect("a module");
    let backend = Isa::default().backend();
    for by in [By::Interpreter, By::MachineCode] {
        let mut m = machine(&SingleThreadExecutor, &module, by, &backend, "f");
        assert_eq!([0, 3, 0, 2].map(|x| m.run(0, &[x], 100)), [Err(Trap::DivideByZero), Ok(2), Err(Trap::DivideByZero), Ok(3)]);
    }
}

#[test]
fn text_that_is_none_is_refused_where_it_is_wrong() {
    let f = |body: &str| format!("f:\n{body}\n");
    let cases: Vec<(String, usize, &str)> = vec![
        ("what".into(), 1, "what"),
        ("memory -1".into(), 1, "number of bytes"),
        ("memory 1 2".into(), 1, "not written so"),
        ("ret i32 r0".into(), 0, "of no entry"),
        ("f:".into(), 0, "no instructions"),
        ("f:\ng:\nret i32 r0".into(), 0, "without any"),
        ("1f:\nret i32 r0".into(), 0, "no name"),
        (f("ret i32 r0") + &f("ret i32 r0"), 3, "two labels"),
        (f("add i32 r0, r0, r0"), 2, "past its end"),
        (f("add i32 r0, r0, r0\ng:\nret i32 r0"), 2, "past its end"),
        (f("  // a comment\n  frob r0\n  ret i32 r0"), 3, "frob"),
        (f("ret i32 r65536"), 2, "r65536"),
        (f("ret i32 r0, r0"), 2, ""),
        (f("ret i32"), 2, ""),
        (f("ret r0"), 2, "`r0` does not belong here"),
        (f("add i31 r0, r0, r0\nret i32 r0"), 2, "`i31` does not belong here"),
        (f("add i32 r0, r0\nret i32 r0"), 2, ""),
        (f("add i32 r0, r0, o0\nret i32 r0"), 2, "o0"),
        (f("j .away"), 3, "f.away"),
        (f("j g\ng:\nret i32 r0"), 2, "out of its entry"),
        (f(".a:\n.a:\nret i32 r0"), 3, "two labels"),
        (f("j .end\n.end:"), 2, "out of its entry"),
        (f("li i32 r0, 0.5\nret i32 r0"), 2, "no i32"),
        (f("li i32 r0, 4294967296\nret i32 r0"), 2, "no i32"),
        (f("li i32 r0, -2147483649\nret i32 r0"), 2, "no i32"),
        (f("li f64 r1, NaN\nret i32 r0"), 2, "no f64"),
        (f("li f64 r1, nan.0x1\nret i32 r0"), 2, "no f64"),
        (f("addi i32 r0, r0, 40000\nret i32 r0"), 2, "40000"),
        (f("addi f64 r0, r0, 1\nret i32 r0"), 2, "none of f64"),
        (f("and f64 r1, r1, r1\nret i32 r0"), 2, "none of f64"),
        (f("copysign i32 r1, r1, r1\nret i32 r0"), 2, "none of i32"),
        (f("cmp ltu f32 r1, r0, r0\nret i32 r0"), 2, "none of f32"),
        (f("cmp gt i32 r1, r0, r0\nret i32 r0"), 2, "`gt` does not belong here"),
        (f("sext i32 s32 r0, r0\nret i32 r0"), 2, "none of i32"),
        (f("load i32 u64 r0, r0, 0\nret i32 r0"), 2, "none of i32"),
        (f("load i32 u8 r0, r0, -1\nret i32 r0"), 2, ""),
        (f("load i32 u8 r0, r0, 65536\nret i32 r0"), 2, "65536"),
        (f("ret i32 r0\n.a:\nret i64 r0"), 4, "another type"),
        (f("call i32 r0, g, 0\nret i32 r0"), 2, "no entry `g`"),
        (f("call i64 r0, f, 0\nret i32 r0"), 2, "f gives i32, not i64"),
        (f("call i32 r0, g, 0\nret i32 r0\ng:\nget i32 r0, o0, p.0\nret i32 r0\n") + "record p i32", 5, "a number and a reference"),
        (f("call i32 r0, g, 0\nret i32 r0\ng:\nget i32 r1, o0, p.0\nret i32 r1\n") + "record p i32", 2, "a number and a reference"),
        (f(".a:\nret i32 r0\n.b:\ncatch .a, .b, .b, r1"), 3, "a catch without"),
        (f(".a:\nret i32 r0\n.b:\ncatch .b, .a, .a, r1"), 3, "a catch without"),
        (f(".a:\nret i32 r0\n.b:\ncatch .a, .b, .a, o0"), 5, "no register"),
        (f(".a:\nret i32 r0\ncatch .a, .c, .a, r0"), 4, "no label `f.c`"),
        ("catch .a, .b, .c, r0".into(), 1, "not written so"),
        ("record p i32\nrecord p".into(), 0, "two records"),
        ("record p i33".into(), 1, "no type"),
        ("global g i32\nglobal g i64".into(), 0, "two globals"),
        ("global g ref".into(), 0, "a global is a number"),
        ("global g".into(), 1, "not written so"),
        (f("read i32 r0, g\nret i32 r0"), 2, "no global `g`"),
        ("global g i64\n".to_string() + &f("read i32 r0, g\nret i32 r0"), 3, "it is i64, not i32"),
        (f("new o1, p\nret i32 r0"), 2, "no record `p`"),
        ("record p i32\n".to_string() + &f("get i32 r0, o1, p.1\nret i32 r0"), 3, "no field `p.1`"),
        ("record p i64\n".to_string() + &f("get i32 r0, o1, p.0\nret i32 r0"), 3, "it is i64, not i32"),
        ("record p ref\n".to_string() + &f("get i32 r0, o1, p.0\nret i32 r0"), 3, "it is ref, not i32"),
        (f("null o1\nmv i64 r0, r1\nret i32 r0"), 3, "a number and a reference"),
        (f("li i64 r1, 7\nmvo o0, o1\nret i32 r2"), 3, "a number and a reference"),
        (f("ret i32 r0 !"), 2, ""),
    ];
    for (text, line, why) in cases {
        let e = Module::parse(&text).expect_err(&text);
        assert!(e.line == line && e.why.contains(why), "{text}\nat {line} `{why}`, not at {e}");
    }
    assert!(Module::parse(&f("ret i32 r0")).is_ok());
}

#[test]
fn what_an_entry_takes_and_gives_follows_from_its_code() {
    let text = "record p ref
f:
  add f64 r2, r2, r0
  ret f64 r2
g:
  geto o3, o1, p.0
  li i32 r0, 0
  brt r2, .on
  reto o3
.on:
  trap
h:
  call f64 r1, f, 4
  mv i64 r9, r1
  throw r9
";
    let m = Module::parse(text).expect("a module");
    assert_eq!(m.entries().collect::<Vec<_>>(), ["f", "g", "h"]);
    // Nobody reads r1 of f
    assert_eq!((m.takes(0), m.gives(0)), (&[Rep::F64, Rep::I64, Rep::F64][..], Some(Rep::F64)));
    assert_eq!((m.takes(1), m.gives(1)), (&[Rep::I32, Rep::Word, Rep::Bool][..], Some(Rep::Word)));
    // What is passed on can have more bits than are read there
    assert_eq!((m.takes(2).len(), m.takes(2)[4], m.takes(2)[6], m.gives(2)), (7, Rep::I64, Rep::I64, None));
}

#[test]
fn an_operand_is_the_low_bits_of_a_register() {
    let text = "
low:
  add i32 r1, r0, r0
  add i64 r1, r1, r0
  ret i64 r1
kept:
  add i32 r1, r0, r0
  ret i64 r0
less:
  br lt i32 r0, r1, .yes
  li i32 r0, 0
  ret i32 r0
.yes:
  li i32 r0, 1
  ret i32 r0
odd:
  mv i64 r2, r0
  mv i32 r1, r0
  brt r0, .yes
  ret i32 r1
.yes:
  addi i64 r1, r1, 1
  ret i32 r1
through:
  mv i64 r3, r0
  addi i32 r2, r0, 0
  call i32 r1, less, 2
  ret i32 r1
";
    let m = Module::parse(text).expect("a module");
    let (backend, big) = (Isa::default().backend(), 0x1_2345_6789_u64);
    for by in EVERY {
        let mut e = machine(&SingleThreadExecutor, &m, by, &backend, "low");
        let mut run = |f: &str, args: &[u64]| e.run(m.entry(f).expect("it is there"), args, 1000).expect("a result");
        assert_eq!(run("low", &[big]), 0x468A_CF12 + big);
        assert_eq!(run("kept", &[big]), big);
        assert_eq!([run("less", &[0xFFFF_FFFF, 0]), run("less", &[0, 0xFFFF_FFFF])], [1, 0]);
        assert_eq!([run("odd", &[big]), run("odd", &[big - 1])], [0x2345_678A, 0x2345_6788]);
        assert_eq!(run("through", &[big]), 0);
    }
}

#[test]
fn bytes_that_are_none_are_refused_and_what_is_taken_has_one_form() {
    let empty = Module::parse("").expect("a module without code").encode();
    assert_eq!(empty, b"j8c\0\x02\0\0\0\0\0\0");
    assert_eq!(Module::decode(b"j8s\0\x02\0\0\0\0\0\0"), Err(BadFile::NotOne));
    assert_eq!(Module::decode(b"j8"), Err(BadFile::NotOne));
    assert_eq!(Module::decode(b"j8c\0\x01\0\0\0\0"), Err(BadFile::Version(1)));
    assert_eq!(Module::decode(b"j8c\0\x02\x80\0\0\0\0\0\0"), Err(BadFile::Malformed), "0 in two bytes");
    assert_eq!(Module::decode(b"j8c\0\x02\0\0\0\0\0\0\0"), Err(BadFile::Malformed), "a byte after the module");
    assert_eq!(Module::decode(b"j8c\0\x02\0\0\0\0\0\xFF\xFF\xFF\xFF\x0F"), Err(BadFile::Malformed), "code there is no room for");
    for Fixture { path, module, .. } in fixtures() {
        let bytes = module.encode();
        for end in 0..bytes.len() {
            assert!(Module::decode(&bytes[..end]).is_err(), "{} without its end from {end}", path.display());
        }
    }
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    for Fixture { path, module, .. } in fixtures() {
        let bytes = module.encode();
        let flipped = |from: usize| {
            for at in (from..bytes.len()).step_by(threads) {
                for flip in [1, 0x10, 0x80, 0xFF] {
                    let mut other = bytes.clone();
                    other[at] ^= flip;
                    if let Ok(m) = Module::decode(&other) {
                        assert_eq!(m.encode(), other, "{} with byte {at} changed", path.display());
                        assert_ne!(m, module);
                        // Reading text takes longest
                        assert!(flip != 1 || Module::parse(&m.to_string()).as_ref() == Ok(&m), "{} with byte {at} changed\n{m}", path.display());
                    }
                }
            }
        };
        std::thread::scope(|s| (0..threads).for_each(|from| drop(s.spawn(move || flipped(from)))));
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

/// Register `i` has this type of `i % 6`, except that integers now and then are read and written as the other ones.
const TYPES: [&str; 6] = ["bool", "i32", "i64", "f32", "f64", "ref"];
const RECORDS: [(&str, &[&str]); 2] = [("pair", &["i64", "ref"]), ("mixed", &["ref", "f32", "i32", "f64"])];
const GLOBALS: [(&str, &str); 3] = [("long", "i64"), ("int", "i32"), ("double", "f64")];
const REGISTERS: usize = 24;

fn constant(r: &mut Random, ty: &str) -> String {
    let float = r.of(&["0.0", "-0.0", "1.0", "-1.5", "0.1", "1e10", "-1e-30", "2.5", "inf", "nan"]);
    let int = r.of(&["0", "1", "2", "7", "31", "100", "0x7fffffff", "0x80000000", "0xffffffff", "-1"]);
    let long = r.of(&["0x8000000000000000", "0xffffffffffffffff", "0x5555555555555555", "0x100000001"]);
    if ty.starts_with('f') {
        float
    } else if ty == "i64" && r.below(3) == 0 {
        long
    } else {
        int
    }
    .into()
}

impl Random {
    fn register(&mut self, ty: &str) -> String {
        let ty = if ty.starts_with('i') && self.below(12) == 0 { self.of(&["i32", "i64"]) } else { ty };
        let i = TYPES.iter().position(|t| *t == ty).expect("a type") + TYPES.len() * self.below(REGISTERS / TYPES.len());
        format!("{}{i}", if ty == "ref" { 'o' } else { 'r' })
    }

    /// `name ty d, a, b` with so many registers of the type.
    fn insn(&mut self, names: &[&str], ty: &str, registers: usize) -> String {
        let registers: Vec<_> = (0..registers).map(|_| self.register(ty)).collect();
        format!("{} {}", self.of(names).replace("TY", ty), registers.join(", "))
    }
}

/// An instruction of `f{entry}`, which only calls those before it and jumps to one of `len` labels.
fn insn(r: &mut Random, entry: usize, len: usize) -> String {
    let (number, integer, float) = (r.of(&TYPES[1..5]), r.of(&["i32", "i64"]), r.of(&["f32", "f64"]));
    let (to, flag, address) = (format!(".l{}", r.below(len)), r.register("bool"), r.register("i32"));
    match r.below(48) {
        0..=5 => format!("li {number} {}, {}", r.register(number), constant(r, number)),
        6 => r.insn(&["null"], "ref", 1),
        7 | 8 => r.insn(&["mv TY"], number, 2),
        9 => r.insn(&["mvo"], "ref", 2),
        10 => format!("sel {number} {}, {flag}, {}", r.register(number), r.register(number)),
        11 => format!("selo {}, {flag}, {}", r.register("ref"), r.register("ref")),
        12..=15 => r.insn(&["add TY", "sub TY", "mul TY", "div TY", "min TY", "max TY"], number, 3),
        16..=18 => r.insn(&["divu TY", "rem TY", "remu TY", "and TY", "or TY", "xor TY", "shl TY", "shr TY", "shru TY", "rotl TY", "rotr TY"], integer, 3),
        19 => r.insn(&["copysign TY"], float, 3),
        20 | 21 => format!("addi {integer} {}, {}, {}", r.register(integer), r.register(integer), r.of(&[1, -1, 32767, -32768])),
        22 | 23 => r.insn(&["add.try TY", "sub.try TY", "mul.try TY"], integer, 2) + ", " + &to,
        24 => r.insn(&["neg TY", "abs TY"], number, 2),
        25 => r.insn(&["clz TY", "ctz TY", "popcnt TY", "sext TY s8", "sext TY s16"], integer, 2),
        26 => r.insn(&["sqrt TY", "round TY ceil", "round TY floor", "round TY trunc", "round TY near"], float, 2),
        27 | 28 => {
            let (a, b) = r.of(&[(integer, float), (float, integer), ("f32", "f64"), ("f64", "f32")]);
            let u = if a.starts_with('f') == b.starts_with('f') { "" } else { r.of(&["", "u"]) };
            format!("cvt{u} {a} {b} {}, {}", r.register(a), r.register(b))
        }
        29 => format!("same {flag}, {}, {}", r.register("ref"), r.register("ref")),
        30 | 31 => format!("cmp {} {number} {flag}, {}, {}", r.of(&["eq", "ne", "lt", "le"]), r.register(number), r.register(number)),
        32 | 33 => r.insn(&["br eq TY", "br ne TY", "br lt TY", "br le TY"], number, 2) + ", " + &to,
        34 => r.insn(&["br ltu TY", "br leu TY"], integer, 2) + ", " + &to,
        35 | 36 => format!("{} {flag}, {to}", r.of(&["brt", "brf"])),
        37 => format!("guard {flag}, {to}"),
        38 => format!("j {to}"),
        39 => "ret i64 ".to_string() + &r.register("i64"),
        40 => "throw ".to_string() + &r.register("i64"),
        // An address that is often inside
        41 => format!("{} {integer} {} {}, {address}, {}", r.of(&["load", "store"]), r.of(&["u8", "u16", "u32"]), r.register(integer), r.of(&[0, 1, 60, 100])),
        42 => format!("load {integer} {} {}, {address}, {}", r.of(&["s8", "s16"]), r.register(integer), r.of(&[0, 1, 60, 100])),
        43 => format!("new {}, {}", r.register("ref"), r.of(&["pair", "pair", "mixed"])),
        44 | 45 => {
            let (record, fields) = r.of(&[RECORDS[0], RECORDS[0], RECORDS[1]]);
            let i = r.below(fields.len());
            let ty = if fields[i] == "ref" { "o".into() } else { format!(" {}", fields[i]) };
            format!("{}{ty} {}, {}, {record}.{i}", r.of(&["get", "set"]), r.register(fields[i]), r.register("ref"))
        }
        46 => {
            let (name, ty) = r.of(&GLOBALS);
            format!("{} {ty} {}, {name}", r.of(&["read", "read", "write"]), r.register(ty))
        }
        _ if entry > 0 => format!("call i64 {}, f{}, {}", r.register("i64"), r.below(entry), TYPES.len() * r.below(REGISTERS / TYPES.len())),
        _ => format!("guard {flag}, {to}"),
    }
}

/// The first register of each type can be an argument, the others are not.
fn program(r: &mut Random) -> String {
    let mut lines = vec!["memory 128".to_string()];
    lines.extend(RECORDS.map(|(name, fields)| format!("record {name} {}", fields.join(", "))));
    lines.extend(GLOBALS.map(|(name, ty)| format!("global {name} {ty}")));
    for entry in 0..3 {
        let len = 4 + r.below(30);
        lines.push(format!("f{entry}:"));
        lines.extend((TYPES.len()..REGISTERS).map(|i| if i % 6 == 5 { format!("null o{i}") } else { format!("li {} r{i}, 0", TYPES[i % 6].replace("bool", "i32")) }));
        for _ in 0..r.below(3) {
            let from = r.below(len);
            lines.push(format!("catch .l{from}, .l{}, .l{}, {}", from + 1 + r.below(len - from), r.below(len), r.register("i64")));
        }
        for at in 0..len {
            lines.push(format!(".l{at}:"));
            lines.push(if at + 1 == len { format!("ret i64 {}", r.register("i64")) } else { insn(r, entry, len) });
        }
        lines.push(format!(".l{len}:"));
    }
    lines.join("\n")
}

/// The bits of a NaN are not promised, so these never read a float as an integer, nor store one.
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

/// The bits of a number, or no object.
fn argument(r: &mut Random, ty: Rep) -> u64 {
    match ty {
        Rep::Word => 0,
        Rep::Bool => r.next() & 1,
        Rep::I32 => ty.parse(&constant(r, "i32")).expect("an i32"),
        Rep::I64 => ty.parse(&constant(r, "i64")).expect("an i64"),
        _ => ty.parse(&constant(r, "f64")).expect("a float"),
    }
}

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
        let module = Module::parse(&program(&mut r)).unwrap_or_else(|e| panic!("program {n}: {e}"));
        let text = module.to_string();
        assert_eq!(Module::parse(&text).as_ref(), Ok(&module), "{text}");
        assert_eq!(Module::decode(&module.encode()).as_ref(), Ok(&module), "{text}");
        let name = format!("program {n}\n{text}");
        let later = Later(ManuallyDrop::default(), n % 3);
        let made = |by| {
            let m = machine(&SingleThreadExecutor, &module, by, backend, &name);
            (by, if by == By::Late { m.behind(&later) } else { m })
        };
        let mut machines: Vec<(By, Machine<'_>)> = EVERY.map(made).into();
        for _ in 0..6 {
            let args: Vec<u64> = module.takes(2).iter().map(|&t| argument(&mut r, t)).collect();
            let mut want = None;
            for (by, m) in &mut machines {
                let got = m.run(2, &args, 200);
                let p = m.interpreter();
                let all = (got, m.fuel(), p.memory().iter().map(core::cell::Cell::get).collect::<Vec<_>>(), [0, 1, 2].map(|g| p.global(g)));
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
    let fib = module.entry("fib").expect("it is there");
    let mut m = Engine::new(Program::new(module.clone()), &backend, After(100)).expect("an engine");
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
f:
  li i32 r1, 10
  cmp lt i32 r2, r0, r1
  guard r2, .much
  addi i32 r0, r0, 10
  ret i32 r0
.much:
  addi i32 r0, r0, -10
  ret i32 r0
g:
  li i32 r1, 7
  div i32 r0, r1, r0
  ret i32 r0
over:
  add.try i32 r1, r0, .no
.no:
  ret i32 r1
less:
  sub.try i64 r1, r0, .no
.no:
  ret i64 r1
times:
  mul.try i32 r1, r0, .no
.no:
  ret i32 r1
product:
  mul.try i64 r1, r0, .no
.no:
  ret i64 r1
";

#[test]
fn code_that_goes_back_too_often_is_made_again_without_what_it_took_for_granted() {
    let module = Module::parse(GUARDED).expect("a module");
    let backend = Isa::default().backend();
    let mut m = Engine::new(Program::new(module), &backend, Tier(Some(1))).expect("an engine");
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
        // The register is the second argument, from which the first is subtracted
        let (order, b_or_a) = if f == 3 { ([1, 0], a) } else { ([0, 1], b) };
        let args = |x: [u64; 2]| order.map(|i| x[i]);
        for _ in 0..6 {
            assert_eq!(m.run(f, &args([a, b]), i64::MAX), Ok(b_or_a), "{f}: {a:#x} {b:#x}");
        }
        let exits = m.exits();
        let want = match f {
            2 => (a + small) & 0xFFFF_FFFF,
            3 => 100 - small,
            _ => (7 * small) & 0xFFFF_FFFF,
        };
        let first = [a, 100, 7][f as usize - 2];
        if f != 2 || a != 0x7FFF_FFFF {
            assert_eq!((m.run(f, &args([first, small]), i64::MAX), m.exits()), (Ok(want), exits), "{f}: {first:#x} {small:#x}");
        }
        assert_eq!((m.run(f, &args([a, b]), i64::MAX), m.exits()), (Ok(b_or_a), exits), "{f}: it still goes back");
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
    let f = |name| module.entry(name).expect("it is there");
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
    let f = |name| module.entry(name).expect("it is there");
    let backend = Isa::default().backend();
    let later = Later(ManuallyDrop::default(), usize::MAX);
    let mut m = Engine::new(Program::new(module.clone()), &backend, After(3)).expect("an engine").behind(&later);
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
    let sum = module.entry("sum").expect("it is there");
    let backend = Isa::default().backend();
    let exec = MultiThreadExecutor::from(NonZeroUsize::new(3).expect("some"));
    exec.scope(|s| {
        let mut m = Engine::new(Program::new(module.clone()), &backend, After(100)).expect("an engine").behind(s);
        // One run is long enough, or some are
        let mut want = Module::parse(&text).map(|module| Engine::new(Program::new(module), &backend, Tier(None)).expect("an engine")).expect("a module");
        let want = (want.run(sum, &[3_000_000], i64::MAX), want.fuel());
        let start = std::time::Instant::now();
        while start.elapsed().as_secs() < 20 {
            assert_eq!((m.run(sum, &[3_000_000], i64::MAX), m.fuel()), want);
            if m.compiled() > 0 {
                return;
            }
        }
        panic!("nobody compiled it");
    });
}

// ---- bytecode.yaml ----

/// What `bytecode.yaml` says of an instruction: the lines after its name, by key, and the words each type goes with where there are some.
#[derive(Default)]
struct Explained {
    says: BTreeMap<String, String>,
    types: BTreeMap<String, Vec<String>>,
}

fn explained() -> Vec<Explained> {
    let text = include_str!("../bytecode.yaml");
    let list = |s: &str| s.trim_matches(['[', ']']).split(", ").map(String::from).collect::<Vec<_>>();
    let mut all: Vec<Explained> = Vec::new();
    for line in text.split_once("\ninstructions:\n").expect("the instructions").1.lines() {
        let Some((key, value)) = line.split_once(": ") else { continue };
        let (key, value) = (key.trim_start(), value.trim_matches('"'));
        if key == "- name" {
            all.push(Explained::default());
        }
        let i = all.last_mut().expect("a name comes first");
        match key {
            "types" => i.types = list(value).into_iter().map(|t| (t, Vec::new())).collect(),
            "i32" | "i64" | "f32" | "f64" => drop(i.types.insert(key.into(), list(value))),
            _ => drop(i.says.insert(key.trim_start_matches("- ").into(), value.into())),
        }
    }
    all
}

/// Whether a module can have the instruction, where what it names is of the type.
fn is_taken(instruction: &str, ty: &str) -> bool {
    let text = format!("memory 64\nrecord point {ty}, ref\nglobal count {ty}\nf:\n  {instruction}\n.out:\n  trap\ncallee:\n  li {ty} r0, 0\n  ret {ty} r0\nmaker:\n  null o0\n  reto o0");
    Module::parse(&text).is_ok()
}

#[test]
fn every_instruction_is_explained_as_it_is_declared() {
    let source = include_str!("../src/instructions.rs");
    let written = |key: &str| source.lines().filter_map(|l| l.trim().strip_prefix(key)?.split('"').nth(1).map(String::from)).collect::<Vec<_>>();
    let (forms, words) = (written("asmfmt = "), written("mcfmt = "));
    let all = explained();
    assert_eq!((forms.len(), words.len()), (all.len(), all.len()));
    for ((i, form), word) in all.iter().zip(forms).zip(words) {
        assert_eq!(i.says["form"], form.replace(['`', '$'], "").replace(" ,", ","));
        assert_eq!(i.says["form"].split(' ').next(), Some(&i.says["name"][..]));
        let parts: Vec<&str> = word.split(" @").next().expect("the bits").split(' ').collect();
        let [places @ .., sub, _, number] = &parts[..] else { panic!("{word}") };
        assert_eq!(i.says["number"].parse(), Ok(u64::from_str_radix(number, 2).expect("a number")), "{form}");
        let field = |s: &str| s.contains([':', '[']).then(|| s.replace("{d,old}", "d").split([':', '[']).next().unwrap_or("").to_string());
        assert_eq!(i.says.get("sub").cloned(), field(sub), "{form}");
        let names = if places.len() == 2 { &["first", "second_third"][..] } else { &["first", "second", "third"] };
        let want: Vec<String> = names.iter().zip(places.iter().rev()).filter_map(|(at, p)| Some(format!("{at}: {}", field(p)?))).collect();
        assert_eq!(i.says.get("places").map_or("", |s| s.trim_matches(['{', '}'])), want.join(", "), "{form}");
    }
}

#[test]
fn an_instruction_takes_the_types_it_is_explained_with_and_no_others() {
    const OTHERS: [&str; 21] = ["eq", "ne", "lt", "ltu", "le", "leu", "s8", "u8", "s16", "u16", "s32", "u32", "u64", "ceil", "floor", "trunc", "near", "i32", "i64", "f32", "f64"];
    for i in explained() {
        let (form, example): (Vec<_>, Vec<_>) = (i.says["form"].split(' ').collect(), i.says["example"].split(' ').collect());
        assert_eq!(form.len(), example.len(), "{example:?}");
        assert!(is_taken(&i.says["example"], if example.contains(&"f64") && !example.contains(&"i64") { "f64" } else { "i64" }), "{example:?}");
        let Some(at) = form.iter().position(|w| *w == "ty") else {
            assert!(i.types.is_empty(), "{example:?} has no type");
            continue;
        };
        let other = form.iter().position(|w| ["cond", "width", "mode", "from"].contains(w));
        for ty in ["i32", "i64", "f32", "f64"] {
            let mut words = example.clone();
            words[at] = ty;
            let said = i.types.get(ty);
            let Some(other) = other else {
                assert_eq!(is_taken(&words.join(" "), ty), said.is_some(), "{words:?}");
                continue;
            };
            for w in OTHERS {
                words[other] = w;
                assert_eq!(is_taken(&words.join(" "), ty), said.is_some_and(|s| s.iter().any(|x| x == w)), "{words:?}");
            }
        }
    }
}
