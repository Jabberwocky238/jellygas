//! A language that counts what its instructions cost, asks its runtime itself and never goes back to an interpreter: its machine code gives what its
//! interpreter gives, and leaves the same of the budget.

use core::convert::Infallible;

use jellygas::{Access, Backend, Binary, Code as Installed, Compare, Context, Flow, Graph, Here, Host, Isa, Language, Memory, Op, Rep, Source, Step, V};

#[derive(Debug)]
struct Stops;

impl Language for Stops {
    type Node = Infallible;
    type Func = ();
    type Object = ();
    type Assumption = ();
}

#[derive(Clone, Debug)]
enum I {
    Set(usize, u64),
    Add(usize, usize, usize),
    /// Stops where the divisor is 0.
    Div(usize, usize, usize),
    /// Through a word on the stack.
    Swap(usize, usize),
    /// The larger one, by a way that is seldom gone.
    Max(usize, usize),
    Jump(u32),
    IfLess(usize, usize, u32),
    Switch(usize, Vec<(u32, u32)>),
    Return(usize),
    Fail,
}

const REGISTERS: usize = 4;
/// The register that has how often the runtime was asked.
const ASKED: usize = 3;
const DIVIDED: u64 = 1 << 40;
const FAILED: u64 = 1 << 41;
const STOPPED: u64 = 1 << 42;
const BUDGET: i64 = 7;
const MOST: u64 = 12;

/// What the runtime has besides what machine code knows.
#[repr(C)]
struct Machine {
    context: Context,
    asked: u64,
}

// Gives a new budget, and how often it did; 0 when it was too often.
jellygas::native_fn! {
    fn ask(m: *mut Machine) -> u64 {
        let m = unsafe { &mut *m };
        m.context.budget += BUDGET;
        m.asked += 1;
        if m.asked > MOST { 0 } else { m.asked }
    }
}

jellygas::native_fn! {
    fn never(_: *mut Context) -> u64 {
        unreachable!("nothing goes back")
    }
}

struct Code(Vec<I>);

type At<'h> = Here<'h, Code>;

impl Code {
    fn bits(h: &mut At<'_>, x: u64) -> V {
        h.push(Op::Bits(x), Rep::I64)
    }

    /// What the interpreter does from `pc` on; the budget that is left.
    fn interpret(&self, mut pc: u32, a: u64, b: u64) -> (u64, i64) {
        let mut r = [a, b, 5, 0];
        let mut m = Machine { context: Context::new(BUDGET), asked: 0 };
        let mut entered = true;
        loop {
            if entered && m.context.budget <= 0 {
                r[ASKED] = ask(&raw mut m);
                if r[ASKED] == 0 {
                    return (STOPPED, m.context.budget);
                }
            }
            m.context.budget -= i64::from(self.price(pc));
            let mut to = pc + 1;
            match self.0[pc as usize] {
                I::Set(d, x) => r[d] = x,
                I::Add(d, a, b) => r[d] = r[a].wrapping_add(r[b]),
                I::Div(d, a, b) if r[b] != 0 => r[d] = r[a] / r[b],
                I::Div(..) => return (DIVIDED, m.context.budget),
                I::Swap(a, b) => r.swap(a, b),
                I::Max(d, a) => r[d] = r[d].max(r[a]),
                I::Jump(t) => to = t,
                I::IfLess(a, b, t) if r[a] < r[b] => to = t,
                I::IfLess(..) => {}
                I::Switch(a, ref runs) => to = runs.iter().rev().find(|x| u64::from(x.0) <= r[a] & 0xFFFF_FFFF).expect("the first is from 0").1,
                I::Return(a) => return (r[a], m.context.budget),
                I::Fail => return (FAILED, m.context.budget),
            }
            entered = to <= pc;
            pc = to;
        }
    }

    /// Where a way goes back to.
    fn heads(&self) -> Vec<u32> {
        let mut heads: Vec<u32> = (0..).zip(&self.0).flat_map(|(pc, _)| self.step(pc).targets.into_iter().filter(move |&t| t <= pc)).collect();
        heads.sort_unstable();
        heads.dedup();
        heads
    }
}

impl Source for Code {
    type Language = Stops;
    type Fact = Infallible;

    fn func(&self) {}

    fn instructions(&self) -> usize {
        self.0.len()
    }

    fn registers(&self) -> usize {
        REGISTERS
    }

    fn step(&self, pc: u32) -> Step {
        let (reads, writes, targets, next) = match self.0[pc as usize] {
            I::Set(d, _) => (vec![], vec![d], vec![], true),
            I::Add(d, a, b) | I::Div(d, a, b) => (vec![a, b], vec![d], vec![], true),
            I::Swap(a, b) => (vec![a, b], vec![a, b], vec![], true),
            I::Max(d, a) => (vec![d, a], vec![d], vec![], true),
            I::Jump(t) => (vec![], vec![], vec![t], false),
            I::IfLess(a, b, t) => (vec![a, b], vec![], vec![t], true),
            I::Switch(a, ref runs) => (vec![a], vec![], runs.iter().map(|x| x.1).collect(), false),
            I::Return(a) => (vec![a], vec![], vec![], false),
            I::Fail => (vec![], vec![], vec![], false),
        };
        Step { reads, writes, targets, seldom: Vec::new(), next }
    }

    fn enter(&self, h: &mut At<'_>) -> Result<(), String> {
        for r in (0..REGISTERS).filter(|&r| h.is_live(r)).collect::<Vec<_>>() {
            let v = match r {
                0 => h.push(Op::Param(1), Rep::I64),
                1 => h.push(Op::Param(2), Rep::I64),
                r => Self::bits(h, if r == 2 { 5 } else { 0 }),
            };
            h.set(r, v);
        }
        Ok(())
    }

    fn enter_inlined(&self, _: &mut At<'_>, _: &[V]) -> Result<(), String> {
        Err("there are no calls".into())
    }

    fn is_entered(&self, h: &mut At<'_>) -> Result<V, String> {
        let (at, me) = (h.push(Op::Param(3), Rep::I64), Self::bits(h, h.pc().into()));
        Ok(h.push(Op::Compare(Compare::Eq, at, me), Rep::Bool))
    }

    fn price(&self, pc: u32) -> u32 {
        1 + pc % 3
    }

    fn toll(&self) -> u32 {
        0
    }

    fn poll(&self, h: &mut At<'_>) -> Result<(), String> {
        let (left, zero) = (h.push(Op::Budget, Rep::I64), Self::bits(h, 0));
        let some = h.push(Op::Compare(Compare::Lt, zero, left), Rep::Bool);
        h.unless(some, |h| {
            let (f, cx) = (Self::bits(h, ask as *const () as u64), h.push(Op::Param(0), Rep::I64));
            let asked = h.push(Op::Call(f, vec![cx], Memory::ALL, None), Rep::I64);
            let zero = Self::bits(h, 0);
            let on = h.push(Op::Compare(Compare::Ne, asked, zero), Rep::Bool);
            h.return_unless(on, |h| Ok(Self::bits(h, STOPPED)))?;
            if h.is_live(ASKED) {
                h.set(ASKED, asked);
            }
            Ok(())
        })
    }

    fn stop(&self, h: &mut At<'_>, why: u64) -> Result<V, String> {
        Ok(Self::bits(h, why))
    }

    fn translate(&self, h: &mut At<'_>) -> Result<Flow<Self>, String> {
        match self.0[h.pc() as usize] {
            I::Set(d, x) => {
                let v = Self::bits(h, x);
                h.set(d, v);
            }
            I::Add(d, a, b) => {
                let v = h.push(Op::Binary(Binary::Add, h.get(a), h.get(b)), Rep::I64);
                h.set(d, v);
            }
            I::Div(d, a, b) => {
                let zero = Self::bits(h, 0);
                let none = h.push(Op::Compare(Compare::Eq, h.get(b), zero), Rep::Bool);
                h.stop_if(none, DIVIDED)?;
                let v = h.push(Op::Binary(Binary::DivU, h.get(a), h.get(b)), Rep::I64);
                h.set(d, v);
            }
            I::Swap(a, b) => {
                h.reserve(2);
                let place = h.push(Op::Reserved(1), Rep::I64);
                h.push(Op::Store(Access::WORD, place, 0, h.get(a)), Rep::None);
                h.set(a, h.get(b));
                let v = h.push(Op::Load(Access::WORD, place, 0), Rep::I64);
                h.set(b, v);
            }
            I::Max(d, a) => {
                let more = h.push(Op::Compare(Compare::LeU, h.get(a), h.get(d)), Rep::Bool);
                h.unless(more, |h| {
                    h.set(d, h.get(a));
                    Ok(())
                })?;
            }
            I::Jump(t) => return Ok(Flow::Jump(t)),
            I::IfLess(a, b, t) => {
                let c = h.push(Op::Compare(Compare::LtU, h.get(a), h.get(b)), Rep::Bool);
                return Ok(Flow::Branch(c, t, h.pc() + 1));
            }
            I::Switch(a, ref runs) => {
                let x = h.push(Op::Convert(jellygas::Convert::Bits, h.get(a)), Rep::I32);
                return Ok(Flow::Switch(x, runs.clone()));
            }
            I::Return(a) => return Ok(Flow::Return(h.get(a))),
            I::Fail => {
                h.stop(FAILED)?;
                return Ok(Flow::End);
            }
        }
        Ok(Flow::Next)
    }
}

struct Compiler {
    backend: Backend,
    host: Host,
}

impl Default for Compiler {
    fn default() -> Self {
        Self { backend: Isa::default().backend(), host: Host { resume: never as *const () as usize, poll: never as *const () as usize, first: 0, values: <Context>::AT } }
    }
}

impl Compiler {
    /// Compiles what is entered at `starts` and checks it at each of them.
    fn agree(&self, code: &Code, starts: &[u32]) {
        let mut g = Graph::build_from(code, starts).unwrap_or_else(|e| panic!("{e}: {:?}", code.0));
        g.optimize();
        let mut installed = Installed::new().expect("memory for code");
        let made = self.backend.compile(&g, "f", 4, &self.host).unwrap_or_else(|e| panic!("{e}: {:?}", code.0));
        assert!(made.exits().is_empty(), "nothing goes back");
        let entry = installed.install(made).expect("installed");
        let run: jellygas::native_fn!(fn(*mut Machine, u64, u64, u64) -> u64) = unsafe { core::mem::transmute(entry) };
        for &start in starts {
            for (a, b) in [(0, 0), (1, 9), (30, 4)] {
                let (want, left) = code.interpret(start, a, b);
                let mut m = Machine { context: Context::new(BUDGET), asked: 0 };
                assert_eq!(run(&raw mut m, a, b, start.into()), want, "from {start} of {a}, {b}: {:?}", code.0);
                // A division that stops charges its whole block
                if want == DIVIDED {
                    assert!(m.context.budget <= left);
                } else {
                    assert_eq!(m.context.budget, left, "from {start} of {a}, {b}: {:?}", code.0);
                }
            }
        }
    }
}

#[test]
fn each_way_out_gives_and_charges_what_the_interpreter_does() {
    let c = Compiler::default();
    let run = |code: Vec<I>| c.agree(&Code(code), &[0]);
    run(vec![I::Add(0, 0, 1), I::Swap(0, 1), I::Max(0, 1), I::Return(0)]);
    run(vec![I::Div(0, 0, 1), I::Div(0, 0, 2), I::Return(0)]);
    run(vec![I::IfLess(0, 1, 2), I::Fail, I::Return(ASKED)]);
    // Until the runtime has had enough
    run(vec![I::Add(0, 0, 2), I::Jump(0)]);
    // It has other values than the loop was entered with
    run(vec![I::Set(2, 1), I::Add(0, 0, 2), I::Max(1, ASKED), I::IfLess(0, 1, 1), I::Add(0, 0, ASKED), I::Return(0)]);
    run(vec![I::Switch(0, vec![(0, 1), (1, 2), (2, 1), (5, 3), (31, 2)]), I::Return(1), I::Fail, I::Return(2)]);
}

#[test]
fn one_end_serves_what_stops_for_the_same_reason() {
    let ends = |code: Vec<I>| {
        let g = Graph::build(&Code(code), 0).expect("a graph");
        g.blocks().flat_map(|(_, b)| b.insts()).filter(|&&v| matches!(g.inst(v).op, Op::Bits(DIVIDED))).count()
    };
    assert_eq!(ends(vec![I::Div(0, 0, 1), I::Div(0, 0, 2), I::Return(0)]), 1);
    assert_eq!(ends(vec![I::Div(0, 0, 1), I::IfLess(0, 1, 2), I::Div(0, 0, 2), I::Return(0)]), 2, "they charge other blocks");
}

#[test]
fn code_is_entered_at_each_of_its_loops() {
    // An inner loop, which its outer one would have to be gone through to get to
    let code = Code(vec![I::Set(2, 1), I::Add(0, 0, 2), I::Add(1, 1, 2), I::IfLess(1, 2, 2), I::Max(1, 0), I::IfLess(0, ASKED, 1), I::Return(1)]);
    let heads = code.heads();
    assert_eq!(heads, [1, 2]);
    Compiler::default().agree(&code, &heads);
    assert!(Graph::build_from(&code, &[]).is_err());
}

#[test]
fn what_is_not_reserved_has_no_address() {
    let mut g: Graph<Stops> = Graph::default();
    g.reserve(2);
    let v = g.push(0, Op::Reserved(2), Rep::I64);
    g.push(0, Op::Return(v), Rep::None);
    let c = Compiler::default();
    assert!(c.backend.compile(&g, "f", 1, &c.host).is_err());
    g.reserve(3);
    assert!(c.backend.compile(&g, "f", 1, &c.host).is_ok());
}

/// Of what is reserved the last word, which is written and read.
fn reserving(words: u32) -> Graph<Stops> {
    let mut g: Graph<Stops> = Graph::default();
    g.reserve(words);
    let (at, x) = (g.push(0, Op::Reserved(words - 1), Rep::I64), g.push(0, Op::Bits(7), Rep::I64));
    g.push(0, Op::Store(Access::WORD, at, 0, x), Rep::None);
    let v = g.push(0, Op::Load(Access::WORD, at, 0), Rep::I64);
    g.push(0, Op::Return(v), Rep::None);
    g
}

/// The stack of a thread on Windows grows page by page, which the code does not see to.
#[test]
fn a_frame_of_a_page_is_refused_on_windows() {
    let c = Compiler::default();
    assert!(c.backend.compile(&reserving(256), "f", 1, &c.host).is_ok());
    assert_eq!(c.backend.compile(&reserving(1024), "f", 1, &c.host).is_err(), cfg!(windows));
}

struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 >> 8).expect("64 bits") % n
    }

    fn code(&mut self) -> Code {
        let n = 3 + self.below(10);
        let to = |me: &mut Self| u32::try_from(me.below(n)).expect("a few");
        let mut code: Vec<I> = Vec::new();
        for _ in 1..n {
            let [a, b, d] = core::array::from_fn(|_| self.below(REGISTERS));
            code.push(match self.below(16) {
                0..3 => I::Set(d, self.below(12) as u64),
                3..6 => I::Add(d, a, b),
                6..8 => I::Div(d, a, b),
                8 => I::Swap(a, b),
                9 | 10 => I::Max(d, a),
                11 => I::Jump(to(self)),
                12..14 => I::IfLess(a, b, to(self)),
                14 => {
                    let more = 1 + self.below(6);
                    I::Switch(a, (0..more).map(|i| (u32::try_from(i * i).expect("a few"), to(self))).collect())
                }
                _ => I::Fail,
            });
        }
        code.push(I::Return(self.below(REGISTERS)));
        Code(code)
    }
}

#[test]
fn random_code_does_what_the_interpreter_does() {
    std::thread::scope(|s| {
        for seed in 1..=4 {
            s.spawn(move || {
                let (c, mut random) = (Compiler::default(), Random(0x9E37_79B9_7F4A_7C15_u64.wrapping_mul(seed)));
                for _ in 0..150 {
                    let code = random.code();
                    c.agree(&code, &[0]);
                    let heads = code.heads();
                    if !heads.is_empty() {
                        c.agree(&code, &heads);
                    }
                }
            });
        }
    });
}
