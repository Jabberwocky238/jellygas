//! Graphs as machine code: what runs does what the graph says, and what does not hold goes back with the right values.

#![allow(clippy::cast_possible_truncation, clippy::cast_possible_wrap, clippy::cast_precision_loss, clippy::cast_sign_loss, clippy::float_cmp, reason = "bits at every type are what is tested")]

use core::cell::RefCell;

use jellygas::{
    Access, B, Backend, Binary, Code as Installed, Compare, Context, Convert, Effect, Frame, FrameState, Fs, Graph, Host, Isa, Language, Left, Loop, Memory, Node, Op, Overflowing, Rep, Slot, Unary, V,
};

#[derive(Debug)]
struct Toy;

/// An integer is a word with its lowest bit set.
#[derive(Clone, Debug)]
enum ToyNode {
    Untag(V, Fs),
    /// Twice a word; the runtime can tell it from the word.
    Twice(V),
    /// The sum of two tagged words by a function of the runtime, unless both are integers.
    Sum(V, V, Fs),
}

impl Node for ToyNode {
    fn operands(&self, f: &mut dyn FnMut(V)) {
        match self {
            ToyNode::Untag(a, _) | ToyNode::Twice(a) => f(*a),
            ToyNode::Sum(a, b, _) => {
                f(*a);
                f(*b);
            }
        }
    }

    fn operands_mut(&mut self, f: &mut dyn FnMut(&mut V)) {
        match self {
            ToyNode::Untag(a, _) | ToyNode::Twice(a) => f(a),
            ToyNode::Sum(a, b, _) => {
                f(a);
                f(b);
            }
        }
    }

    fn frame_state(&self) -> Option<Fs> {
        if let ToyNode::Untag(_, fs) | ToyNode::Sum(.., fs) = self { Some(*fs) } else { None }
    }

    fn effect(&self) -> Effect {
        if let ToyNode::Twice(_) = self { Effect::Pure } else { Effect::Write(Memory::ALL) }
    }

    fn saved(&self) -> Option<V> {
        if let ToyNode::Twice(a) = self { Some(*a) } else { None }
    }
}

impl Language for Toy {
    type Node = ToyNode;
    type Func = ();
    type Object = ();
    type Assumption = ();
}

type G = Graph<Toy>;

const RESUMED: u64 = 0xDEAD;
const FIRST: u64 = 7;

thread_local! {
    static ASKED: RefCell<(usize, u64)> = const { RefCell::new((0, 0)) };
}

jellygas::native_fn! {
    fn resume(_: *mut Context) -> u64 {
        RESUMED
    }
}

// Counts the polls; answers what the test wants, with a new budget.
jellygas::native_fn! {
    fn poll(cx: *mut Context) -> u64 {
        unsafe { (*cx).budget = 10 };
        ASKED.with_borrow_mut(|a| {
            a.0 += 1;
            a.1
        })
    }
}

jellygas::native_fn! {
    fn slow_sum(a: u64, b: u64) -> u64 {
        a.wrapping_mul(1000).wrapping_add(b)
    }
}

// Ten times the word; throws for an odd one, which the word at an address tells.
jellygas::native_fn! {
    fn odd_throws(_: *mut Context, thrown: *mut u64, x: u64) -> u64 {
        unsafe { *thrown = x & 1 };
        x * 10
    }
}

// Runs the machine code at an address with the word, and catches what comes out of it when that has the bit 2.
jellygas::native_fn! {
    fn nested(cx: *mut Context, thrown: *mut u64, at: u64, x: u64) -> u64 {
        let f: jellygas::native_fn!(fn(*mut Context, u64, u64) -> u64) = unsafe { core::mem::transmute(at as usize as *const u8) };
        let gives = f(cx, x, 0);
        if x & 2 != 0 {
            unsafe { *thrown = 0 };
        }
        gives
    }
}

struct Code {
    cx: Box<Context>,
    installed: Installed,
    at: *const u8,
}

impl Code {
    fn host() -> Host {
        Host { resume: resume as *const () as usize, poll: poll as *const () as usize, first: FIRST, values: <Context>::AT }
    }

    fn new(g: &G) -> Self {
        thread_local! {
            static BACKEND: Backend = Isa::default().backend();
        }
        let made = BACKEND.with(|b| b.compile(g, "f", 3, &Self::host())).unwrap_or_else(|e| panic!("{e}\n{}", g.dump()));
        let mut installed = Installed::new().expect("a code cache");
        let at = installed.install(made).expect("memory");
        Self { cx: Box::new(Context::new(1_000_000)), installed, at }
    }

    fn run(&mut self, a: u64, b: u64) -> u64 {
        let f: jellygas::native_fn!(fn(*mut Context, u64, u64) -> u64) = unsafe { core::mem::transmute(self.at) };
        f(&raw mut *self.cx, a, b)
    }

    /// The exit it left by, and what the interpreter would find in the slots of its frame.
    fn left(&self, g: &G) -> (V, Vec<Option<(u64, Rep)>>) {
        let left = self.exit();
        let slots = g.state(left.exit.state).frames[0].slots.iter().map(|s| if let Slot::Value(v) = s { left.word(&self.cx, *v) } else { None }).collect();
        (left.exit.inst, slots)
    }

    fn exit(&self) -> Left<'_> {
        self.installed.left(&self.cx).expect("an exit")
    }
}

fn state(g: &mut G, slots: &[V]) -> Fs {
    let slots = slots.iter().map(|&v| Slot::Value(v)).collect();
    g.add_state(FrameState { frames: vec![Frame { func: (), pc: 0, ret: None, slots }], ..FrameState::default() })
}

const REPS: [Rep; 4] = [Rep::I32, Rep::I64, Rep::F32, Rep::F64];

fn is_float(rep: Rep) -> bool {
    matches!(rep, Rep::F32 | Rep::F64)
}

fn samples(rep: Rep) -> Vec<u64> {
    let ints = [0, 1, 2, 7, 31, 33, 255, 0x8000, 0x7FFF_FFFF, 0x8000_0000, 0xFFFF_FFFF, i64::MAX.cast_unsigned(), 1 << 63, u64::MAX, 0x0123_4567_89AB_CDEF];
    let floats = [0.0, -0.0, 1.0, -1.5, 2.5, 3.5, 0.1, 1e10, -1e10, 1e30, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, 2_147_483_647.0, -2_147_483_648.0, 1.8e19];
    match rep {
        Rep::I32 => ints.iter().map(|x| x & 0xFFFF_FFFF).collect(),
        Rep::F32 => floats.iter().map(|x| u64::from((*x as f32).to_bits())).collect(),
        Rep::F64 => floats.iter().map(|x| x.to_bits()).collect(),
        _ => ints.to_vec(),
    }
}

fn unary_code(from: Rep, op: impl FnOnce(V) -> Op<ToyNode>, to: Rep) -> Code {
    let mut g = G::default();
    let a = g.push(0, Op::Param(1), from);
    let x = g.push(0, op(a), to);
    g.push(0, Op::Return(x), Rep::None);
    Code::new(&g)
}

fn binary_code(from: Rep, op: impl FnOnce(V, V) -> Op<ToyNode>, to: Rep) -> Code {
    let mut g = G::default();
    let (a, b) = (g.push(0, Op::Param(1), from), g.push(0, Op::Param(2), from));
    let x = g.push(0, op(a, b), to);
    g.push(0, Op::Return(x), Rep::None);
    Code::new(&g)
}

/// Every NaN is one: which one comes out of arithmetic is not promised.
fn same(rep: Rep, a: u64, b: u64) -> bool {
    let nan = |x: u64| match rep {
        Rep::F32 => f32::from_bits(x as u32).is_nan(),
        Rep::F64 => f64::from_bits(x).is_nan(),
        _ => false,
    };
    a == b || nan(a) && nan(b)
}

fn binary_want(op: Binary, rep: Rep, a: u64, b: u64) -> Option<u64> {
    use Binary as O;
    Some(match rep {
        Rep::I32 => {
            let (x, y, u, v) = (a as i32, b as i32, a as u32, b as u32);
            u64::from(match op {
                O::Add => u.wrapping_add(v),
                O::Sub => u.wrapping_sub(v),
                O::Mul => u.wrapping_mul(v),
                O::Div => x.checked_div(y)?.cast_unsigned(),
                O::DivU => u.checked_div(v)?,
                O::Rem => x.checked_rem(y)?.cast_unsigned(),
                O::RemU => u.checked_rem(v)?,
                O::And => u & v,
                O::Or => u | v,
                O::Xor => u ^ v,
                O::Shl => u.wrapping_shl(v),
                O::Shr => x.wrapping_shr(v).cast_unsigned(),
                O::ShrU => u.wrapping_shr(v),
                O::Rotl => u.rotate_left(v % 32),
                O::Rotr => u.rotate_right(v % 32),
                O::Min => x.min(y).cast_unsigned(),
                O::Max => x.max(y).cast_unsigned(),
                O::CopySign => return None,
            })
        }
        Rep::I64 => {
            let (x, y) = (a.cast_signed(), b.cast_signed());
            match op {
                O::Add => a.wrapping_add(b),
                O::Sub => a.wrapping_sub(b),
                O::Mul => a.wrapping_mul(b),
                O::Div => x.checked_div(y)?.cast_unsigned(),
                O::DivU => a.checked_div(b)?,
                O::Rem => x.checked_rem(y)?.cast_unsigned(),
                O::RemU => a.checked_rem(b)?,
                O::And => a & b,
                O::Or => a | b,
                O::Xor => a ^ b,
                O::Shl => a.wrapping_shl(b as u32),
                O::Shr => x.wrapping_shr(b as u32).cast_unsigned(),
                O::ShrU => a.wrapping_shr(b as u32),
                O::Rotl => a.rotate_left((b % 64) as u32),
                O::Rotr => a.rotate_right((b % 64) as u32),
                O::Min => x.min(y).cast_unsigned(),
                O::Max => x.max(y).cast_unsigned(),
                O::CopySign => return None,
            }
        }
        Rep::F32 => u64::from((float_want(op, f64::from(f32::from_bits(a as u32)), f64::from(f32::from_bits(b as u32)))? as f32).to_bits()),
        _ => float_want(op, f64::from_bits(a), f64::from_bits(b))?.to_bits(),
    })
}

/// In `f64`, whose one operation rounded to `f32` is what `f32`'s gives.
fn float_want(op: Binary, x: f64, y: f64) -> Option<f64> {
    let least = |x: f64, y: f64| {
        if x.is_nan() || y.is_nan() {
            f64::NAN
        } else if x < y || x == y && x.is_sign_negative() {
            x
        } else {
            y
        }
    };
    Some(match op {
        Binary::Add => x + y,
        Binary::Sub => x - y,
        Binary::Mul => x * y,
        Binary::Div => x / y,
        Binary::Min => least(x, y),
        Binary::Max => -least(-x, -y),
        Binary::CopySign => x.copysign(y),
        _ => return None,
    })
}

#[test]
fn binary_operations() {
    use Binary::{Add, And, CopySign, Div, DivU, Max, Min, Mul, Or, Rem, RemU, Rotl, Rotr, Shl, Shr, ShrU, Sub, Xor};
    for op in [Add, Sub, Mul, Div, DivU, Rem, RemU, And, Or, Xor, Shl, Shr, ShrU, Rotl, Rotr, Min, Max, CopySign] {
        for rep in REPS {
            let known = if is_float(rep) { float_want(op, 1.0, 1.0).is_some() } else { op != CopySign };
            if !known {
                continue;
            }
            let mut code = binary_code(rep, |a, b| Op::Binary(op, a, b), rep);
            for a in samples(rep) {
                for b in samples(rep) {
                    let Some(want) = binary_want(op, rep, a, b) else { continue };
                    let got = code.run(a, b);
                    assert!(same(rep, got, want), "{op:?} {rep:?} {a:#x} {b:#x}: {got:#x}, not {want:#x}");
                }
            }
        }
    }
}

#[test]
fn a_shift_by_a_constant_is_modulo_the_width() {
    for (op, k, want) in [(Binary::Shl, 33, 0x246), (Binary::Rotr, 36, 0x3000_0012), (Binary::Rotl, 4, 0x1230)] {
        let mut g = G::default();
        let (a, k) = (g.push(0, Op::Param(1), Rep::I32), g.push(0, Op::Bits(k), Rep::I32));
        let x = g.push(0, Op::Binary(op, a, k), Rep::I32);
        g.push(0, Op::Return(x), Rep::None);
        assert_eq!(Code::new(&g).run(0x123, 0), want, "{op:?}");
    }
}

#[test]
fn comparisons() {
    use Compare::{Eq, Le, LeU, Lt, LtU, Ne};
    for op in [Eq, Ne, Lt, LtU, Le, LeU] {
        for rep in REPS {
            if is_float(rep) && matches!(op, LtU | LeU) {
                continue;
            }
            let mut code = binary_code(rep, |a, b| Op::Compare(op, a, b), Rep::Bool);
            for a in samples(rep) {
                for b in samples(rep) {
                    let order = match rep {
                        Rep::I32 => Some((a as i32).cmp(&(b as i32))),
                        Rep::I64 => Some(a.cast_signed().cmp(&b.cast_signed())),
                        Rep::F32 => f32::from_bits(a as u32).partial_cmp(&f32::from_bits(b as u32)),
                        _ => f64::from_bits(a).partial_cmp(&f64::from_bits(b)),
                    };
                    let want = match op {
                        Eq => order.is_some_and(core::cmp::Ordering::is_eq),
                        Ne => order.is_none_or(core::cmp::Ordering::is_ne),
                        Lt => order.is_some_and(core::cmp::Ordering::is_lt),
                        Le => order.is_some_and(core::cmp::Ordering::is_le),
                        LtU => a < b,
                        LeU => a <= b,
                    };
                    assert_eq!(code.run(a, b), u64::from(want), "{op:?} {rep:?} {a:#x} {b:#x}");
                }
            }
        }
    }
}

#[test]
fn unary_operations() {
    use Unary::{Abs, Ceil, Clz, Ctz, Floor, Nearest, Neg, Popcnt, Sext8, Sext16, Sext32, Sqrt, Trunc};
    for op in [Neg, Abs, Sqrt, Ceil, Floor, Trunc, Nearest, Clz, Ctz, Popcnt, Sext8, Sext16, Sext32] {
        for rep in REPS {
            let of_float = matches!(op, Sqrt | Ceil | Floor | Trunc | Nearest);
            if !matches!(op, Neg | Abs) && of_float != is_float(rep) {
                continue;
            }
            let mut code = unary_code(rep, |a| Op::Unary(op, a), rep);
            for a in samples(rep) {
                let want = if is_float(rep) {
                    let x = if rep == Rep::F32 { f64::from(f32::from_bits(a as u32)) } else { f64::from_bits(a) };
                    let y = match op {
                        Neg => -x,
                        Abs => x.abs(),
                        Sqrt => x.sqrt(),
                        Ceil => x.ceil(),
                        Floor => x.floor(),
                        Trunc => x.trunc(),
                        _ => x.round_ties_even(),
                    };
                    if rep == Rep::F32 { u64::from((y as f32).to_bits()) } else { y.to_bits() }
                } else {
                    let wide = rep == Rep::I64;
                    let x = if wide { a.cast_signed() } else { i64::from(a as i32) };
                    let y = match op {
                        Neg => x.wrapping_neg(),
                        Abs => x.wrapping_abs(),
                        Clz => i64::from(if wide { a.leading_zeros() } else { (a as u32).leading_zeros() }),
                        Ctz => i64::from(if wide { a.trailing_zeros() } else { (a as u32).trailing_zeros() }),
                        Popcnt => i64::from(a.count_ones()),
                        Sext8 => i64::from(a as i8),
                        Sext16 => i64::from(a as i16),
                        _ => i64::from(a as i32),
                    };
                    if wide { y.cast_unsigned() } else { u64::from(y as u32) }
                };
                let got = code.run(a, 0);
                assert!(same(rep, got, want), "{op:?} {rep:?} {a:#x}: {got:#x}, not {want:#x}");
            }
        }
    }
}

#[test]
fn conversions() {
    let check = |op: Convert, from: Rep, to: Rep, want: &dyn Fn(u64) -> u64| {
        let mut code = unary_code(from, |a| Op::Convert(op, a), to);
        for a in samples(from) {
            let (got, want) = (code.run(a, 0), want(a));
            assert!(same(to, got, want), "{op:?} {from:?} {to:?} {a:#x}: {got:#x}, not {want:#x}");
        }
    };
    let single = |x: u64| f32::from_bits(x as u32);
    let bits = |x: f32| u64::from(x.to_bits());
    check(Convert::Bits, Rep::I64, Rep::I32, &|x| x & 0xFFFF_FFFF);
    check(Convert::Bits, Rep::I32, Rep::I64, &|x| x);
    check(Convert::Bits, Rep::I64, Rep::F64, &|x| x);
    check(Convert::Bits, Rep::F32, Rep::I32, &|x| x);
    check(Convert::Bits, Rep::I32, Rep::Bool, &|x| x & 1);
    check(Convert::Sext, Rep::I32, Rep::I64, &|x| i64::from(x as i32).cast_unsigned());
    check(Convert::IntToFloat, Rep::I32, Rep::F64, &|x| f64::from(x as i32).to_bits());
    check(Convert::IntToFloat, Rep::I64, Rep::F32, &|x| bits(x.cast_signed() as f32));
    check(Convert::UintToFloat, Rep::I32, Rep::F32, &|x| bits(x as u32 as f32));
    check(Convert::UintToFloat, Rep::I64, Rep::F64, &|x| (x as f64).to_bits());
    check(Convert::Float, Rep::F64, Rep::F32, &|x| bits(f64::from_bits(x) as f32));
    check(Convert::Float, Rep::F32, Rep::F64, &|x| f64::from(single(x)).to_bits());
    check(Convert::FloatToInt, Rep::F64, Rep::I32, &|x| u64::from((f64::from_bits(x) as i32).cast_unsigned()));
    check(Convert::FloatToInt, Rep::F32, Rep::I64, &|x| (single(x) as i64).cast_unsigned());
    check(Convert::FloatToUint, Rep::F64, Rep::I64, &|x| f64::from_bits(x) as u64);
    check(Convert::FloatToUint, Rep::F32, Rep::I32, &|x| u64::from(single(x) as u32));
}

#[test]
fn arithmetic_that_does_not_fit_goes_back_and_the_rest_does_not() {
    use Overflowing::{Add, Mul, Sub};
    for (op, rep) in [(Add, Rep::I32), (Sub, Rep::I32), (Mul, Rep::I32), (Add, Rep::I64), (Sub, Rep::I64), (Mul, Rep::I64)] {
        let mut g = G::default();
        let (a, b) = (g.push(0, Op::Param(1), rep), g.push(0, Op::Param(2), rep));
        let fs = state(&mut g, &[b, a]);
        let x = g.push(0, Op::Overflowing(op, a, b, fs), rep);
        g.push(0, Op::Return(x), Rep::None);
        let mut code = Code::new(&g);
        for p in samples(rep) {
            for q in samples(rep) {
                let fits = if rep == Rep::I32 {
                    let (p, q) = (p as i32, q as i32);
                    let r = match op {
                        Add => p.checked_add(q),
                        Sub => p.checked_sub(q),
                        Mul => p.checked_mul(q),
                    };
                    r.map(|r| u64::from(r.cast_unsigned()))
                } else {
                    let (p, q) = (p.cast_signed(), q.cast_signed());
                    let r = match op {
                        Add => p.checked_add(q),
                        Sub => p.checked_sub(q),
                        Mul => p.checked_mul(q),
                    };
                    r.map(i64::cast_unsigned)
                };
                code.cx.exit = 0;
                let got = code.run(p, q);
                if let Some(want) = fits {
                    assert_eq!((got, code.cx.exit), (want, 0), "{op:?} {rep:?} {p:#x} {q:#x}");
                } else {
                    assert_eq!(got, RESUMED, "{op:?} {rep:?} {p:#x} {q:#x}");
                    assert_eq!(code.left(&g), (x, vec![Some((q, rep)), Some((p, rep))]));
                }
            }
        }
    }
}

#[test]
fn an_exit_has_values_of_every_type_and_constants() {
    let mut g = G::default();
    let (n, w) = (g.push(0, Op::Param(1), Rep::I32), g.push(0, Op::Param(2), Rep::Word));
    let f = g.push(0, Op::Convert(Convert::IntToFloat, n), Rep::F64);
    let s = g.push(0, Op::Convert(Convert::Float, f), Rep::F32);
    let zero = g.push(0, Op::Bits(0), Rep::I32);
    let c = g.push(0, Op::Compare(Compare::Lt, n, zero), Rep::Bool);
    let fs = state(&mut g, &[f, s, c, w, zero]);
    let check = g.push(0, Op::Check(c, false, fs), Rep::None);
    g.push(0, Op::Return(w), Rep::None);
    let mut code = Code::new(&g);
    assert_eq!(code.run(5, 77), 77);
    let minus = u64::from((-5i32).cast_unsigned());
    assert_eq!(code.run(minus, 77), RESUMED);
    let want = [((-5f64).to_bits(), Rep::F64), (u64::from((-5f32).to_bits()), Rep::F32), (1, Rep::Bool), (77, Rep::Word), (0, Rep::I32)];
    assert_eq!(code.left(&g), (check, want.map(Some).to_vec()));
}

#[test]
fn memory_of_every_width() {
    let mut cells = [0u64; 4];
    let at = cells.as_mut_ptr() as u64;
    for (bytes, rep) in [(1, Rep::I32), (2, Rep::I32), (4, Rep::I32), (1, Rep::I64), (2, Rep::I64), (4, Rep::I64), (8, Rep::I64), (4, Rep::F32), (8, Rep::F64), (8, Rep::Word), (1, Rep::Bool)] {
        for signed in [false, true] {
            let access = Access { bytes, signed, ..Access::WORD };
            let mut g = G::default();
            let (p, x) = (g.push(0, Op::Param(1), Rep::I64), g.push(0, Op::Param(2), rep));
            g.push(0, Op::Store(access, p, 8, x), Rep::None);
            let y = g.push(0, Op::Load(access, p, 8), rep);
            g.push(0, Op::Return(y), Rep::None);
            cells = [u64::MAX; 4];
            let x = 0x8182_8384_8586_8788u64;
            let got = Code::new(&g).run(at, x);
            let cells = unsafe { core::ptr::read_volatile(&raw const cells) };
            if rep == Rep::Bool {
                assert_eq!((got, cells[1]), (0, u64::MAX - 0xFF), "{x:#x} is even");
                continue;
            }
            let width = u32::from(bytes) * 8;
            let mask = u64::MAX >> (64 - width);
            assert_eq!(cells, [u64::MAX, x & mask | !mask, u64::MAX, u64::MAX], "{bytes} {rep:?} touches nothing else");
            let whole = if matches!(rep, Rep::I32 | Rep::F32) { 32 } else { 64 };
            let narrow = signed && width < whole;
            let want = if narrow { (((x & mask) << (64 - width)).cast_signed() >> (64 - width)).cast_unsigned() } else { x & mask };
            assert_eq!(got, want & (u64::MAX >> (64 - whole)), "{bytes} {rep:?} {signed}");
        }
    }
}

/// The sum of `i * k` for `i` below `n`, and a poll each round, where `n` and `k` are what the code gets.
fn counting(g: &mut G) -> (V, [V; 3]) {
    let (header, body, end): (B, B, B) = (g.add_block(), g.add_block(), g.add_block());
    let (n, k) = (g.push(0, Op::Param(1), Rep::I32), g.push(0, Op::Param(2), Rep::I32));
    let (zero, one) = (g.push(0, Op::Bits(0), Rep::I32), g.push(0, Op::Bits(1), Rep::I32));
    let outside = state(g, &[zero, zero, k]);
    g.push(0, Op::Jump(header), Rep::None);
    let (i, sum) = (g.push_phi(header, vec![zero], Rep::I32), g.push_phi(header, vec![zero], Rep::I32));
    let more = g.push(header, Op::Compare(Compare::Lt, i, n), Rep::Bool);
    g.push(header, Op::Branch(more, body, end), Rep::None);
    let within = state(g, &[i, sum, k]);
    g.push(body, Op::Charge(1), Rep::None);
    let poll = g.push(body, Op::Poll(within), Rep::None);
    let even = g.push(body, Op::Compare(Compare::Ne, k, one), Rep::Bool);
    g.push(body, Op::Check(even, true, within), Rep::None);
    let ik = g.push(body, Op::Overflowing(Overflowing::Mul, i, k, within), Rep::I32);
    let next_sum = g.push(body, Op::Overflowing(Overflowing::Add, sum, ik, within), Rep::I32);
    let next = g.push(body, Op::Binary(Binary::Add, i, one), Rep::I32);
    g.push(body, Op::Jump(header), Rep::None);
    g.phi_mut(i).expect("a phi").push(next);
    g.phi_mut(sum).expect("a phi").push(next_sum);
    g.push(end, Op::Return(sum), Rep::None);
    g.add_loop(Loop { header, preheader: 0, state: outside });
    (poll, [i, sum, k])
}

#[test]
fn a_loop_runs_the_same_optimized_or_not_and_leaves_where_it_overflows() {
    for optimize in [false, true] {
        let mut g = G::default();
        counting(&mut g);
        if optimize {
            g.optimize();
            assert_eq!(g.hoisted().len(), 1, "the check of k");
        }
        let mut code = Code::new(&g);
        assert_eq!(code.run(0, 3), 0);
        assert_eq!(code.run(1000, 3), 3 * 499_500);
        assert_eq!(code.cx.exit, 0);
        // 2^30 * (0 + 1 + 2): the third round does not fit
        assert_eq!(code.run(1000, 1 << 30), RESUMED);
        let (_, slots) = code.left(&g);
        assert_eq!(slots, [Some((2, Rep::I32)), Some((1 << 30, Rep::I32)), Some((1 << 30, Rep::I32))]);
        // The check of k fails before the first round
        assert_eq!(code.run(1000, 1), RESUMED);
        assert_eq!(code.left(&g).1[..2], [Some((0, Rep::I32)); 2]);
        assert_eq!(code.exit().exit.was.is_some(), optimize, "it says where it was moved from");
    }
}

#[test]
fn a_poll_asks_when_the_budget_is_spent_and_leaves_when_told() {
    let mut g = G::default();
    let (poll, _) = counting(&mut g);
    let mut code = Code::new(&g);
    code.cx.budget = 10;
    ASKED.set((0, 0));
    assert_eq!(code.run(100, 2), 9900);
    assert_eq!(ASKED.take().0, 10);
    ASKED.set((0, 1));
    code.cx.budget = 5;
    assert_eq!(code.run(100, 2), RESUMED);
    assert_eq!(code.left(&g), (poll, vec![Some((4, Rep::I32)), Some((12, Rep::I32)), Some((2, Rep::I32))]));
    ASKED.set((0, 1));
    code.cx.budget = 1_000;
    assert_eq!(code.run(100, 2), 9900);
    assert_eq!(ASKED.take().0, 0, "nobody is asked while there is some left");
}

fn expand_toy(g: &mut G) {
    let one = |c: &mut jellygas::Cursor<'_, Toy>| c.push(Op::Bits(1), Rep::I64);
    let is_int = move |c: &mut jellygas::Cursor<'_, Toy>, w: V| {
        let bits = c.push(Op::Convert(Convert::Bits, w), Rep::I64);
        let one = one(c);
        let low = c.push(Op::Binary(Binary::And, bits, one), Rep::I64);
        c.push(Op::Convert(Convert::Bits, low), Rep::Bool)
    };
    g.expand(|n, c| match *n {
        ToyNode::Twice(_) => unreachable!("another test has it"),
        ToyNode::Untag(w, fs) => {
            let ok = is_int(c, w);
            c.push(Op::Check(ok, true, fs), Rep::None);
            let (bits, one) = (c.push(Op::Convert(Convert::Bits, w), Rep::I64), one(c));
            Some(c.push(Op::Binary(Binary::Shr, bits, one), Rep::I64))
        }
        ToyNode::Sum(a, b, _) => {
            let (x, y) = (is_int(c, a), is_int(c, b));
            let no = c.push(Op::Bits(0), Rep::Bool);
            let both = c.push(Op::Select(x, y, no), Rep::Bool);
            c.either(
                both,
                Rep::Word,
                |c| {
                    let one = c.push(Op::Bits(1), Rep::Word);
                    let a = c.push(Op::Binary(Binary::Sub, a, one), Rep::Word);
                    Some(c.push(Op::Binary(Binary::Add, a, b), Rep::Word))
                },
                |c| {
                    let f = c.push(Op::Bits(slow_sum as *const () as u64), Rep::I64);
                    Some(c.push(Op::Call(f, vec![a, b], Memory::ALL), Rep::Word))
                },
            )
        }
    });
}

#[test]
fn bits_there_and_back_are_the_value_unless_some_are_lost() {
    let backend = Isa::default().backend();
    let graph = |from: Rep, ways: &[Rep]| {
        let mut g = G::default();
        let a = g.push(0, Op::Param(1), from);
        let x = ways.iter().fold(a, |x, &rep| g.push(0, Op::Convert(Convert::Bits, x), rep));
        let twice = g.push(0, Op::Binary(Binary::Add, x, x), *ways.last().unwrap_or(&from));
        g.push(0, Op::Return(twice), Rep::None);
        g
    };
    let bytes = |g: &G| backend.compile(g, "f", 3, &Code::host()).expect("code").bytes().to_vec();
    for (from, ways) in [(Rep::F64, &[Rep::I64, Rep::F64][..]), (Rep::F64, &[Rep::Word, Rep::I64, Rep::F64]), (Rep::F32, &[Rep::I32, Rep::F32])] {
        let (direct, there) = (graph(from, &[]), graph(from, ways));
        assert_eq!(bytes(&direct), bytes(&there), "{from:?} {ways:?}");
        let (mut plain, mut round) = (Code::new(&direct), Code::new(&there));
        for x in samples(from) {
            assert!(same(from, plain.run(x, 0), round.run(x, 0)), "{from:?} {ways:?} {x:x}");
        }
    }
    // The high half does not come back
    let mut narrowed = Code::new(&graph(Rep::I64, &[Rep::I32, Rep::I64]));
    assert_eq!(narrowed.run(0x1_0000_0003, 0), 6);
}

#[test]
fn nodes_of_the_language_become_the_engines_also_where_a_block_is_split() {
    let mut g = G::default();
    let (left, join) = (g.add_block(), g.add_block());
    let (a, b) = (g.push(0, Op::Param(1), Rep::Word), g.push(0, Op::Param(2), Rep::Word));
    let fs = state(&mut g, &[a, b]);
    let sum = g.push(0, Op::Language(ToyNode::Sum(a, b, fs)), Rep::Word);
    // The sum of the sum: what stands for a node is read by the next one, and by a frame state
    let twice = g.push(0, Op::Language(ToyNode::Sum(sum, sum, fs)), Rep::Word);
    let read = state(&mut g, &[twice]);
    let zero = g.push(0, Op::Bits(0), Rep::Word);
    let c = g.push(0, Op::Compare(Compare::Eq, b, zero), Rep::Bool);
    g.push(0, Op::Branch(c, left, join), Rep::None);
    let other = g.push(left, Op::Bits(99), Rep::Word);
    g.push(left, Op::Jump(join), Rep::None);
    let phi = g.push_phi(join, vec![twice, other], Rep::Word);
    let n = g.push(join, Op::Language(ToyNode::Untag(phi, read)), Rep::I64);
    g.push(join, Op::Return(n), Rep::None);
    g.optimize();
    assert!(Isa::default().backend().compile(&g, "f", 3, &Code::host()).is_err_and(|e| e.contains("not expanded")));
    expand_toy(&mut g);
    g.verify().expect("a graph");
    g.optimize();
    g.verify().expect("a graph");
    let tag = |x: u64| x << 1 | 1;
    let mut code = Code::new(&g);
    assert_eq!(code.run(tag(20), tag(3)), 46);
    assert_eq!(code.run(tag(1), 0), 49, "the other way to the phi");
    // 2 is no integer, so the runtime adds; what it gives is even, so that fails too
    assert_eq!(code.run(2, 4), RESUMED);
    let first = slow_sum(2, 4);
    assert_eq!(code.left(&g).1, [Some((slow_sum(first, first), Rep::Word))]);
}

/// One more than what the function gives for the context, the address of its flag and these parameters; goes back when the flag is set after it.
fn calling(f: u64, thrown: *mut u64, params: &[u32]) -> (G, V) {
    let mut g = G::default();
    let (cx, flag) = (g.push(0, Op::Param(0), Rep::I64), g.push(0, Op::Bits(thrown as usize as u64), Rep::I64));
    let args: Vec<V> = params.iter().map(|&i| g.push(0, Op::Param(i), Rep::I64)).collect();
    let fs = state(&mut g, &args);
    let f = g.push(0, Op::Bits(f), Rep::I64);
    let call = g.push(0, Op::Call(f, [&[cx, flag], &args[..]].concat(), Memory::ALL), Rep::I64);
    let (x, zero) = (g.push(0, Op::Load(Access::WORD, flag, 0), Rep::I64), g.push(0, Op::Bits(0), Rep::I64));
    let fine = g.push(0, Op::Compare(Compare::Eq, x, zero), Rep::Bool);
    let check = g.push(0, Op::Check(fine, true, fs), Rep::None);
    g.note(check, 5);
    let one = g.push(0, Op::Bits(1), Rep::I64);
    let sum = g.push(0, Op::Binary(Binary::Add, call, one), Rep::I64);
    g.push(0, Op::Return(sum), Rep::None);
    g.verify().expect("a graph");
    (g, check)
}

#[test]
fn a_call_that_throws_goes_back_and_another_goes_on() {
    let mut flag = Box::new(0);
    let thrown = &raw mut *flag;
    let (g, check) = calling(odd_throws as *const () as u64, thrown, &[1]);
    let mut code = Code::new(&g);
    for x in [4, 7, 8, 9] {
        let gives = code.run(x, 0);
        let set = unsafe { *thrown };
        if x % 2 == 0 {
            assert_eq!((gives, set), (10 * x + 1, 0));
        } else {
            assert_eq!((gives, set), (RESUMED, 1), "who goes on finds it");
            assert_eq!((code.left(&g), code.exit().exit.why), ((check, vec![Some((x, Rep::I64))]), 5));
        }
    }
}

#[test]
fn a_call_a_node_becomes_says_why_it_goes_back() {
    let mut flag = Box::new(0);
    let thrown = &raw mut *flag;
    let mut g = G::default();
    let a = g.push(0, Op::Param(1), Rep::I64);
    let fs = state(&mut g, &[a]);
    let x = g.push(0, Op::Language(ToyNode::Untag(a, fs)), Rep::I64);
    g.push(0, Op::Return(x), Rep::None);
    g.expand(|n, c| {
        let ToyNode::Untag(a, fs) = *n else { return None };
        let [f, flag, zero] = [odd_throws as *const () as u64, thrown as usize as u64, 0].map(|x| c.push(Op::Bits(x), Rep::I64));
        let cx = c.push(Op::Param(0), Rep::I64);
        let call = c.push(Op::Call(f, vec![cx, flag, a], Memory::ALL), Rep::I64);
        let x = c.push(Op::Load(Access::WORD, flag, 0), Rep::I64);
        let fine = c.push(Op::Compare(Compare::Eq, x, zero), Rep::Bool);
        c.check(fine, true, fs, 9);
        Some(call)
    });
    let mut code = Code::new(&g);
    assert_eq!(code.run(4, 0), 40);
    assert_eq!((code.run(7, 0), code.exit().exit.why), (RESUMED, 9));
    assert_eq!(code.left(&g).1, [Some((7, Rep::I64))]);
}

#[test]
fn what_is_thrown_in_machine_code_below_reaches_the_code_above_unless_it_is_caught_between() {
    let mut flag = Box::new(0);
    let thrown = &raw mut *flag;
    let inner = Code::new(&calling(odd_throws as *const () as u64, thrown, &[1]).0);
    let (g, check) = calling(nested as *const () as u64, thrown, &[2, 1]);
    let mut code = Code::new(&g);
    let at = inner.at as usize as u64;
    // Again after each: nothing is left of it
    for _ in 0..2 {
        for (x, gives, set, why) in [(4, 42, 0, "nothing is thrown"), (3, RESUMED + 1, 0, "the inner code goes back, and the outer goes on"), (5, RESUMED, 1, "both go back")] {
            assert_eq!((code.run(x, at), unsafe { *thrown }), (gives, set), "{why}");
        }
        assert_eq!(code.left(&g), (check, vec![Some((at, Rep::I64)), Some((5, Rep::I64))]));
    }
}

#[test]
fn there_is_room_from_the_floor_up() {
    let mut word = Box::new(0u64);
    let floor = &raw mut *word;
    let mut g = G::default();
    g.reserve(1);
    let (at, p) = (g.push(0, Op::Reserved(0), Rep::I64), g.push(0, Op::Bits(floor as usize as u64), Rep::I64));
    let least = g.push(0, Op::Load(Access::WORD, p, 0), Rep::I64);
    let room = g.push(0, Op::Compare(Compare::LeU, least, at), Rep::Bool);
    let room = g.push(0, Op::Convert(Convert::Bits, room), Rep::I64);
    // The address of words has its low bits clear
    let both = g.push(0, Op::Binary(Binary::Or, at, room), Rep::I64);
    g.push(0, Op::Return(both), Rep::None);
    let mut code = Code::new(&g);
    let mut frame = 0;
    for (round, off) in [0, -8, -1, 0, 1, 8].into_iter().enumerate() {
        unsafe { *floor = if round == 0 { 0 } else { u64::wrapping_add_signed(frame, off) } };
        let x = code.run(0, 0);
        if round == 0 {
            frame = x & !1;
        }
        assert_eq!(x & !1, frame, "every round has its frame at the same place");
        assert_eq!(x & 1 == 1, round == 0 || off <= 0, "{off} from the frame");
    }
    unsafe { *floor = u64::MAX };
    assert_eq!(code.run(0, 0) & 1, 0);
}

#[test]
fn who_goes_back_gives_the_address_of_what_is_reserved_if_anything_is() {
    jellygas::native_fn! {
        fn reserved(_: *mut Context, at: u64) -> u64 {
            at
        }
    }
    for words in [0, 1] {
        let mut g = G::default();
        g.reserve(words);
        let (a, zero) = (g.push(0, Op::Param(1), Rep::I64), g.push(0, Op::Bits(0), Rep::I64));
        let fs = state(&mut g, &[a]);
        let some = g.push(0, Op::Compare(Compare::Ne, a, zero), Rep::Bool);
        g.push(0, Op::Check(some, true, fs), Rep::None);
        g.push(0, Op::Return(a), Rep::None);
        let mut code = Code::new(&g);
        let host = Host { resume: reserved as *const () as usize, first: code.installed.next_exit(), ..Code::host() };
        let made = Isa::default().backend().compile(&g, "f", 3, &host).expect("code");
        code.at = code.installed.install(made).expect("memory");
        assert_eq!(code.run(7, 0), 7);
        assert_eq!(code.run(0, 0) != 0, words != 0);
    }
}

#[test]
fn a_branch_both_ways_to_one_block_keeps_its_values_apart() {
    let mut g = G::default();
    let join = g.add_block();
    let (a, b) = (g.push(0, Op::Param(1), Rep::I64), g.push(0, Op::Param(2), Rep::I64));
    let c = g.push(0, Op::Compare(Compare::Lt, a, b), Rep::Bool);
    g.push(0, Op::Branch(c, join, join), Rep::None);
    let x = g.push_phi(join, vec![a, b], Rep::I64);
    g.push(join, Op::Return(x), Rep::None);
    let mut code = Code::new(&g);
    assert_eq!((code.run(3, 9), code.run(9, 3)), (3, 3));
}

#[test]
fn what_there_is_no_code_for_is_refused() {
    let refused = |rep: Rep, op: fn(V, V, Fs) -> Op<ToyNode>| {
        let mut g = G::default();
        let (a, b) = (g.push(0, Op::Param(1), rep), g.push(0, Op::Param(2), rep));
        let fs = state(&mut g, &[]);
        let x = g.push(0, op(a, b, fs), rep);
        g.push(0, Op::Return(x), Rep::None);
        Isa::default().backend().compile(&g, "f", 3, &Code::host()).is_err()
    };
    assert!(refused(Rep::F64, |a, b, _| Op::Binary(Binary::Rem, a, b)));
    assert!(refused(Rep::F64, |a, b, _| Op::Binary(Binary::Xor, a, b)));
    assert!(refused(Rep::I32, |a, b, _| Op::Binary(Binary::CopySign, a, b)));
    assert!(refused(Rep::F64, |a, b, fs| Op::Overflowing(Overflowing::Mul, a, b, fs)));
    assert!(refused(Rep::F32, |a, _, _| Op::Unary(Unary::Clz, a)));
    assert!(refused(Rep::I32, |_, _, _| Op::Param(9)));
    assert!(!refused(Rep::F64, |a, b, _| Op::Binary(Binary::Mul, a, b)));
}

fn gives(x: u64, first: u64) -> jellygas::Compiled {
    let mut g = G::default();
    let (a, x) = (g.push(0, Op::Param(1), Rep::I64), g.push(0, Op::Bits(x), Rep::I64));
    let c = g.push(0, Op::Compare(Compare::Ne, a, x), Rep::Bool);
    let fs = state(&mut g, &[x]);
    g.push(0, Op::Check(c, true, fs), Rep::None);
    g.push(0, Op::Return(x), Rep::None);
    Isa::default().backend().compile(&g, "f", 3, &Host { first, ..Code::host() }).expect("code")
}

#[test]
fn a_newer_code_is_reached_by_the_old_entry_and_every_exit_is_found() {
    let mut code = Installed::new().expect("a code cache");
    assert!(code.entry("f").is_none());
    let old = code.install(gives(1, 0)).expect("memory");
    let next = code.next_exit();
    assert_eq!(next, 1);
    assert!(code.install(gives(2, 0)).is_err(), "the exit 0 is taken");
    let mut cx = Box::new(Context::new(1000));
    let f: jellygas::native_fn!(fn(*mut Context, u64, u64) -> u64) = unsafe { core::mem::transmute(old) };
    assert_eq!(f(&raw mut *cx, 0, 0), 1);
    code.install(gives(2, next)).expect("memory");
    assert_eq!(code.entry("f"), Some(old));
    assert_eq!(f(&raw mut *cx, 0, 0), 2);
    assert_eq!((f(&raw mut *cx, 2, 0), cx.exit), (RESUMED, 1));
    assert!(code.left(&cx).is_some());
    cx.exit = 2;
    assert!(code.left(&cx).is_none(), "there is no such exit");
}

/// Sums `a` and `b` when both are less than 100, and else gives 1000 `a` and `b`.
fn attempt(g: &mut G) {
    g.expand(|n, c| {
        let ToyNode::Sum(a, b, _) = *n else { return None };
        let less = |c: &mut jellygas::Cursor<'_, Toy>, x: V| {
            let most = c.push(Op::Bits(100), Rep::I64);
            c.push(Op::Compare(Compare::LtU, x, most), Rep::Bool)
        };
        c.attempt(
            Rep::I64,
            |c, miss| {
                for x in [a, b] {
                    let c_ = less(c, x);
                    c.unless(c_, true, miss);
                }
                Some(c.push(Op::Binary(Binary::Add, a, b), Rep::I64))
            },
            |c| {
                let f = c.push(Op::Bits(slow_sum as *const () as u64), Rep::I64);
                Some(c.push(Op::Call(f, vec![a, b], Memory::ALL), Rep::I64))
            },
        )
    });
}

#[test]
fn an_attempt_that_misses_anywhere_goes_the_other_way() {
    let mut g = G::default();
    let (a, b) = (g.push(0, Op::Param(1), Rep::I64), g.push(0, Op::Param(2), Rep::I64));
    let fs = state(&mut g, &[a, b]);
    let sum = g.push(0, Op::Language(ToyNode::Sum(a, b, fs)), Rep::I64);
    g.push(0, Op::Return(sum), Rep::None);
    attempt(&mut g);
    g.verify().expect("a graph");
    assert_eq!(g.blocks().filter(|(_, b)| b.cold).count(), 1, "one other way for both");
    let mut code = Code::new(&g);
    assert_eq!([(3, 4), (300, 4), (3, 400), (300, 400)].map(|(a, b)| code.run(a, b)), [7, slow_sum(300, 4), slow_sum(3, 400), slow_sum(300, 400)]);
}

#[test]
fn guards_with_one_note_and_one_state_share_an_exit() {
    let mut g = G::default();
    let (a, b) = (g.push(0, Op::Param(1), Rep::I64), g.push(0, Op::Param(2), Rep::I64));
    let (fs, other) = (state(&mut g, &[a, b]), state(&mut g, &[b]));
    let zero = g.push(0, Op::Bits(0), Rep::I64);
    let mut check = |x: V, fs: Fs, why: Option<u32>| {
        let c = g.push(0, Op::Compare(Compare::Eq, x, zero), Rep::Bool);
        let v = g.push(0, Op::Check(c, false, fs), Rep::None);
        if let Some(why) = why {
            g.note(v, why);
        }
        v
    };
    // The first two share one; the next has another note, the next another state, and the last two have no note
    let first = check(a, fs, Some(5));
    check(b, fs, Some(5));
    let k = 10;
    let _ = (check(a, fs, Some(6)), check(a, other, Some(5)), check(a, fs, None), check(a, fs, None));
    g.push(0, Op::Return(a), Rep::None);
    let made = Isa::default().backend().compile(&g, "f", 3, &Code::host()).expect("code");
    assert_eq!(made.exits().iter().map(|e| e.why).collect::<Vec<_>>(), [5, 6, 5, 0, 0]);
    let mut code = Code::new(&g);
    assert_eq!(code.run(k, k), k);
    for (a, b) in [(0, k), (k, 0)] {
        assert_eq!(code.run(a, b), RESUMED);
        assert_eq!((code.exit().exit.why, code.left(&g)), (5, (first, vec![Some((a, Rep::I64)), Some((b, Rep::I64))])));
    }
}

#[test]
fn what_only_exits_read_is_right_in_all_of_them() {
    let mut g = G::default();
    let (a, b) = (g.push(0, Op::Param(1), Rep::I64), g.push(0, Op::Param(2), Rep::I64));
    let one = g.push(0, Op::Bits(1), Rep::I64);
    // Two values made of others, of which one is also returned
    let next = g.push(0, Op::Binary(Binary::Add, a, one), Rep::I64);
    let twice = g.push(0, Op::Binary(Binary::Add, next, next), Rep::I64);
    let sum = g.push(0, Op::Binary(Binary::Add, a, b), Rep::I64);
    let zero = g.push(0, Op::Bits(0), Rep::I64);
    for (x, slots) in [(a, vec![a, twice]), (b, vec![a, twice, next, sum])] {
        let fs = state(&mut g, &slots);
        let c = g.push(0, Op::Compare(Compare::Eq, x, zero), Rep::Bool);
        g.push(0, Op::Check(c, false, fs), Rep::None);
    }
    g.push(0, Op::Return(sum), Rep::None);
    let mut code = Code::new(&g);
    let words = |code: &Code| code.left(&g).1.into_iter().map(|x| x.expect("a value").0).collect::<Vec<_>>();
    assert_eq!(code.run(3, 4), 7);
    assert_eq!((code.run(0, 4), words(&code)), (RESUMED, vec![0, 2]));
    assert_eq!((code.run(3, 0), words(&code)), (RESUMED, vec![3, 8, 4, 3]));
}

/// Leaves with a word that is doubled twice, and gives that or the word; what the exit saves for it.
fn saved(gives_it: bool) -> Option<(u64, Rep)> {
    let mut g = G::default();
    let a = g.push(0, Op::Param(1), Rep::Word);
    let twice = g.push(0, Op::Language(ToyNode::Twice(a)), Rep::I64);
    let four = g.push(0, Op::Language(ToyNode::Twice(twice)), Rep::I64);
    let zero = g.push(0, Op::Bits(0), Rep::Word);
    let c = g.push(0, Op::Compare(Compare::Ne, a, zero), Rep::Bool);
    let fs = state(&mut g, &[four]);
    g.push(0, Op::Check(c, false, fs), Rep::None);
    g.push(0, Op::Return(if gives_it { four } else { a }), Rep::None);
    g.expand(|n, c| {
        let ToyNode::Twice(x) = *n else { return None };
        let (x, one) = (c.push(Op::Convert(Convert::Bits, x), Rep::I64), c.push(Op::Bits(1), Rep::I64));
        Some(c.push(Op::Binary(Binary::Shl, x, one), Rep::I64))
    });
    let mut code = Code::new(&g);
    assert_eq!(code.run(0, 0), 0);
    assert_eq!(code.run(21, 0), RESUMED);
    code.left(&g).1[0]
}

#[test]
fn an_exit_saves_what_stands_for_a_value_only_when_nothing_else_reads_that() {
    assert_eq!(saved(false), Some((21, Rep::Word)));
    assert_eq!(saved(true), Some((84, Rep::I64)));
}

#[test]
fn the_runtimes_own_fields_come_before_the_values_and_code_has_an_address_of_its_own() {
    const OWN: i32 = core::mem::offset_of!(Context<[u64; 3]>, own) as i32;
    let access = Access { anywhere: true, memory: Memory::NONE, ..Access::WORD };
    assert_eq!(Op::<ToyNode>::Load(access, 0, OWN).effect(), Effect::Pure);
    assert_eq!(Op::<ToyNode>::Load(Access { memory: Memory::of(3), ..access }, 0, OWN).effect(), Effect::Read(Memory::of(3)));
    assert_eq!(Op::<ToyNode>::Load(Access { anywhere: false, ..access }, 0, OWN).effect(), Effect::Fixed);
    let made = |first: u64, at: i32| {
        let mut g = G::default();
        let (cx, a) = (g.push(0, Op::Param(0), Rep::I64), g.push(0, Op::Param(1), Rep::I64));
        let own = g.push(0, Op::Load(access, cx, OWN + 8 * at), Rep::I64);
        let c = g.push(0, Op::Compare(Compare::Eq, a, own), Rep::Bool);
        let fs = state(&mut g, &[own, a]);
        g.push(0, Op::Check(c, true, fs), Rep::None);
        g.push(0, Op::Return(own), Rep::None);
        (Isa::default().backend().compile(&g, "f", 3, &Host { first, values: Context::<[u64; 3]>::AT, ..Code::host() }).expect("code"), own, a)
    };
    let mut cx = Box::new(Context::with(0, [5, 6, 7u64]));
    let mut run = |at: *const u8, a: u64| {
        let f: jellygas::native_fn!(fn(*mut Context<[u64; 3]>, u64, u64) -> u64) = unsafe { core::mem::transmute(at) };
        let given = f(&raw mut *cx, a, 0);
        (given, cx.exit, cx.own)
    };
    let mut code = Installed::new().expect("a code cache");
    let (first, own, a) = made(0, 0);
    let entry = code.install(first).expect("memory");
    let start = code.start(0).expect("it has an exit");
    assert_ne!(start, entry);
    assert_eq!((run(entry, 5).0, run(start, 5).0), (5, 5));
    code.install(made(1, 2).0).expect("memory");
    assert_eq!((run(entry, 7).0, run(start, 5).0), (7, 5), "only the entry leads to the newer");
    assert_eq!(run(start, 9), (RESUMED, 0, [5, 6, 7]), "an exit writes none of them");
    let left = code.left(&cx).expect("an exit");
    assert_eq!((left.word(&cx, own), left.word(&cx, a)), (Some((5, Rep::I64)), Some((9, Rep::I64))));
    assert!(code.start(2).is_none(), "there is no such code");
}

#[test]
fn a_float_that_fits_is_truncated() {
    let mut code = unary_code(Rep::F64, |x| Op::Convert(Convert::Truncate, x), Rep::I32);
    for x in [0.0f64, -0.0, 1.5, -1.5, 2_147_483_647.0, -2_147_483_648.0] {
        #[expect(clippy::cast_possible_truncation, reason = "as the code does")]
        let want = u64::from((x as i32).cast_unsigned());
        assert_eq!(code.run(x.to_bits(), 0) & u64::from(u32::MAX), want, "{x}");
    }
}
