//! Runs the engine's bytecode: each instruction has the function that does it for its operation and type, which says what the next one is.

#![expect(clippy::inline_always, reason = "there is one place for each step it is in")]

use functable::JumpTable;

use crate::bytecode::{Function, R, Trap};
use crate::engine::{Event, Running};
use crate::eval;
use crate::isa::{Insn, Kind, TYPES};
use crate::op::{Binary, Compare, Convert, Overflowing, Rep, Unary};
use crate::plain::Belief;
use crate::program::Program;

/// Does what a step says. Gives the one to go on with, or none when something is for the engine to do: what that is, it puts in the last argument.
///
/// # Safety
/// The step is one of the running function's of this program, and the registers are the frame's.
type Handler = unsafe fn(&Program, *const Step, *mut u64, &mut Running<'_>, &mut Did) -> *const Step;

type Did = Event<Trap, Belief>;

/// An instruction, ready to run.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Step {
    run: Handler,
    /// The three places.
    r: [R; 3],
    /// What else there is: the constant, how many steps away the target is, the offset, the record, the global, the entry, or the type that is converted.
    x: u64,
    /// The field, or how many registers are passed on.
    n: u32,
}

const KINDS: usize = 80;

/// Every kind, those first that are the same for all types.
const ALL: [Kind; KINDS] = [
    Kind::Const,
    Kind::Same,
    Kind::Jump,
    Kind::If(true),
    Kind::If(false),
    Kind::Guard,
    Kind::Call,
    Kind::Throw,
    Kind::Trap,
    Kind::New,
    Kind::Get,
    Kind::Read,
    Kind::Store(1),
    Kind::Store(2),
    Kind::Store(4),
    Kind::Store(8),
    Kind::Move,
    Kind::Select,
    Kind::Return,
    Kind::Set,
    Kind::Write,
    Kind::AddImmediate,
    Kind::Binary(Binary::Add),
    Kind::Binary(Binary::Sub),
    Kind::Binary(Binary::Mul),
    Kind::Binary(Binary::Div),
    Kind::Binary(Binary::DivU),
    Kind::Binary(Binary::Rem),
    Kind::Binary(Binary::RemU),
    Kind::Binary(Binary::And),
    Kind::Binary(Binary::Or),
    Kind::Binary(Binary::Xor),
    Kind::Binary(Binary::Shl),
    Kind::Binary(Binary::Shr),
    Kind::Binary(Binary::ShrU),
    Kind::Binary(Binary::Rotl),
    Kind::Binary(Binary::Rotr),
    Kind::Binary(Binary::Min),
    Kind::Binary(Binary::Max),
    Kind::Binary(Binary::CopySign),
    Kind::Try(Overflowing::Add),
    Kind::Try(Overflowing::Sub),
    Kind::Try(Overflowing::Mul),
    Kind::Unary(Unary::Neg),
    Kind::Unary(Unary::Abs),
    Kind::Unary(Unary::Sqrt),
    Kind::Unary(Unary::Ceil),
    Kind::Unary(Unary::Floor),
    Kind::Unary(Unary::Trunc),
    Kind::Unary(Unary::Nearest),
    Kind::Unary(Unary::Clz),
    Kind::Unary(Unary::Ctz),
    Kind::Unary(Unary::Popcnt),
    Kind::Unary(Unary::Sext8),
    Kind::Unary(Unary::Sext16),
    Kind::Unary(Unary::Sext32),
    Kind::Convert(Convert::IntToFloat),
    Kind::Convert(Convert::UintToFloat),
    Kind::Convert(Convert::FloatToInt),
    Kind::Convert(Convert::FloatToUint),
    Kind::Convert(Convert::Float),
    Kind::Compare(Compare::Eq),
    Kind::Compare(Compare::Ne),
    Kind::Compare(Compare::Lt),
    Kind::Compare(Compare::LtU),
    Kind::Compare(Compare::Le),
    Kind::Compare(Compare::LeU),
    Kind::Branch(Compare::Eq),
    Kind::Branch(Compare::Ne),
    Kind::Branch(Compare::Lt),
    Kind::Branch(Compare::LtU),
    Kind::Branch(Compare::Le),
    Kind::Branch(Compare::LeU),
    Kind::Load(1, true),
    Kind::Load(1, false),
    Kind::Load(2, true),
    Kind::Load(2, false),
    Kind::Load(4, true),
    Kind::Load(4, false),
    Kind::Load(8, false),
];

/// The handlers of these kinds: of each type, or the same one for all.
macro_rules! handlers {
    ($table:expr, each $($k:literal)*) => {
        $table$(.with($k * 4, step::<$k, 0>).with($k * 4 + 1, step::<$k, 1>).with($k * 4 + 2, step::<$k, 2>).with($k * 4 + 3, step::<$k, 3>))*
    };
    ($table:expr, all $($k:literal)*) => {
        $table$(.with($k * 4, step::<$k, 0>))*
    };
}

type Handlers = JumpTable<Handler, { KINDS * 4 }>;

/// The kinds before it are the same for all types.
const TYPED: usize = 16;

/// By the place of the kind in `ALL`, and that of the type in `TYPES`.
const HANDLERS: Handlers = {
    let t: Handlers = JumpTable::filled(step::<8, 0>);
    let t = handlers!(t, all 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15);
    let t = handlers!(t, each 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47);
    handlers!(t, each 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64 65 66 67 68 69 70 71 72 73 74 75 76 77 78 79)
};

impl Step {
    /// The steps of a function of a sound module, one for each instruction.
    pub(crate) fn all(f: &Function) -> Box<[Self]> {
        (0..).zip(&f.code).map(|(pc, i)| Self::new(pc, i)).collect()
    }

    fn new(pc: u32, i: &Insn) -> Self {
        // All of a reference is used
        let place = |ty: Rep| TYPES.iter().position(|t| *t == ty).unwrap_or(1);
        let x = match i.kind {
            Kind::Convert(_) => place(i.from) as u64,
            _ => i.target().map_or(i.x, |t| (i64::from(t) - i64::from(pc)).cast_unsigned()),
        };
        let k = ALL.iter().position(|k| *k == i.kind).expect("every kind is in the table");
        Self { run: HANDLERS[k * TYPES.len() + if k < TYPED { 0 } else { place(i.ty) }], r: i.r, x, n: i.n }
    }

    /// Runs a frame of the program.
    pub(crate) fn run(program: &Program, frame: &mut Running<'_>) -> Did {
        let steps = program.steps(frame.func);
        assert!(frame.registers.len() >= program.module().functions[frame.func as usize].registers.len(), "a frame of function {}", frame.func);
        assert!((frame.pc as usize) < steps.len(), "function {} has no instruction {}", frame.func, frame.pc);
        let r = frame.registers.as_mut_ptr();
        let mut event = Event::Back;
        // SAFETY: the step is of the function, and so is each that one of them gives; the frame has its registers
        unsafe {
            let mut s = steps.as_ptr().add(frame.pc as usize);
            // Some at a time: the processor then tells the jumps of one apart from those of the next
            'run: loop {
                for _ in 0..8 {
                    s = ((*s).run)(program, s, r, frame, &mut event);
                    if s.is_null() {
                        break 'run;
                    }
                }
            }
        }
        event
    }
}

/// Gives the control back for `event`, with the frame at `s`.
///
/// # Safety
/// As a [`Handler`].
#[inline(always)]
unsafe fn leave(p: &Program, s: *const Step, f: &mut Running<'_>, to: &mut Did, event: Did) -> *const Step {
    // SAFETY: both are of the function's steps
    let pc = unsafe { s.offset_from_unsigned(p.steps(f.func).as_ptr()) };
    f.pc = u32::try_from(pc).expect("an instruction");
    *to = event;
    core::ptr::null()
}

#[cold]
#[inline(never)]
unsafe fn trap(p: &Program, s: *const Step, f: &mut Running<'_>, to: &mut Did, trap: Trap) -> *const Step {
    unsafe { leave(p, s, f, to, Event::Trap(trap)) }
}

/// Goes on with the step so many further.
macro_rules! go {
    ($p:ident, $s:expr, $f:ident, $to:ident, $by:expr) => {{
        let by = $by as i64 as isize;
        let s = $s.offset(by);
        if by <= 0 && !$f.back() {
            return leave($p, s, $f, $to, Event::Back);
        }
        return s
    }};
}

/// [`Handler`] for the kind `K` with values of the type `T`.
#[expect(clippy::cast_possible_wrap, clippy::cast_possible_truncation, reason = "a distance was made from an i64")]
unsafe fn step<const K: usize, const T: usize>(p: &Program, s: *const Step, r: *mut u64, f: &mut Running<'_>, to: &mut Did) -> *const Step {
    // SAFETY: the module is sound: its registers are the frame's, targets are steps, and the last one does not go on
    unsafe {
        let i = &*s;
        let get = |n: usize| *r.add(usize::from(i.r[n]));
        let ty = const { TYPES[T] };
        let value = match const { ALL[K] } {
            Kind::Const => i.x,
            Kind::Move => eval::low(ty, get(1)),
            Kind::Select => eval::low(ty, get(if get(1) & 1 != 0 { 2 } else { 0 })),
            Kind::Binary(op) => match eval::binary(op, ty, get(1), get(2)) {
                Ok(x) => x,
                Err(t) => return trap(p, s, f, to, t),
            },
            Kind::AddImmediate => match eval::binary(Binary::Add, ty, get(1), i.x) {
                Ok(x) => x,
                Err(t) => return trap(p, s, f, to, t),
            },
            Kind::Try(op) => {
                if let Some(x) = eval::overflowing(op, ty, get(0), get(1)) {
                    x
                } else {
                    go!(p, s, f, to, i.x)
                }
            }
            Kind::Unary(op) => eval::unary(op, ty, get(1)),
            Kind::Compare(op) => eval::compare(op, ty, get(1), get(2)).into(),
            Kind::Convert(op) => eval::convert(op, TYPES[i.x as usize], ty, get(1)),
            Kind::Same => (get(1) == get(2)).into(),
            Kind::Load(bytes, signed) => match p.bytes(eval::low(Rep::I32, get(1)), i.x, bytes) {
                Ok(from) => eval::loaded(ty, bytes, signed, from.iter().rev().fold(0, |word, b| word << 8 | u64::from(b.get()))),
                Err(t) => return trap(p, s, f, to, t),
            },
            Kind::Store(bytes) => match p.bytes(eval::low(Rep::I32, get(1)), i.x, bytes) {
                Ok(to) => {
                    to.iter().zip(get(0).to_le_bytes()).for_each(|(b, x)| b.set(x));
                    return s.add(1);
                }
                Err(t) => return trap(p, s, f, to, t),
            },
            Kind::Jump => go!(p, s, f, to, i.x),
            Kind::Branch(op) => go!(p, s, f, to, if eval::compare(op, ty, get(0), get(1)) { i.x } else { 1 }),
            Kind::If(want) => go!(p, s, f, to, if (get(0) & 1 != 0) == want { i.x } else { 1 }),
            Kind::Guard => go!(p, s, f, to, if get(0) & 1 == 0 { i.x } else { 1 }),
            Kind::Call => {
                f.args.extend_from_slice(core::slice::from_raw_parts(r.add(i.r[1].into()), i.n as usize));
                return leave(p, s, f, to, Event::Call(i.x as u32, i.r[0].into()));
            }
            Kind::Return => {
                let x = r.add(i.r[0].into());
                *x = eval::low(ty, *x);
                return leave(p, s, f, to, Event::Return(i.r[0].into()));
            }
            Kind::Trap => return trap(p, s, f, to, Trap::Unreachable),
            Kind::Throw => return trap(p, s, f, to, Trap::Thrown(get(0).cast_signed())),
            Kind::New => p.object(i.x as u32),
            Kind::Get => match p.heap().field(get(1), i.x as u32, i.n) {
                Some(x) => x.get(),
                None => return trap(p, s, f, to, Trap::BadReference),
            },
            Kind::Set => match p.heap().field(get(1), i.x as u32, i.n) {
                Some(x) => {
                    x.set(eval::low(ty, get(0)));
                    return s.add(1);
                }
                None => return trap(p, s, f, to, Trap::BadReference),
            },
            Kind::Read => p.global(i.x as u32),
            Kind::Write => {
                let s = s.add(1);
                if let Some(was) = p.change(i.x as u32, eval::low(ty, get(0))) {
                    return leave(p, s, f, to, Event::Broken(was));
                }
                return s;
            }
        };
        *r.add(usize::from(i.r[0])) = value;
        s.add(1)
    }
}
