//! Runs the engine's bytecode: each instruction has the function that does it for its operation and type, which goes on to that of the next one.

#![expect(clippy::inline_always, reason = "there is one place for each step it is in")]

use functable::JumpTable;

use crate::bytecode::{Function, Insn, Kind, R, Trap};
use crate::engine::{Event, Running};
use crate::eval;
use crate::op::Rep;
use crate::plain::Belief;
use crate::program::Program;

/// Does what a step says and goes on, until something is for the engine to do.
///
/// # Safety
/// The step is one of the running function's of this program, and the registers are the frame's.
type Handler = unsafe fn(&Program, *const Step, *mut u64, &mut Running<'_>) -> Did;

type Did = Event<Trap, Belief>;

/// An instruction, ready to run.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Step {
    run: Handler,
    /// The registers in the order they are written.
    r: [R; 4],
    /// What else there is: the constant, how many steps away the target is, the offset, the record, the instruction of a call, or the type that is converted.
    x: u64,
    /// The field.
    field: u32,
}

const TYPES: [Rep; 6] = [Rep::Bool, Rep::I32, Rep::I64, Rep::F32, Rep::F64, Rep::Word];
const KINDS: usize = Kind::ALL.len() + Kind::STORES.len();

const fn kind(k: usize) -> Kind {
    if k < Kind::ALL.len() { Kind::ALL[k].2 } else { Kind::STORES[k - Kind::ALL.len()].2 }
}

/// The handlers of these kinds: of each type, or the same one for all.
macro_rules! handlers {
    ($table:expr, each $($k:literal)*) => {
        $table$(.with($k * 6, step::<$k, 0>).with($k * 6 + 1, step::<$k, 1>).with($k * 6 + 2, step::<$k, 2>).with($k * 6 + 3, step::<$k, 3>).with($k * 6 + 4, step::<$k, 4>).with($k * 6 + 5, step::<$k, 5>))*
    };
    ($table:expr, all $($k:literal)*) => {
        $table$(.with($k * 6, step::<$k, 0>))*
    };
}

/// `HANDLERS` lists each by hand.
const _: () = assert!(KINDS == 74, "a new kind needs its handlers");

type Handlers = JumpTable<Handler, { KINDS * 6 }>;

/// By the place of the kind in [`kind`], and that of the type in `TYPES`.
const HANDLERS: Handlers = {
    let t: Handlers = JumpTable::filled(step::<9, 0>);
    let t = handlers!(t, all 0 1 2 3 4 5 6 7 8 9 10 65 66 67 68 69 70 71 72 73);
    let t = handlers!(t, each 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37);
    handlers!(t, each 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64)
};

impl Step {
    /// The steps of a function of a sound module, one for each instruction.
    pub(crate) fn all(f: &Function) -> Box<[Self]> {
        (0..).zip(&f.code).map(|(pc, i)| Self::new(f, pc, i)).collect()
    }

    fn new(f: &Function, pc: u32, i: &Insn) -> Self {
        let mut r = [0; 4];
        // The arguments of a call are read from the instruction
        r.iter_mut().zip(i.registers()).for_each(|(to, r)| *to = r);
        let ty = |r: R| f.registers[usize::from(r)];
        let place = |ty: Rep| TYPES.iter().position(|t| *t == ty).expect("a type of the bytecode");
        let typed = match *i {
            Insn::Binary(_, d, ..) | Insn::Try(_, d, ..) | Insn::Unary(_, d, _) | Insn::Convert(_, d, _) | Insn::Load(_, _, d, ..) => place(ty(d)),
            Insn::Compare(_, _, a, _) => place(ty(a)),
            _ => 0,
        };
        let x = match *i {
            Insn::Const(_, x) => x,
            Insn::Call(..) => pc.into(),
            Insn::Convert(_, _, a) => place(ty(a)) as u64,
            Insn::Load(.., x) | Insn::Store(.., x) | Insn::New(_, x) | Insn::Get(_, _, x, _) | Insn::Set(_, _, x, _) | Insn::Read(_, x) | Insn::Write(_, x) => x.into(),
            _ => i.target().map_or(0, |t| (i64::from(t) - i64::from(pc)).cast_unsigned()),
        };
        let field = if let Insn::Get(.., n) | Insn::Set(.., n) = *i { n } else { 0 };
        let i = i.parts().0;
        let k = (0..KINDS).find(|&k| kind(k) == i).expect("every kind is in the table");
        Self { run: HANDLERS[k * TYPES.len() + typed], r, x, field }
    }

    /// Runs a frame of the program.
    pub(crate) fn run(program: &Program, frame: &mut Running<'_>) -> Did {
        let steps = program.steps(frame.func);
        assert!(frame.registers.len() >= program.module().functions[frame.func as usize].registers.len(), "a frame of function {}", frame.func);
        assert!((frame.pc as usize) < steps.len(), "function {} has no instruction {}", frame.func, frame.pc);
        let r = frame.registers.as_mut_ptr();
        // SAFETY: the step is of the function, and the frame has its registers
        unsafe {
            let s = steps.as_ptr().add(frame.pc as usize);
            ((*s).run)(program, s, r, frame)
        }
    }
}

/// Gives the control back, with the frame at `s`.
///
/// # Safety
/// As a [`Handler`].
#[inline(always)]
unsafe fn leave(p: &Program, s: *const Step, f: &mut Running<'_>, event: Did) -> Did {
    // SAFETY: both are of the function's steps
    let pc = unsafe { s.offset_from_unsigned(p.steps(f.func).as_ptr()) };
    f.pc = u32::try_from(pc).expect("an instruction");
    event
}

#[cold]
#[inline(never)]
unsafe fn trap(p: &Program, s: *const Step, f: &mut Running<'_>, trap: Trap) -> Did {
    unsafe { leave(p, s, f, Event::Trap(trap)) }
}

/// Goes on with the step so many further.
macro_rules! go {
    ($p:ident, $s:expr, $r:ident, $f:ident, $by:expr) => {{
        let by = $by as i64 as isize;
        let s = $s.offset(by);
        if by <= 0 && !$f.back() {
            return leave($p, s, $f, Event::Back);
        }
        become ((*s).run)($p, s, $r, $f)
    }};
}

/// [`Handler`] for the kind `K` with values of the type `T`.
#[expect(clippy::cast_possible_wrap, clippy::cast_possible_truncation, reason = "a distance was made from an i64")]
unsafe fn step<const K: usize, const T: usize>(p: &Program, s: *const Step, r: *mut u64, f: &mut Running<'_>) -> Did {
    // SAFETY: the module is sound: its registers are the frame's, targets are steps, and the last one does not go on
    unsafe {
        let i = &*s;
        let get = |n: usize| *r.add(usize::from(i.r[n]));
        let ty = const { TYPES[T] };
        let value = match const { kind(K) } {
            Kind::Const => i.x,
            Kind::Move => get(1),
            Kind::Select => get(if get(1) != 0 { 2 } else { 3 }),
            Kind::Binary(op) => match eval::binary(op, ty, get(1), get(2)) {
                Ok(x) => x,
                Err(t) => return trap(p, s, f, t),
            },
            Kind::Try(op) => {
                if let Some(x) = eval::overflowing(op, ty, get(1), get(2)) {
                    x
                } else {
                    go!(p, s, r, f, i.x)
                }
            }
            Kind::Unary(op) => eval::unary(op, ty, get(1)),
            Kind::Compare(op) => eval::compare(op, ty, get(1), get(2)).into(),
            Kind::Convert(op) => eval::convert(op, TYPES[i.x as usize], ty, get(1)),
            Kind::Load(bytes, signed) => match p.bytes(get(1), i.x, bytes) {
                Ok(from) => eval::loaded(ty, bytes, signed, from.iter().rev().fold(0, |word, b| word << 8 | u64::from(b.get()))),
                Err(t) => return trap(p, s, f, t),
            },
            Kind::Store(bytes) => match p.bytes(get(1), i.x, bytes) {
                Ok(to) => {
                    to.iter().zip(get(0).to_le_bytes()).for_each(|(b, x)| b.set(x));
                    let s = s.add(1);
                    become ((*s).run)(p, s, r, f)
                }
                Err(t) => return trap(p, s, f, t),
            },
            Kind::Jump => go!(p, s, r, f, i.x),
            Kind::If(want) => go!(p, s, r, f, if (get(0) != 0) == want { i.x } else { 1 }),
            Kind::Guard => go!(p, s, r, f, if get(0) == 0 { i.x } else { 1 }),
            Kind::Call => {
                let (g, args) = p.callee(f.func, i.x as usize);
                f.args.extend(args.iter().map(|&a| *r.add(usize::from(a))));
                return leave(p, s, f, Event::Call(g, i.r[0].into()));
            }
            Kind::Return => return leave(p, s, f, Event::Return(i.r[0].into())),
            Kind::Trap => return trap(p, s, f, Trap::Unreachable),
            Kind::Throw => return trap(p, s, f, Trap::Thrown(get(0).cast_signed())),
            Kind::New => p.object(i.x as u32),
            Kind::Get => match p.heap().field(get(1), i.x as u32, i.field) {
                Some(x) => x.get(),
                None => return trap(p, s, f, Trap::BadReference),
            },
            Kind::Set => match p.heap().field(get(1), i.x as u32, i.field) {
                Some(x) => {
                    x.set(get(0));
                    let s = s.add(1);
                    become ((*s).run)(p, s, r, f)
                }
                None => return trap(p, s, f, Trap::BadReference),
            },
            Kind::Read => p.global(i.x as u32),
            Kind::Write => {
                let s = s.add(1);
                if let Some(was) = p.change(i.x as u32, get(0)) {
                    return leave(p, s, f, Event::Broken(was));
                }
                become ((*s).run)(p, s, r, f)
            }
        };
        *r.add(usize::from(i.r[0])) = value;
        let s = s.add(1);
        become ((*s).run)(p, s, r, f)
    }
}
