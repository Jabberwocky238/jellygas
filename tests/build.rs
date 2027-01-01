//! The builder, for a language whose registers have no types.

use core::mem::offset_of;

use jellygas::{Access, Binary, Code as Installed, Compare, Context, Convert, Fact, Flow, Graph, Here, Host, Isa, Language, Node, Op, Rep, Slot, Source, Step, V};

#[derive(Clone, Debug)]
struct Check(V, u32);

impl Node for Check {
    fn operands(&self, f: &mut dyn FnMut(V)) {
        f(self.0);
    }

    fn operands_mut(&mut self, f: &mut dyn FnMut(&mut V)) {
        f(&mut self.0);
    }

    fn frame_state(&self) -> Option<u32> {
        Some(self.1)
    }
}

#[derive(Debug)]
struct Toy;

impl Language for Toy {
    type Node = Check;
    type Func = &'static str;
    type Object = ();
    type Assumption = ();
}

#[derive(Clone, Copy, Debug)]
enum I {
    Int(usize, u64),
    /// Half of a register, as a float.
    Half(usize, usize),
    Add(usize, usize, usize),
    /// Has the value checked, unless that is known.
    Check(usize),
    /// Forgets what was checked, but not that it was twice.
    Call,
    Jump(u32),
    /// When the register is not 0.
    If(usize, u32),
    Return(usize),
    /// The result of the code, called with a register.
    Inline(usize, usize, &'static [Self]),
    /// Whether the stack has room, as an integer: the frame is not below what the context has as its own.
    Room(usize),
}

#[derive(Clone, Debug, PartialEq)]
enum Known {
    Checked(V),
    Twice(V),
}

impl Fact for Known {
    fn lasts(&self) -> bool {
        matches!(self, Self::Twice(_))
    }
}

struct Code(Vec<I>);

type At<'h> = Here<'h, Code>;

impl Code {
    fn float(h: &mut At<'_>, v: V) -> V {
        if h.graph().inst(v).rep == Rep::F64 { v } else { h.push(Op::Convert(Convert::IntToFloat, v), Rep::F64) }
    }
}

impl Source for Code {
    type Language = Toy;
    type Fact = Known;

    fn func(&self) -> &'static str {
        "toy"
    }

    fn instructions(&self) -> usize {
        self.0.len()
    }

    fn registers(&self) -> usize {
        4
    }

    fn step(&self, pc: u32) -> Step {
        let (reads, writes, target, next) = match self.0[pc as usize] {
            I::Int(d, _) | I::Room(d) => (vec![], Some(d), None, true),
            I::Half(d, a) | I::Inline(d, a, _) => (vec![a], Some(d), None, true),
            I::Add(d, a, b) => (vec![a, b], Some(d), None, true),
            I::Check(a) => (vec![a], None, None, true),
            I::Call => (vec![], None, None, true),
            I::Jump(t) => (vec![], None, Some(t), false),
            I::If(a, t) => (vec![a], None, Some(t), true),
            I::Return(a) => (vec![a], None, None, false),
        };
        Step { reads, writes: writes.into_iter().collect(), targets: target.into_iter().collect(), seldom: Vec::new(), next }
    }

    /// Register 0 is an `i32`.
    fn enter(&self, h: &mut At<'_>) -> Result<(), String> {
        let v = h.push(Op::Param(1), Rep::I32);
        h.set(0, v);
        Ok(())
    }

    fn enter_inlined(&self, h: &mut At<'_>, args: &[V]) -> Result<(), String> {
        h.set(0, args[0]);
        Ok(())
    }

    fn translate(&self, h: &mut At<'_>) -> Result<Flow<Self>, String> {
        match self.0[h.pc() as usize] {
            I::Int(d, x) => {
                let v = h.push(Op::Bits(x), Rep::I32);
                h.set(d, v);
            }
            I::Room(d) => {
                h.reserve(1);
                let (cx, frame) = (h.push(Op::Param(0), Rep::I64), h.push(Op::Reserved(0), Rep::I64));
                let floor = h.push(Op::Load(Access::WORD, cx, i32::try_from(offset_of!(Context<u64>, own)).expect("near")), Rep::I64);
                let room = h.push(Op::Compare(Compare::LeU, floor, frame), Rep::Bool);
                let v = h.push(Op::Convert(Convert::Bits, room), Rep::I32);
                h.set(d, v);
            }
            I::Half(d, a) => {
                let a = Self::float(h, h.get(a));
                let two = h.push(Op::Bits(2f64.to_bits()), Rep::F64);
                let v = h.push(Op::Binary(Binary::Div, a, two), Rep::F64);
                h.set(d, v);
            }
            I::Add(d, a, b) => {
                let (mut a, mut b) = (h.get(a), h.get(b));
                let mut rep = Rep::I32;
                if h.graph().inst(a).rep != h.graph().inst(b).rep || h.graph().inst(a).rep == Rep::F64 {
                    (a, b, rep) = (Self::float(h, a), Self::float(h, b), Rep::F64);
                }
                let v = h.push(Op::Binary(Binary::Add, a, b), rep);
                h.set(d, v);
            }
            I::Check(a) => {
                let a = h.get(a);
                if h.facts().contains(&Known::Checked(a)) {
                    h.learn(Known::Twice(a));
                } else if !h.facts().contains(&Known::Twice(a)) {
                    let fs = h.state();
                    h.push(Op::Language(Check(a, fs)), Rep::None);
                    h.learn(Known::Checked(a));
                }
            }
            I::Call => h.forget(Known::lasts),
            I::Jump(t) => return Ok(Flow::Jump(t)),
            I::If(a, t) => {
                let a = h.get(a);
                let zero = h.push(Op::Bits(0), h.graph().inst(a).rep);
                let c = h.push(Op::Compare(Compare::Ne, a, zero), Rep::Bool);
                return Ok(Flow::Branch(c, t, h.pc() + 1));
            }
            I::Inline(d, a, code) => {
                let callee = Self(code.to_vec());
                if !h.may_inline(&callee) {
                    return Err("too much".into());
                }
                return Ok(Flow::Inline { callee, args: vec![h.get(a)], ret: d });
            }
            I::Return(a) => return Ok(Flow::Return(h.get(a))),
        }
        Ok(Flow::Next)
    }

    fn join(&self, a: Rep, b: Rep) -> Option<Rep> {
        match (a, b) {
            _ if a == b => Some(a),
            (Rep::I32, Rep::F64) | (Rep::F64, Rep::I32) => Some(Rep::F64),
            _ => None,
        }
    }

    fn convert(&self, h: &mut At<'_>, v: V, _: Rep) -> Result<V, String> {
        Ok(Self::float(h, v))
    }
}

fn build(code: Vec<I>) -> Graph<Toy> {
    let mut g = Graph::build(&Code(code), 0).expect("a graph");
    g.verify().unwrap_or_else(|e| panic!("{e:?}\n{}", g.dump()));
    g.optimize();
    g.verify().unwrap_or_else(|e| panic!("{e:?}\n{}", g.dump()));
    g
}

fn ops(g: &Graph<Toy>) -> impl Iterator<Item = (V, &Op<Check>, Rep)> {
    g.blocks().flat_map(|(_, b)| b.insts()).map(|&v| (v, &g.inst(v).op, g.inst(v).rep))
}

fn checks(g: &Graph<Toy>) -> usize {
    ops(g).filter(|x| matches!(x.1, Op::Language(_))).count()
}

fn phis(g: &Graph<Toy>) -> Vec<Rep> {
    ops(g).filter(|x| matches!(x.1, Op::Phi(_))).map(|x| x.2).collect()
}

#[test]
fn a_register_that_is_another_type_on_the_way_back_is_the_wider_one_from_the_start() {
    // r1 is an integer when the loop is entered, and a float from its first round on
    let g = build(vec![I::Int(1, 5), I::Half(1, 1), I::Add(0, 0, 0), I::If(0, 1), I::Return(1)]);
    let mut reps = phis(&g);
    reps.sort_by_key(|r| format!("{r:?}"));
    assert_eq!(reps, [Rep::F64, Rep::I32]);
    // One that is the same all the time has none
    let g = build(vec![I::Int(1, 5), I::Add(0, 0, 1), I::If(0, 1), I::Return(1)]);
    assert_eq!(phis(&g), [Rep::I32]);
}

#[test]
fn where_ways_meet_each_brings_the_type_of_both() {
    let g = build(vec![I::Int(1, 5), I::If(0, 3), I::Half(1, 0), I::Return(1)]);
    assert_eq!(phis(&g), [Rep::F64]);
    // What the ways have in common is no phi, nor is what nobody reads there
    let g = build(vec![I::Int(1, 5), I::If(0, 3), I::Half(2, 0), I::Return(1)]);
    assert_eq!(phis(&g), []);
}

#[test]
fn a_fact_holds_where_it_is_known_on_every_way() {
    use I::{Call, Check, If, Int, Jump, Return};
    assert_eq!(checks(&build(vec![Check(0), Check(0), Return(0)])), 1);
    assert_eq!(checks(&build(vec![Check(0), Call, Check(0), Return(0)])), 2, "forgotten");
    assert_eq!(checks(&build(vec![Check(0), Check(0), Call, Check(0), Return(0)])), 1, "that one is kept");
    assert_eq!(checks(&build(vec![If(0, 3), Check(0), Int(1, 0), Check(0), Return(0)])), 2, "known on one way only");
    assert_eq!(checks(&build(vec![If(0, 3), Check(0), Jump(4), Check(0), Check(0), Return(0)])), 2, "known on both");
}

#[test]
fn a_loop_is_entered_with_what_cannot_become_wrong_in_it() {
    use I::{Add, Call, Check, If, Int, Return};
    let around = |before: Vec<I>| {
        let at = u32::try_from(before.len()).expect("a short code") + 1;
        let body = [Int(1, 1), Check(0), Call, Add(1, 1, 1), If(1, at), Return(0)];
        checks(&build(before.into_iter().chain(body).collect()))
    };
    assert_eq!(around(vec![]), 1);
    // Register 0 is the same all the time, but that is known only after the loop is built: its phi is another value
    assert_eq!(around(vec![Check(0)]), 2);
}

#[test]
fn a_state_has_what_is_read_from_there_on() {
    let g = build(vec![I::Int(1, 5), I::Int(2, 6), I::Check(0), I::Add(0, 0, 1), I::Return(0)]);
    let fs = ops(&g).find_map(|x| if let Op::Language(Check(_, fs)) = x.1 { Some(*fs) } else { None }).expect("a check");
    let frame = &g.state(fs).frames[0];
    assert_eq!((frame.func, frame.pc), ("toy", 2));
    let live: Vec<bool> = frame.slots.iter().map(|s| matches!(s, Slot::Value(_))).collect();
    assert_eq!(live, [true, true, false, false]);
}

#[test]
fn a_call_that_is_gone_into_has_both_frames() {
    use I::{Add, Inline, Int, Return};
    // r2 is read after the call, r3 is not, and r1 is what it returns
    let g = build(vec![Int(1, 1), Int(2, 2), Int(3, 3), Inline(1, 0, &[Int(1, 5), I::Check(1), Add(0, 0, 1), Return(0)]), Add(1, 1, 2), Return(1)]);
    let fs = ops(&g).find_map(|x| if let Op::Language(Check(_, fs)) = x.1 { Some(*fs) } else { None }).expect("a check");
    let frames = &g.state(fs).frames;
    assert_eq!(frames.iter().map(|f| (f.pc, f.ret)).collect::<Vec<_>>(), [(4, None), (1, Some(1))]);
    let live = |i: usize| frames[i].slots.iter().map(|s| matches!(s, Slot::Value(_))).collect::<Vec<_>>();
    assert_eq!((live(0), live(1)), (vec![false, false, true, false], vec![true, true, false, false]));
}

#[test]
fn a_call_that_is_gone_into_has_the_room_of_the_code_it_is_in() {
    jellygas::native_fn! {
        fn never(_: *mut Context<u64>) -> u64 {
            unreachable!("nothing goes back")
        }
    }
    use I::{Add, Inline, Return, Room};
    // 1 when the caller has room, and 2 when the callee has
    let g = build(vec![Room(1), Inline(2, 0, &[Room(0), Return(0)]), Add(2, 2, 2), Add(0, 1, 2), Return(0)]);
    assert_eq!(ops(&g).filter(|x| matches!(x.1, Op::Reserved(0))).count(), 2);
    let never = never as *const () as usize;
    let made = Isa::default().backend().compile(&g, "f", 2, &Host { resume: never, poll: never, first: 0, values: Context::<u64>::AT }).expect("code");
    let mut code = Installed::new().expect("a code cache");
    let f: jellygas::native_fn!(fn(*mut Context<u64>, u64) -> u64) = unsafe { core::mem::transmute(code.install(made).expect("memory")) };
    let mut cx = Box::new(Context::with(1_000_000, 0));
    // Looks for the highest floor with room: both have it up to the same address
    let (mut room, mut none) = (0, u64::MAX);
    while none - room > 1 {
        let floor = room + (none - room) / 2;
        cx.own = floor;
        match f(&raw mut *cx, 0) {
            3 => room = floor,
            0 => none = floor,
            x => panic!("at {floor:#x} only one has room: {x}"),
        }
    }
    assert!(room > 0 && room.is_multiple_of(8), "{room:#x} is where the frame is");
}

#[test]
fn the_ways_out_of_a_call_meet_after_it() {
    use I::{Half, If, Inline, Return};
    let g = build(vec![Inline(1, 0, &[If(0, 2), Return(0), Half(0, 0), Return(0)]), Return(1)]);
    assert_eq!(phis(&g), [Rep::F64]);
    assert_eq!(ops(&g).filter(|x| matches!(x.1, Op::Return(_))).count(), 1);
}

#[test]
fn calls_are_gone_into_only_so_far() {
    const ONE: I = I::Inline(0, 0, &[I::Return(0)]);
    const DEEP: I = I::Inline(0, 0, &[I::Inline(0, 0, &[I::Return(0)]), I::Return(0)]);
    // Every function here is of one name: one in itself is as far as it goes
    assert!(Graph::build(&Code(vec![ONE, I::Return(0)]), 0).is_ok());
    assert!(Graph::build(&Code(vec![DEEP, I::Return(0)]), 0).is_err());
    assert!(Graph::build(&Code(vec![I::Inline(0, 0, &[I::Call; 81]), I::Return(0)]), 0).is_err());
}

#[test]
fn what_makes_no_sense_is_an_error() {
    // Nobody set r3
    assert!(Graph::build(&Code(vec![I::If(0, 2), I::Int(3, 1), I::Return(3)]), 0).is_err());
}
