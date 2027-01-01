//! A made-up language on the engine: the engine knows of it what `Language` says and nothing else.

use jellygas::{Access, B, Binary, Compare, Effect, Frame, FrameState, Fs, Graph, Invalid, Language, Loop, Memory, Node, Op, Overflowing, Rep, Slot, V};

#[derive(Debug)]
struct Toy;

#[derive(Clone, Debug, PartialEq)]
enum ToyNode {
    /// Fails for a word that is no integer.
    IsInt(V, Fs),
    /// Fails for an object that has not this field.
    Has(V, Fs),
    Print(V),
}

impl Node for ToyNode {
    fn operands(&self, f: &mut dyn FnMut(V)) {
        let (ToyNode::IsInt(v, _) | ToyNode::Has(v, _) | ToyNode::Print(v)) = self;
        f(*v);
    }

    fn operands_mut(&mut self, f: &mut dyn FnMut(&mut V)) {
        let (ToyNode::IsInt(v, _) | ToyNode::Has(v, _) | ToyNode::Print(v)) = self;
        f(v);
    }

    fn frame_state(&self) -> Option<Fs> {
        if let ToyNode::IsInt(_, fs) | ToyNode::Has(_, fs) = self { Some(*fs) } else { None }
    }

    fn set_frame_state(&mut self, to: Fs) {
        if let ToyNode::IsInt(_, fs) | ToyNode::Has(_, fs) = self {
            *fs = to;
        }
    }

    fn effect(&self) -> Effect {
        match self {
            ToyNode::IsInt(..) => Effect::Guard,
            ToyNode::Has(..) => Effect::Look(SHAPES),
            ToyNode::Print(_) => Effect::Write(Memory::ALL),
        }
    }
}

impl Language for Toy {
    type Node = ToyNode;
    type Func = &'static str;
    type Object = ();
    type Assumption = ();
}

const WORD: Access = Access::WORD;
const FIELD: Access = Access { anywhere: true, ..WORD };
/// What fields an object has, and what is in them.
const SHAPES: Memory = Memory::of(0);
const VALUES: Memory = Memory::of(1);

fn state(g: &mut Graph<Toy>, pc: u32, slots: &[V]) -> Fs {
    let slots = slots.iter().map(|&v| Slot::Value(v)).collect();
    g.add_state(FrameState { frames: vec![Frame { func: "f", pc, ret: None, slots }], ..FrameState::default() })
}

/// `for i in 0..n { <body> }`, where `n` is parameter 0 and `p` parameter 1.
struct Counting {
    g: Graph<Toy>,
    body: B,
    preheader: B,
    p: V,
    i: V,
    outside: Fs,
}

impl Counting {
    fn new() -> Self {
        let mut g = Graph::default();
        let preheader = Graph::<Toy>::ENTRY;
        let (header, body, end) = (g.add_block(), g.add_block(), g.add_block());
        let n = g.push(preheader, Op::Param(0), Rep::I32);
        let p = g.push(preheader, Op::Param(1), Rep::Word);
        let zero = g.push(preheader, Op::Bits(0), Rep::I32);
        let outside = state(&mut g, 1, &[zero, n, p]);
        g.push(preheader, Op::Jump(header), Rep::None);
        let i = g.push_phi(header, vec![zero], Rep::I32);
        let more = g.push(header, Op::Compare(Compare::Lt, i, n), Rep::Bool);
        g.push(header, Op::Branch(more, body, end), Rep::None);
        g.push(end, Op::Return(i), Rep::None);
        g.add_loop(Loop { header, preheader, state: outside });
        Self { g, body, preheader, p, i, outside }
    }

    fn push(&mut self, op: Op<ToyNode>, rep: Rep) -> V {
        self.g.push(self.body, op, rep)
    }

    fn close(mut self) -> Self {
        let one = self.push(Op::Bits(1), Rep::I32);
        let next = self.push(Op::Binary(Binary::Add, self.i, one), Rep::I32);
        self.push(Op::Jump(1), Rep::None);
        self.g.phi_mut(self.i).expect("a phi").push(next);
        self.g.verify().expect("a graph before");
        self.g.optimize();
        self.g.verify().expect("a graph after");
        self
    }

    fn is_outside(&self, v: V) -> bool {
        self.g.block(self.preheader).insts().contains(&v)
    }

    fn is_inside(&self, v: V) -> bool {
        self.g.block(self.body).insts().contains(&v)
    }
}

#[test]
fn a_guard_of_what_does_not_change_leaves_the_loop_with_its_state() {
    let mut c = Counting::new();
    let within = state(&mut c.g, 5, &[c.i, c.p]);
    let guard = c.push(Op::Language(ToyNode::IsInt(c.p, within)), Rep::None);
    let varies = c.push(Op::Overflowing(Overflowing::Add, c.i, c.i, within), Rep::I32);
    c.push(Op::Language(ToyNode::Print(varies)), Rep::None);
    let c = c.close();
    assert!(c.is_outside(guard));
    assert_eq!(c.g.inst(guard).op.frame_state(), Some(c.outside), "it goes back to the loop's head");
    assert_eq!(c.g.hoisted(), [(guard, within)]);
    assert!(c.is_inside(varies), "what depends on the round stays");
    assert_eq!(c.g.inst(varies).op.frame_state(), Some(within));
}

#[test]
fn a_load_leaves_the_loop_only_when_nothing_writes_and_it_is_safe_anywhere() {
    let run = |access: Access, writes: bool| {
        let mut c = Counting::new();
        let load = c.push(Op::Load(access, c.p, 8), Rep::I64);
        if writes {
            c.push(Op::Store(WORD, c.p, 16, load), Rep::None);
        } else {
            let zero = c.push(Op::Bits(0), Rep::I64);
            let ok = c.push(Op::Compare(Compare::Ne, load, zero), Rep::Bool);
            let fs = state(&mut c.g, 6, &[c.i]);
            c.push(Op::Check(ok, true, fs), Rep::None);
        }
        let c = c.close();
        assert_ne!(c.is_outside(load), c.is_inside(load));
        c.is_outside(load)
    };
    assert!(run(FIELD, false));
    assert!(!run(FIELD, true), "the store may change it");
    assert!(!run(WORD, false), "what comes before may be what makes it safe");
}

#[test]
fn a_guard_that_looks_at_memory_leaves_the_loop_only_when_nothing_writes() {
    for writes in [false, true] {
        let mut c = Counting::new();
        let within = state(&mut c.g, 5, &[c.i, c.p]);
        let guard = c.push(Op::Language(ToyNode::Has(c.p, within)), Rep::None);
        if writes {
            c.push(Op::Store(WORD, c.p, 16, c.p), Rep::None);
        }
        let c = c.close();
        assert_eq!((c.is_outside(guard), c.is_inside(guard)), (!writes, writes));
        assert_eq!(c.g.hoisted().len(), usize::from(!writes));
    }
}

#[test]
fn only_a_write_to_the_same_kind_of_memory_keeps_a_guard_and_a_load_in_the_loop() {
    // The guard and the load read shapes
    let run = |written: &[Memory]| {
        let mut c = Counting::new();
        let within = state(&mut c.g, 5, &[c.i, c.p]);
        let guard = c.push(Op::Language(ToyNode::Has(c.p, within)), Rep::None);
        let load = c.push(Op::Load(Access { memory: SHAPES, ..FIELD }, c.p, 8), Rep::I64);
        for &memory in written {
            c.push(Op::Store(Access { memory, ..WORD }, c.p, 16, load), Rep::None);
        }
        let read = state(&mut c.g, 6, &[c.i, load]);
        c.push(Op::Poll(read), Rep::None);
        let c = c.close();
        assert_eq!((c.is_inside(guard), c.is_inside(load)), (!c.is_outside(guard), !c.is_outside(load)));
        assert_eq!(c.is_outside(guard), c.is_outside(load));
        c.is_outside(guard)
    };
    assert!(run(&[]), "to ask whether to go on writes nothing");
    assert!(run(&[VALUES]));
    assert!(run(&[VALUES, Memory::of(31)]));
    assert!(!run(&[SHAPES]));
    assert!(!run(&[VALUES, SHAPES]), "one of the writes is enough");
    assert!(!run(&[VALUES.and(SHAPES)]));
    assert!(!run(&[Memory::ALL]));
    assert!(!run(&[Memory::of(32)]), "it shares the kind of shapes");
}

#[test]
fn a_load_of_several_kinds_stays_for_a_write_to_one() {
    for (written, outside) in [(SHAPES, false), (VALUES, false), (Memory::of(2), true)] {
        let mut c = Counting::new();
        let load = c.push(Op::Load(Access { memory: SHAPES.and(VALUES), ..FIELD }, c.p, 8), Rep::I64);
        c.push(Op::Store(Access { memory: written, ..WORD }, c.p, 16, load), Rep::None);
        assert_eq!(c.close().is_outside(load), outside, "{written:?}");
    }
}

#[test]
fn nothing_is_stored_where_nothing_writes() {
    for (memory, right) in [(Memory::NONE, false), (VALUES, true)] {
        let mut g: Graph<Toy> = Graph::default();
        let p = g.push(0, Op::Param(0), Rep::I64);
        let store = g.push(0, Op::Store(Access { memory, ..WORD }, p, 0, p), Rep::None);
        g.push(0, Op::Return(p), Rep::None);
        assert_eq!(g.verify(), if right { Ok(()) } else { Err(Invalid::Nowhere(store)) });
    }
}

#[test]
fn a_call_keeps_in_the_loop_only_what_reads_the_memory_it_writes() {
    for (written, throws, outside) in [(VALUES, false, true), (VALUES, true, true), (Memory::NONE, true, true), (SHAPES, false, false), (Memory::ALL, true, false)] {
        let mut c = Counting::new();
        let within = state(&mut c.g, 5, &[c.i, c.p]);
        let guard = c.push(Op::Language(ToyNode::Has(c.p, within)), Rep::None);
        let call = c.push(Op::Call(c.p, vec![c.p], written, throws.then_some(within)), Rep::I64);
        let c = c.close();
        assert_eq!((c.is_outside(guard), c.is_inside(call)), (outside, true), "{written:?} {throws}");
        assert_eq!(c.g.inst(call).op.frame_state(), throws.then_some(within));
    }
}

#[test]
fn whether_there_is_room_is_asked_in_every_round_and_only_when_somebody_wants_to_know() {
    for used in [true, false] {
        let mut c = Counting::new();
        let room = c.push(Op::Room, Rep::Bool);
        let fs = state(&mut c.g, 5, &[c.i]);
        if used {
            c.push(Op::Check(room, true, fs), Rep::None);
        }
        let c = c.close();
        assert_eq!((c.is_inside(room), c.is_outside(room)), (used, false));
    }
}

#[test]
fn a_call_nobody_needs_goes_unless_it_writes_or_throws() {
    for (written, throws, used, there) in [(Memory::NONE, false, false, false), (Memory::NONE, false, true, true), (Memory::NONE, true, false, true), (VALUES, false, false, true)] {
        let mut g: Graph<Toy> = Graph::default();
        let p = g.push(0, Op::Param(0), Rep::I64);
        let fs = state(&mut g, 0, &[p]);
        let call = g.push(0, Op::Call(p, vec![p], written, throws.then_some(fs)), Rep::I64);
        g.push(0, Op::Return(if used { call } else { p }), Rep::None);
        g.optimize();
        assert_eq!(g.block(0).insts().contains(&call), there, "{written:?} {throws} {used}");
    }
}

#[test]
fn the_state_of_a_call_cannot_read_what_it_gives() {
    let mut g: Graph<Toy> = Graph::default();
    let p = g.push(0, Op::Param(0), Rep::I64);
    let call = 1;
    let fs = state(&mut g, 0, &[call]);
    assert_eq!(g.push(0, Op::Call(p, Vec::new(), Memory::ALL, Some(fs)), Rep::I64), call);
    g.push(0, Op::Return(p), Rep::None);
    assert_eq!(g.verify(), Err(Invalid::Undefined(call, call)));
}

#[test]
fn a_division_stays_behind_its_check() {
    let mut c = Counting::new();
    let d = c.push(Op::Binary(Binary::Div, 0, 0), Rep::I32);
    c.push(Op::Language(ToyNode::Print(d)), Rep::None);
    let c = c.close();
    assert!(c.is_inside(d));
}

#[test]
fn a_guard_that_only_some_rounds_reach_stays() {
    let mut c = Counting::new();
    let (some, join) = (c.g.add_block(), c.g.add_block());
    let odd = c.push(Op::Convert(jellygas::Convert::Bits, c.i), Rep::Bool);
    c.push(Op::Branch(odd, some, join), Rep::None);
    let fs = state(&mut c.g, 7, &[c.i]);
    let guard = c.g.push(some, Op::Language(ToyNode::IsInt(c.p, fs)), Rep::None);
    c.g.push(some, Op::Jump(join), Rep::None);
    c.body = join;
    let c = c.close();
    assert_eq!(c.g.block(some).insts()[0], guard);
    assert_eq!(c.g.hoisted(), []);
}

#[test]
fn what_leaves_an_inner_loop_leaves_the_outer_one_too() {
    let mut g: Graph<Toy> = Graph::default();
    let (outer, inner, latch) = (g.add_block(), g.add_block(), g.add_block());
    let middle = g.add_block();
    let c = g.push(0, Op::Param(0), Rep::Bool);
    let fs = state(&mut g, 0, &[c]);
    g.push(0, Op::Jump(outer), Rep::None);
    g.push(outer, Op::Jump(middle), Rep::None);
    g.push(middle, Op::Jump(inner), Rep::None);
    let check = g.push(inner, Op::Check(c, true, fs), Rep::None);
    g.push(inner, Op::Branch(c, inner, latch), Rep::None);
    let end = g.add_block();
    g.push(latch, Op::Branch(c, outer, end), Rep::None);
    g.push(end, Op::Return(c), Rep::None);
    g.add_loop(Loop { header: outer, preheader: 0, state: fs });
    g.add_loop(Loop { header: inner, preheader: middle, state: fs });
    g.optimize();
    g.verify().expect("a graph");
    assert!(g.block(0).insts().contains(&check));
}

#[test]
fn a_loop_entered_another_way_is_left_alone() {
    let mut g: Graph<Toy> = Graph::default();
    let (pre, other, header, end) = (g.add_block(), g.add_block(), g.add_block(), g.add_block());
    let c = g.push(0, Op::Param(0), Rep::Bool);
    let fs = state(&mut g, 0, &[c]);
    g.push(0, Op::Branch(c, pre, other), Rep::None);
    g.push(pre, Op::Jump(header), Rep::None);
    g.push(other, Op::Jump(header), Rep::None);
    let check = g.push(header, Op::Check(c, true, fs), Rep::None);
    g.push(header, Op::Branch(c, header, end), Rep::None);
    g.push(end, Op::Return(c), Rep::None);
    g.add_loop(Loop { header, preheader: pre, state: fs });
    g.optimize();
    assert!(g.block(header).insts().contains(&check));
}

#[test]
fn what_only_a_frame_state_reads_lives_and_what_nobody_reads_goes() {
    let mut g: Graph<Toy> = Graph::default();
    let c = g.push(0, Op::Param(0), Rep::Bool);
    let (kept, dropped) = (g.push(0, Op::Bits(7), Rep::I64), g.push(0, Op::Bits(8), Rep::I64));
    let fs = state(&mut g, 3, &[kept]);
    g.push(0, Op::Check(c, true, fs), Rep::None);
    g.push(0, Op::Return(c), Rep::None);
    g.optimize();
    assert!(g.block(0).insts().contains(&kept));
    assert!(!g.block(0).insts().contains(&dropped));
}

#[test]
fn a_phi_of_one_value_is_that_value_also_in_frame_states() {
    let mut c = Counting::new();
    let same = c.g.push_phi(1, vec![c.p], Rep::Word);
    let differs = c.g.push_phi(1, vec![c.p], Rep::Word);
    let fs = state(&mut c.g, 4, &[same, differs]);
    c.push(Op::Poll(fs), Rep::None);
    let other = c.push(Op::Load(WORD, c.p, 0), Rep::Word);
    c.g.phi_mut(same).expect("a phi").push(same);
    c.g.phi_mut(differs).expect("a phi").push(other);
    let c = c.close();
    assert_eq!(c.g.state(fs).frames[0].slots, [Slot::Value(c.p), Slot::Value(differs)]);
    assert!(!c.g.block(1).insts().contains(&same) && c.g.block(1).insts().contains(&differs));
}

#[test]
fn an_input_from_a_block_nothing_reaches_goes_with_it() {
    let mut g: Graph<Toy> = Graph::default();
    let (dead, join) = (g.add_block(), g.add_block());
    let (a, b) = (g.push(0, Op::Param(0), Rep::I32), g.push(dead, Op::Bits(2), Rep::I32));
    g.push(dead, Op::Jump(join), Rep::None);
    g.push(0, Op::Jump(join), Rep::None);
    let phi = g.push_phi(join, vec![b, a], Rep::I32);
    g.push(join, Op::Return(phi), Rep::None);
    g.optimize();
    g.verify().expect("a graph");
    assert_eq!(g.block(join).preds(), [0]);
    assert_eq!(g.inst(phi).op, Op::Phi(vec![a]));
}

#[test]
fn verify_refuses_what_is_no_graph() {
    let mut open: Graph<Toy> = Graph::default();
    open.push(0, Op::Bits(0), Rep::I32);
    assert_eq!(open.verify(), Err(Invalid::Open(0)));

    let mut after: Graph<Toy> = Graph::default();
    let x = after.push(0, Op::Bits(0), Rep::I32);
    after.push(0, Op::Return(x), Rep::None);
    let second = after.push(0, Op::Return(x), Rep::None);
    assert_eq!(after.verify(), Err(Invalid::AfterEnd(second)));

    let mut early: Graph<Toy> = Graph::default();
    let sum = early.push(0, Op::Binary(Binary::Add, 1, 1), Rep::I32);
    let one = early.push(0, Op::Bits(1), Rep::I32);
    early.push(0, Op::Return(sum), Rep::None);
    assert_eq!(early.verify(), Err(Invalid::Undefined(sum, one)));

    // Only one of two ways to the end makes the value
    let mut arm: Graph<Toy> = Graph::default();
    let (left, end) = (arm.add_block(), arm.add_block());
    let c = arm.push(0, Op::Param(0), Rep::Bool);
    arm.push(0, Op::Branch(c, left, end), Rep::None);
    let made = arm.push(left, Op::Bits(1), Rep::I32);
    arm.push(left, Op::Jump(end), Rep::None);
    let ret = arm.push(end, Op::Return(made), Rep::None);
    assert_eq!(arm.verify(), Err(Invalid::Undefined(ret, made)));

    let mut phi: Graph<Toy> = Graph::default();
    let next = phi.add_block();
    let a = phi.push(0, Op::Bits(1), Rep::I32);
    phi.push(0, Op::Jump(next), Rep::None);
    let p = phi.push_phi(next, vec![a, a], Rep::I32);
    phi.push(next, Op::Return(p), Rep::None);
    assert_eq!(phi.verify(), Err(Invalid::Phi(p)));
}
