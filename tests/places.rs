//! The builder, for a language that knows where its memory is: what places have, what objects become, and loops entered in the middle, run as machine code.

use jellygas::{Access, Backend, Binary, Code, Compare, Context, Convert, Fact, Flow, Graph, Here, Host, Inlining, Isa, Language, Node, Op, Rep, Slot, Source, Step, V};

/// The value is not 0.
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
struct Cells;

impl Language for Cells {
    type Node = Check;
    type Func = u32;
    type Object = u64;
    type Assumption = ();
}

/// A `Rep::Word` is what comes from outside and an integer a `Rep::I64`. Register 0 is the address of the cells.
#[derive(Clone, Copy, Debug)]
enum I {
    Int(usize, u64),
    /// Of a cell.
    Get(usize, i32),
    Put(i32, usize),
    /// Somebody else may read and write the cells.
    Call,
    Add(usize, usize, usize),
    /// Has the integer checked, unless that is known.
    Check(usize),
    /// An object of a kind without fields.
    New(usize, u64),
    /// Has the object be of the next kind, with one more field.
    Grow(usize, usize),
    Less(usize, usize, u32),
    /// Looks up a constant in the first block.
    Early(usize, u64),
    Return(usize),
}

#[derive(Clone, Debug, PartialEq)]
struct Checked(V);

impl Fact for Checked {
    fn lasts(&self) -> bool {
        false
    }

    fn map(&self, f: &dyn Fn(V) -> V) -> Option<Self> {
        Some(Self(f(self.0)))
    }
}

struct Toy {
    code: Vec<I>,
    peels: bool,
    /// Whether it asks to go on where its toll is taken.
    asks: bool,
}

type At<'h> = Here<'h, Toy>;

impl Toy {
    fn int(h: &mut At<'_>, r: usize) -> V {
        let v = h.get(r);
        if h.graph().inst(v).rep == Rep::I64 {
            return v;
        }
        let x = h.push(Op::Convert(Convert::Bits, v), Rep::I64);
        h.refine(v, x);
        x
    }
}

impl Source for Toy {
    type Language = Cells;
    type Fact = Checked;
    const DISTINCT: bool = true;

    fn func(&self) -> u32 {
        0
    }

    fn instructions(&self) -> usize {
        self.code.len()
    }

    fn registers(&self) -> usize {
        6
    }

    fn peels(&self) -> bool {
        self.peels
    }

    fn price(&self, _: u32) -> u32 {
        1
    }

    fn toll(&self) -> u32 {
        5
    }

    fn poll(&self, h: &mut At<'_>) -> Result<(), String> {
        if self.asks {
            let fs = h.state();
            h.push(Op::Poll(fs), Rep::None);
        }
        Ok(())
    }

    fn inlining(&self) -> Inlining {
        Inlining { depth: 0, ..Inlining::default() }
    }

    fn step(&self, pc: u32) -> Step {
        let (mut reads, writes, target, next) = match self.code[pc as usize] {
            I::Int(d, _) | I::New(d, _) | I::Early(d, _) | I::Get(d, _) => (vec![], Some(d), None, true),
            I::Put(_, a) | I::Check(a) => (vec![a], None, None, true),
            I::Call => (vec![], None, None, true),
            I::Add(d, a, b) => (vec![a, b], Some(d), None, true),
            I::Grow(d, a) => (vec![d, a], Some(d), None, true),
            I::Less(a, b, t) => (vec![a, b], None, Some(t), true),
            I::Return(a) => (vec![a], None, None, false),
        };
        reads.push(0);
        Step { reads, writes: writes.into_iter().collect(), targets: target.into_iter().collect(), seldom: Vec::new(), next }
    }

    /// Register 1 is the other argument; it is also what the others have when the code is entered in the middle.
    fn enter(&self, h: &mut At<'_>) -> Result<(), String> {
        let cells = h.push(Op::Param(1), Rep::I64);
        h.set(0, cells);
        for r in 1..self.registers() {
            let v = h.push(Op::Param(2), Rep::Word);
            h.set(r, v);
        }
        Ok(())
    }

    fn enter_inlined(&self, _: &mut At<'_>, _: &[V]) -> Result<(), String> {
        Err("no calls".into())
    }

    fn translate(&self, h: &mut At<'_>) -> Result<Flow<Self>, String> {
        let next = h.pc() + 1;
        match self.code[h.pc() as usize] {
            I::Int(d, x) => {
                let v = h.push(Op::Bits(x), Rep::I64);
                h.set(d, v);
            }
            I::Get(d, i) => {
                let cells = h.get(0);
                let v = h.pending(cells, 8 * i).unwrap_or_else(|| {
                    let v = h.push(Op::Load(Access::WORD, cells, 8 * i), Rep::I64);
                    h.seen(cells, 8 * i, v);
                    v
                });
                h.set(d, v);
            }
            I::Put(i, a) => h.put_off(h.get(0), 8 * i, h.get(a)),
            I::Call => {
                h.flush()?;
                h.forget_places(|_, _| false);
                h.forget(|_| false);
            }
            I::Add(d, a, b) => {
                let (a, b) = (Self::int(h, a), Self::int(h, b));
                let v = h.push(Op::Binary(Binary::Add, a, b), Rep::I64);
                h.set(d, v);
            }
            I::Check(a) => {
                let v = h.get(a);
                if !h.facts().contains(&Checked(v)) {
                    let fs = h.state();
                    h.push(Op::Language(Check(v, fs)), Rep::None);
                    h.learn(Checked(v));
                }
            }
            I::New(d, kind) => {
                let v = h.create(kind, Vec::new());
                h.set(d, v);
            }
            I::Grow(d, a) => {
                let (o, x) = (h.get(d), h.get(a));
                if let Some((&kind, fields)) = h.object(o) {
                    let fields = fields.iter().copied().chain([x]).collect();
                    h.change(o, kind + 1, fields)?;
                }
            }
            I::Less(a, b, t) => {
                let (a, b) = (Self::int(h, a), Self::int(h, b));
                let c = h.push(Op::Compare(Compare::Lt, a, b), Rep::Bool);
                return Ok(Flow::Branch(c, t, next));
            }
            I::Early(d, x) => {
                let v = h.early(|h, _| h.push(Op::Bits(x), Rep::I64)).ok_or("no first block")?;
                h.set(d, v);
            }
            I::Return(a) => return Ok(Flow::Return(h.get(a))),
        }
        Ok(Flow::Next)
    }

    /// 1000 for each kind, and the fields.
    fn make(&self, h: &mut At<'_>, kind: &u64, fields: &[V]) -> Result<V, String> {
        let mut sum = h.push(Op::Bits(1000 * kind), Rep::I64);
        for &f in fields {
            sum = h.push(Op::Binary(Binary::Add, sum, f), Rep::I64);
        }
        Ok(sum)
    }

    fn write(&self, h: &mut At<'_>, address: V, offset: i32, value: V) -> Result<(), String> {
        h.push(Op::Store(Access::WORD, address, offset, value), Rep::None);
        Ok(())
    }

    fn join(&self, a: Rep, b: Rep) -> Option<Rep> {
        Some(if a == b { a } else { Rep::Word })
    }

    fn convert(&self, h: &mut At<'_>, v: V, to: Rep) -> Result<V, String> {
        Ok(h.push(Op::Convert(Convert::Bits, v), to))
    }
}

fn build(code: Vec<I>, at: u32, peels: bool) -> Graph<Cells> {
    let mut g = Graph::build(&Toy { code, peels, asks: true }, at).expect("a graph");
    g.verify().unwrap_or_else(|e| panic!("{e:?}\n{}", g.dump()));
    g.optimize();
    g.verify().unwrap_or_else(|e| panic!("{e:?}\n{}", g.dump()));
    g
}

/// How many of the graph's instructions `f` says yes to.
fn count(g: &Graph<Cells>, f: impl Fn(&Op<Check>, Rep) -> bool) -> usize {
    g.blocks().flat_map(|(_, b)| b.insts()).filter(|&&v| f(&g.inst(v).op, g.inst(v).rep)).count()
}

/// What the code charges, and where.
fn charges(asks: bool) -> Vec<Op<Check>> {
    let g = Graph::build(&Toy { code: vec![I::Int(2, 1), I::Return(2)], peels: false, asks }, 0).expect("a graph");
    g.blocks().flat_map(|(_, b)| b.insts()).map(|&v| g.inst(v).op.clone()).filter(|op| matches!(op, Op::Charge(_) | Op::Poll(_))).collect()
}

#[test]
fn what_is_owed_is_paid_before_somebody_asks_and_else_with_the_rest() {
    assert!(matches!(charges(true)[..], [Op::Charge(5), Op::Poll(_), Op::Charge(2)]), "{:?}", charges(true));
    assert!(matches!(charges(false)[..], [Op::Charge(7)]), "{:?}", charges(false));
}

fn loads(g: &Graph<Cells>) -> usize {
    count(g, |op, _| matches!(op, Op::Load(..)))
}

fn stores(g: &Graph<Cells>) -> usize {
    count(g, |op, _| matches!(op, Op::Store(..)))
}

fn checks(g: &Graph<Cells>) -> usize {
    count(g, |op, _| matches!(op, Op::Language(_)))
}

const LEFT: u64 = 0xDEAD;

jellygas::native_fn! {
    fn resume(_: *mut Context) -> u64 {
        LEFT
    }
}

jellygas::native_fn! {
    fn poll(_: *mut Context) -> u64 {
        0
    }
}

/// What the code gives for `n`, and what it leaves in the cells.
fn run(mut g: Graph<Cells>, mut cells: [u64; 2], n: u64) -> (u64, [u64; 2]) {
    thread_local! {
        static BACKEND: Backend = Isa::default().backend();
    }
    g.expand(|&Check(v, fs), c| {
        let zero = c.push(Op::Bits(0), c.graph().inst(v).rep);
        let some = c.push(Op::Compare(Compare::Ne, v, zero), Rep::Bool);
        c.check(some, true, fs, 1);
        None
    });
    let host = Host { resume: resume as *const () as usize, poll: poll as *const () as usize, first: 0, values: <Context>::AT };
    let made = BACKEND.with(|b| b.compile(&g, "f", 3, &host)).unwrap_or_else(|e| panic!("{e}\n{}", g.dump()));
    let mut code = Code::new().expect("a code cache");
    let at = code.install(made).expect("memory");
    let f: jellygas::native_fn!(fn(*mut Context, *mut u64, u64) -> u64) = unsafe { core::mem::transmute(at) };
    let mut cx = Box::new(Context::new(1_000_000));
    (f(&raw mut *cx, cells.as_mut_ptr(), n), cells)
}

/// Adds 1 to cell 0 until it is `r1`, with `more` in the loop.
fn counter(before: &[I], more: &[I]) -> Vec<I> {
    let at = u32::try_from(before.len()).expect("a short code") + 1;
    let around = [I::Get(3, 0), I::Add(3, 3, 2), I::Put(0, 3)];
    before.iter().chain(&[I::Int(2, 1)]).chain(&around).chain(more).chain(&[I::Less(3, 1, at), I::Return(3)]).copied().collect()
}

#[test]
fn a_cell_a_loop_counts_in_is_read_before_it_and_written_after_it() {
    let g = build(counter(&[I::Get(4, 0)], &[]), 0, false);
    assert_eq!((loads(&g), stores(&g)), (1, 1), "{}", g.dump());
    let after = g.blocks().filter(|(_, b)| b.insts().iter().any(|&v| matches!(g.inst(v).op, Op::Store(..)))).all(|(_, b)| b.insts().iter().any(|&v| matches!(g.inst(v).op, Op::Return(_))));
    assert!(after, "{}", g.dump());
    assert_eq!(run(g, [3, 9], 20), (20, [20, 9]));
}

#[test]
fn a_cell_somebody_else_may_write_is_read_and_written_in_every_round() {
    let g = build(counter(&[I::Get(4, 0)], &[I::Call]), 0, false);
    assert_eq!((loads(&g), stores(&g)), (1, 1), "{}", g.dump());
    let of = |op: fn(&Op<Check>) -> bool| g.blocks().filter(|(_, b)| b.insts().iter().any(|&v| op(&g.inst(v).op))).map(|x| x.0).collect::<Vec<_>>();
    assert_eq!(of(|op| matches!(op, Op::Load(..))), of(|op| matches!(op, Op::Store(..))), "both are in the loop\n{}", g.dump());
    assert_eq!(run(g, [3, 9], 20), (20, [20, 9]));
}

#[test]
fn a_cell_nobody_has_read_before_a_loop_is_right_after_it() {
    let g = build(counter(&[], &[I::Put(1, 3)]), 0, false);
    assert_eq!(run(g, [3, 9], 20), (20, [20, 20]));
}

#[test]
fn where_ways_meet_a_cell_has_what_its_way_put_there() {
    // Cell 0 is written on one way, and cell 1 on the other
    let code = |more: &[I]| {
        let ways = [I::Get(2, 0), I::Get(3, 1), I::Less(2, 1, 5), I::Put(1, 1), I::Less(3, 2, 6), I::Put(0, 1)];
        ways.iter().chain(more).chain(&[I::Get(4, 0), I::Return(4)]).copied().collect::<Vec<_>>()
    };
    let want = |[mut a, mut b]: [u64; 2], n: u64| {
        if a < n || {
            let was = core::mem::replace(&mut b, n);
            was >= a
        } {
            a = n;
        }
        (a, [a, b])
    };
    for more in [&[][..], &[I::Call][..]] {
        for (cells, n) in [([3, 9], 20), ([30, 9], 20), ([5, 9], 5), ([30, 40], 20)] {
            assert_eq!(run(build(code(more), 0, false), cells, n), want(cells, n), "{cells:?} {n} {more:?}");
        }
    }
}

#[test]
fn the_first_round_of_a_loop_entered_in_the_middle_tells_the_types_of_the_others() {
    // The inner loop adds 1 to r3 until it is r1, and the outer one starts that again until r4 is 40
    let code = vec![I::Int(4, 0), I::Int(3, 0), I::Int(2, 1), I::Add(3, 3, 2), I::Less(3, 1, 2), I::Add(4, 4, 3), I::Int(5, 40), I::Less(4, 5, 1), I::Return(4)];
    let words = |g: &Graph<Cells>| count(g, |op, rep| matches!(op, Op::Phi(_)) && rep == Rep::Word);
    let (whole, apart) = (build(code.clone(), 2, false), build(code, 2, true));
    assert!(words(&whole) > 0, "{}", whole.dump());
    assert_eq!(words(&apart), 0, "{}", apart.dump());
    // Entered with 3 in every register: 7, 10, 13 and so on
    assert_eq!(run(whole, [0, 0], 3), (40, [0, 0]));
    assert_eq!(run(apart, [0, 0], 3), (40, [0, 0]));
}

#[test]
fn a_fact_goes_around_a_loop_until_a_way_back_makes_it_wrong() {
    use I::{Add, Call, Check, Int, Less, Return};
    let around = |body: &[I]| {
        let before = [Int(3, 0), Int(2, 1), Int(4, 7), Check(4)];
        before.iter().chain(body).chain(&[Check(4), Add(3, 3, 2), Less(3, 1, 4), Return(4)]).copied().collect::<Vec<_>>()
    };
    let g = build(around(&[]), 0, false);
    assert_eq!(checks(&g), 1, "{}", g.dump());
    assert_eq!(run(g, [0, 0], 5).0, 7);
    let g = build(around(&[Call]), 0, false);
    assert_eq!(checks(&g), 2, "{}", g.dump());
    // Another value in every round
    let g = build(around(&[Add(4, 4, 2)]), 0, false);
    assert_eq!(checks(&g), 2, "{}", g.dump());
    assert_eq!(run(g, [0, 0], 5).0, 12);
}

#[test]
fn an_object_that_became_something_else_on_one_way_is_made_where_they_meet() {
    use I::{Add, Get, Grow, Int, Less, New, Put, Return};
    let g = build(vec![New(2, 1), Int(3, 5), Grow(2, 3), Return(2)], 0, false);
    assert_eq!(run(g, [0, 0], 1).0, 2005);
    let ways = vec![New(2, 1), Int(3, 5), Grow(2, 3), Less(3, 1, 5), Grow(2, 3), Return(2)];
    assert_eq!([4, 6].map(|n| run(build(ways.clone(), 0, false), [0, 0], n).0), [3010, 2005]);
    // Around a loop it can be of one kind only
    let around = vec![New(2, 1), Int(3, 0), Int(4, 1), Add(3, 3, 4), Grow(2, 3), Less(3, 1, 3), Return(2)];
    let g = Graph::build(&Toy { code: around, peels: false, asks: true }, 0).expect("a graph");
    g.verify().expect("a graph");
    // One that is only in a cell
    let g = build(vec![New(2, 1), Put(0, 2), Get(3, 0), Return(3)], 0, false);
    assert_eq!(run(g, [0, 0], 1), (1000, [1000, 0]));
}

#[test]
fn what_is_looked_up_early_is_there_on_every_way() {
    use I::{Add, Early, Int, Less, Return};
    let g = build(vec![Int(2, 1), Int(3, 0), Early(4, 11), Add(3, 3, 4), Less(3, 1, 2), Return(3)], 0, false);
    let at = g.blocks().find(|(_, b)| b.insts().iter().any(|&v| matches!(g.inst(v).op, Op::Bits(11)))).expect("the constant").0;
    assert_eq!(at, Graph::<Cells>::ENTRY);
    assert_eq!(run(g, [0, 0], 30).0, 33);
}

#[test]
fn a_state_has_only_the_stores_that_are_put_off() {
    let g = build(vec![I::Get(2, 0), I::Put(1, 2), I::Check(2), I::Return(2)], 0, false);
    let fs = g.blocks().flat_map(|(_, b)| b.insts()).find_map(|&v| if let Op::Language(Check(_, fs)) = g.inst(v).op { Some(fs) } else { None }).expect("a check");
    assert!(matches!(g.state(fs).writes[..], [(_, 8, Slot::Value(_))]), "{:?}", g.state(fs).writes);
    assert_eq!(run(g, [0, 0], 1).0, LEFT);
}
