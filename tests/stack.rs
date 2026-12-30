//! Frames as windows of one stack.

use jellygas::{Full, Kind, Stack, StackCode};

/// The kinds of the registers, at every instruction but 9, where all are dead.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Code(&'static [Kind]);

use Kind::{Raw, Ref, Value};

impl StackCode for Code {
    fn registers(&self) -> usize {
        self.0.len()
    }

    fn blank(&self) -> u64 {
        7
    }

    fn kind(&self, pc: u32, register: usize) -> Kind {
        if pc == 9 { Raw } else { self.0[register] }
    }
}

const FOUR: Code = Code(&[Value, Raw, Ref, Value]);
const TWO: Code = Code(&[Ref, Raw]);

fn stack() -> Stack<Code> {
    Stack::new(12, 4)
}

#[test]
fn a_call_takes_its_arguments_where_they_are_and_puts_its_result_where_it_is_wanted() {
    let mut s = stack();
    s.enter(FOUR, &[1, 2]).expect("room");
    assert_eq!(s.registers(), [1, 2, 7, 7]);
    s.registers()[2..].copy_from_slice(&[30, 40]);
    // Its window is the caller's registers from 2 on
    s.call(FOUR, 2, 2, 1).expect("room");
    assert_eq!(s.registers(), [30, 40, 7, 7]);
    s.registers()[3] = 99;
    assert_eq!(s.leave(3, 1), FOUR);
    assert_eq!(s.registers()[..2], [1, 99]);
    assert_eq!(s.registers().len(), 4, "the caller has all its registers again");
    s.leave(0, 2);
    assert_eq!((s.take(2).collect::<Vec<_>>(), s.depth()), (vec![1, 99], 0));
}

#[test]
fn a_call_with_arguments_from_anywhere_leaves_the_callers_registers() {
    let mut s = stack();
    s.enter(FOUR, &[1, 2, 3, 4]).expect("room");
    s.call_with(TWO, &[5], 0).expect("room");
    assert_eq!(s.registers(), [5, 7]);
    s.leave(0, 1);
    assert_eq!(s.registers(), [5, 2, 3, 4]);
}

#[test]
fn a_tail_call_takes_the_place_of_its_frame_also_when_there_is_no_room_for_another() {
    let mut s = Stack::new(12, 2);
    s.enter(FOUR, &[1, 2, 3, 4]).expect("room");
    s.call(TWO, 2, 2, 0).expect("room");
    for _ in 0..100 {
        s.registers()[1] += 1;
        s.tail_call(TWO, 1, 1).expect("its own place");
        assert_eq!((s.depth(), s.registers().to_vec()), (2, vec![s.registers()[0], 7]));
        s.registers()[1] = s.registers()[0];
    }
    s.leave(0, 1);
    assert_eq!(s.registers()[..2], [104, 2]);
    assert_eq!(s.tail_call(Code(&[Raw; 13]), 0, 0), Err(Full));
}

#[test]
fn what_does_not_fit_changes_nothing() {
    let mut s = stack();
    s.enter(FOUR, &[1]).expect("room");
    assert_eq!(s.enter(Code(&[Raw; 9]), &[]), Err(Full));
    assert_eq!(s.call(Code(&[Raw; 12]), 1, 1, 0), Err(Full));
    for _ in 0..3 {
        s.call_with(Code(&[]), &[], 0).expect("room");
    }
    assert_eq!(s.call_with(Code(&[]), &[], 0), Err(Full), "too many frames");
    while s.depth() > 1 {
        s.unwind();
    }
    assert_eq!(s.registers(), [1, 7, 7, 7]);
}

#[test]
fn the_collector_sees_each_reference_once_and_no_number() {
    let mut s = stack();
    s.enter(FOUR, &[1, 2, 3, 4]).expect("room");
    // Registers 2 and 3 are the callee's now
    s.call(TWO, 2, 2, 0).expect("room");
    s.enter(FOUR, &[10, 20, 30, 40]).expect("room");
    let mut seen = Vec::new();
    s.roots(|kind, word| {
        seen.push((kind, *word));
        *word += 100;
    });
    seen.sort_by_key(|x| x.1);
    assert_eq!(seen, [(Value, 1), (Ref, 3), (Value, 10), (Ref, 30), (Value, 40)]);
    assert_eq!(s.registers(), [110, 20, 130, 140], "what moved is found again");
    s.frame_mut().expect("a frame").pc = 9;
    let mut n = 0;
    s.roots(|_, _| n += 1);
    assert_eq!(n, 2, "the dead are not looked at");
}

#[test]
fn unwinding_drops_a_frame_and_what_it_had() {
    let mut s = stack();
    assert!(s.unwind().is_none());
    s.enter(FOUR, &[1, 2, 3, 4]).expect("room");
    s.call(TWO, 3, 1, 0).expect("room");
    assert_eq!(s.unwind(), Some(TWO));
    assert_eq!((s.registers().len(), &s.registers()[..3]), (4, &[1, 2, 3][..]));
    assert_eq!(s.unwind(), Some(FOUR));
    assert_eq!((s.depth(), s.registers().len()), (0, 0));
}
