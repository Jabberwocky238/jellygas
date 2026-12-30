//! A frame of the interpreter, as compiled code describes it and as the stack has it.

/// `S` is what is said of its registers: values of a graph in a [`FrameState`](crate::FrameState), a [`Window`](crate::Window) on the [`Stack`](crate::Stack).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame<F, S> {
    pub func: F,
    /// The instruction to go on at.
    pub pc: u32,
    /// The register of the frame that called it which its result goes to; `None` when what called it is no frame.
    pub ret: Option<u32>,
    pub slots: S,
}
