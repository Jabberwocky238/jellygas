//! The `llvm` ops a lowering makes, each from its struct: no text is written or read.

use mliruno::context::{At, Attr, AttrData, BlockId, Context, Op, RegionId, StaticSingleAssignment, Ty, TypeTrait, ValueId};
use mliruno::format::Dialects;
use mliruno::format::dialects::builtin::ModuleOp;
use mliruno::format::dialects::llvm::{
    AShrOp, AddOp, AllocaOp, AndOp, BitcastOp, BrOp, CallOp, CondBrOp, ConstantOp, CountLeadingZerosOp, CountTrailingZerosOp, FAddOp, FCeilOp, FCmpOp, FCmpPredicate, FDivOp, FFloorOp, FMulOp,
    FPExtOp, FPToSIOp, FPToUIOp, FPTruncOp, FSubOp, FTruncOp, GEPOp, ICmpOp, ICmpPredicate, IntToPtrOp, LLVMFuncOp, LShrOp, LlvmFunc, LlvmPtr, LoadOp, MaximumOp, MinimumOp, MulOp, OrOp, PtrToIntOp,
    ReturnOp, RoundEvenOp, SDivOp, SExtOp, SIToFPOp, SRemOp, SelectOp, ShlOp, SqrtOp, StoreOp, SubOp, TruncOp, UDivOp, UIToFPOp, URemOp, XOrOp, ZExtOp,
};

/// A module that is being made, and the function that is.
pub(crate) struct Unit<'c> {
    ssa: StaticSingleAssignment<'c>,
    ctx: &'c Context,
    dialects: &'c Dialects,
    module: BlockId,
    pointer: Ty,
    function: RegionId,
    /// Where ops go: the end of this block.
    at: BlockId,
}

impl<'c> Unit<'c> {
    pub(crate) fn new(ctx: &'c Context, dialects: &'c Dialects, mut ssa: StaticSingleAssignment<'c>) -> Self {
        let top = ssa.cfg().top();
        let module = dialects.create_op(&mut ssa, &ModuleOp::default(), At::End(top));
        let function = ssa.op(module).regions()[0];
        let module = ssa.region_mut(function).add_block();
        Self { ssa, ctx, dialects, module, pointer: LlvmPtr::default().ty(ctx), function, at: module }
    }

    pub(crate) fn finish(self) -> StaticSingleAssignment<'c> {
        self.ssa
    }

    fn int_attr(&self, ty: Ty, value: i64) -> Attr {
        self.ctx.attr(AttrData::int(value.into(), Some(ty)))
    }

    fn array_attr(&self, values: &[i64]) -> Attr {
        self.ctx.attr(AttrData::DenseArray { elem: Ty::I32, values: values.into() })
    }

    /// Starts the `llvm.func @name` of `words` words that gives one; its arguments.
    pub(crate) fn function(&mut self, name: &str, words: usize) -> Vec<ValueId> {
        let ty = LlvmFunc { inputs: vec![Ty::I64; words], result: Some(Ty::I64), variadic: false }.ty(self.ctx);
        let f = LLVMFuncOp { sym_name: self.ctx.attr(AttrData::Str { text: self.ctx.sym(name), ty: None }), function_type: self.ctx.attr(AttrData::Type(ty)), ..Default::default() };
        let f = self.dialects.create_op(&mut self.ssa, &f, At::End(self.module));
        self.function = self.ssa.op(f).regions()[0];
        let entry = self.block();
        self.start(entry);
        (0..words).map(|_| self.argument(entry, Ty::I64)).collect()
    }

    /// Ends the function: its blocks are laid out in `order`.
    pub(crate) fn lay_out(&mut self, order: &[BlockId]) {
        self.ssa.region_mut(self.function).reorder(order);
    }

    // ---- blocks ----

    pub(crate) fn block(&mut self) -> BlockId {
        self.ssa.region_mut(self.function).add_block()
    }

    pub(crate) fn argument(&mut self, b: BlockId, ty: Ty) -> ValueId {
        self.ssa.block_mut(b).add_arg(ty, None)
    }

    /// What follows goes into `b`.
    pub(crate) fn start(&mut self, b: BlockId) {
        self.at = b;
    }

    /// The block ops go to.
    pub(crate) fn at(&self) -> BlockId {
        self.at
    }

    // ---- ops ----

    fn op<T: Op>(&mut self, op: &T) {
        self.dialects.create_op(&mut self.ssa, op, At::End(self.at));
    }

    fn value<T: Op>(&mut self, op: &T) -> ValueId {
        let op = self.dialects.create_op(&mut self.ssa, op, At::End(self.at));
        self.ssa.op(op).results()[0]
    }

    pub(crate) fn ty(&self, v: ValueId) -> Ty {
        self.ssa.value(v).ty()
    }

    /// An integer constant.
    pub(crate) fn int(&mut self, res: Ty, value: i64) -> ValueId {
        let value = self.int_attr(res, value);
        self.value(&ConstantOp { value, res, ..Default::default() })
    }

    /// The zeros above the highest bit that is set, and below the lowest one; of 0 the width.
    pub(crate) fn clz(&mut self, in_: ValueId) -> ValueId {
        let (res, is_zero_poison) = (self.ty(in_), self.ctx.attr(AttrData::Bool(false)));
        self.value(&CountLeadingZerosOp { in_, is_zero_poison, res, ..Default::default() })
    }

    pub(crate) fn ctz(&mut self, in_: ValueId) -> ValueId {
        let (res, is_zero_poison) = (self.ty(in_), self.ctx.attr(AttrData::Bool(false)));
        self.value(&CountTrailingZerosOp { in_, is_zero_poison, res, ..Default::default() })
    }

    pub(crate) fn icmp(&mut self, predicate: ICmpPredicate, lhs: ValueId, rhs: ValueId) -> ValueId {
        self.value(&ICmpOp { lhs, rhs, predicate, res: Ty::I1, ..Default::default() })
    }

    pub(crate) fn fcmp(&mut self, predicate: FCmpPredicate, lhs: ValueId, rhs: ValueId) -> ValueId {
        self.value(&FCmpOp { lhs, rhs, predicate, res: Ty::I1, ..Default::default() })
    }

    pub(crate) fn select(&mut self, condition: ValueId, true_value: ValueId, false_value: ValueId) -> ValueId {
        let res = self.ty(true_value);
        self.value(&SelectOp { condition, true_value, false_value, res, ..Default::default() })
    }

    // ---- memory ----

    /// The word `address` as a pointer.
    pub(crate) fn pointer(&mut self, address: ValueId) -> ValueId {
        self.value(&IntToPtrOp { arg: address, res: self.pointer, ..Default::default() })
    }

    /// The pointer `off` bytes past `base`.
    pub(crate) fn offset(&mut self, base: ValueId, off: i32) -> ValueId {
        if off == 0 {
            return base;
        }
        let raw_constant_indices = self.array_attr(&[off.into()]);
        let elem_type = self.ctx.attr(AttrData::Type(Ty::I8));
        self.value(&GEPOp { base, raw_constant_indices, elem_type, res: self.pointer, ..Default::default() })
    }

    /// The address of `words` words on the stack.
    pub(crate) fn stack(&mut self, words: u32) -> ValueId {
        let (array_size, elem_type) = (self.int(Ty::I64, words.into()), self.ctx.attr(AttrData::Type(Ty::I64)));
        let arg = self.value(&AllocaOp { array_size, elem_type, res: self.pointer, ..Default::default() });
        self.value(&PtrToIntOp { arg, res: Ty::I64, ..Default::default() })
    }

    pub(crate) fn load(&mut self, addr: ValueId, res: Ty, volatile_: bool) -> ValueId {
        self.value(&LoadOp { addr, res, volatile_, ..Default::default() })
    }

    pub(crate) fn store(&mut self, value: ValueId, addr: ValueId) {
        self.op(&StoreOp { value, addr, ..Default::default() });
    }

    // ---- control ----

    /// Calls the function at the pointer `f` with words; it gives one.
    pub(crate) fn call(&mut self, f: ValueId, args: &[ValueId]) -> ValueId {
        let callee_operands = core::iter::once(f).chain(args.iter().copied()).collect();
        let op_bundle_sizes = self.array_attr(&[]);
        self.value(&CallOp { callee_operands, op_bundle_sizes, result: vec![Ty::I64], ..Default::default() })
    }

    pub(crate) fn br(&mut self, dest: BlockId, dest_operands: Vec<ValueId>) {
        self.op(&BrOp { dest, dest_operands, ..Default::default() });
    }

    pub(crate) fn cond_br(&mut self, condition: ValueId, (true_dest, true_dest_operands): (BlockId, Vec<ValueId>), (false_dest, false_dest_operands): (BlockId, Vec<ValueId>)) {
        self.op(&CondBrOp { condition, true_dest, true_dest_operands, false_dest, false_dest_operands, ..Default::default() });
    }

    pub(crate) fn ret(&mut self, word: ValueId) {
        self.op(&ReturnOp { arg: vec![word], ..Default::default() });
    }
}

/// Ops that give a value: of their operands' type, or at the type they are told.
macro_rules! ops {
    ({ $($name:ident: $op:ident($($x:ident),*);)* } as { $($to:ident: $convert:ident;)* }) => {
        impl Unit<'_> {
            $(pub(crate) fn $name(&mut self, $($x: ValueId),*) -> ValueId {
                let res = [$(self.ty($x)),*][0];
                self.value(&$op { $($x,)* res, ..Default::default() })
            })*

            $(pub(crate) fn $to(&mut self, arg: ValueId, res: Ty) -> ValueId {
                self.value(&$convert { arg, res, ..Default::default() })
            })*
        }
    };
}

ops!({
    add: AddOp(lhs, rhs);
    sub: SubOp(lhs, rhs);
    mul: MulOp(lhs, rhs);
    div_s: SDivOp(lhs, rhs);
    div_u: UDivOp(lhs, rhs);
    rem_s: SRemOp(lhs, rhs);
    rem_u: URemOp(lhs, rhs);
    and: AndOp(lhs, rhs);
    or: OrOp(lhs, rhs);
    xor: XOrOp(lhs, rhs);
    shl: ShlOp(lhs, rhs);
    shr_s: AShrOp(lhs, rhs);
    shr_u: LShrOp(lhs, rhs);
    fadd: FAddOp(lhs, rhs);
    fsub: FSubOp(lhs, rhs);
    fmul: FMulOp(lhs, rhs);
    fdiv: FDivOp(lhs, rhs);
    minimum: MinimumOp(a, b);
    maximum: MaximumOp(a, b);
    sqrt: SqrtOp(in_);
    ceil: FCeilOp(in_);
    floor: FFloorOp(in_);
    ftrunc: FTruncOp(in_);
    round_even: RoundEvenOp(in_);
} as {
    trunc: TruncOp;
    sext: SExtOp;
    zext: ZExtOp;
    signed_to_float: SIToFPOp;
    unsigned_to_float: UIToFPOp;
    float_trunc: FPTruncOp;
    float_ext: FPExtOp;
    float_to_signed: FPToSIOp;
    float_to_unsigned: FPToUIOp;
    bitcast: BitcastOp;
});
