//! The `llvm` ops a lowering makes, each from its struct: no text is written or read.

use mliruno::context::{Attribute, BlockId, Context, Extended, Op, RegionId, Ty, Type, ValueId};
use mliruno::format::dialects::builtin::ModuleOp;
use mliruno::format::dialects::llvm::{
    AShrOp, AddOp, AndOp, BitcastOp, BrOp, CallOp, CondBrOp, ConstantOp, CountLeadingZerosOp, CountTrailingZerosOp, FAddOp, FCeilOp, FCmpOp, FCmpPredicate, FDivOp, FFloorOp, FMulOp, FPExtOp,
    FPToSIOp, FPToUIOp, FPTruncOp, FSubOp, FTruncOp, GEPOp, ICmpOp, ICmpPredicate, IntToPtrOp, LLVMFuncOp, LShrOp, LoadOp, MaximumOp, MinimumOp, MulOp, OrOp, ReturnOp, RoundEvenOp, SDivOp, SExtOp,
    SIToFPOp, SRemOp, SelectOp, ShlOp, SqrtOp, StoreOp, SubOp, TruncOp, UDivOp, UIToFPOp, URemOp, XOrOp, ZExtOp,
};
use mliruno::format::{At, Dialects, SsaCfg};

/// An op of two operands of the type of its result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Binary {
    Add,
    Sub,
    Mul,
    DivS,
    DivU,
    RemS,
    RemU,
    And,
    Or,
    Xor,
    Shl,
    ShrS,
    ShrU,
    FAdd,
    FSub,
    FMul,
    FDiv,
    Minimum,
    Maximum,
}

/// An op of one operand of the type of its result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Unary {
    Sqrt,
    Ceil,
    Floor,
    Trunc,
    RoundEven,
    Clz,
    Ctz,
}

/// An op that gives its operand at another type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Convert {
    Trunc,
    SExt,
    ZExt,
    SignedToFloat,
    UnsignedToFloat,
    FloatTrunc,
    FloatExt,
    FloatToSigned,
    FloatToUnsigned,
    Bits,
}

/// A module that is being made, and the function that is.
pub(crate) struct Unit<'c> {
    ssa: SsaCfg<'c>,
    dialects: &'c Dialects,
    module: BlockId,
    pointer: Ty,
    function: RegionId,
    /// Where ops go: the end of this block.
    at: BlockId,
}

impl<'c> Unit<'c> {
    pub(crate) fn new(ctx: &Context, dialects: &'c Dialects) -> Self {
        let mut ssa = SsaCfg::new(ctx);
        let top = ssa.top();
        let module = dialects.create_op(&mut ssa, &ModuleOp::default(), At::End(top));
        let function = ssa.op(module).region(0);
        let module = ssa.region_mut(function).add_block();
        let pointer = ssa.interners().legacy_ty(&Self::llvm("llvm.ptr", None));
        Self { ssa, dialects, module, pointer, function, at: module }
    }

    pub(crate) fn finish(self) -> SsaCfg<'c> {
        self.ssa
    }

    /// A type of the dialect, which has them as a name and what is between its angle brackets.
    fn llvm(name: &'static str, body: Option<String>) -> Type<'static> {
        Type::Extended(Box::new(Extended { name: name.into(), body: body.map(Into::into), params: Vec::new() }))
    }

    /// Starts the `llvm.func @name` of `words` words that gives one; its arguments.
    pub(crate) fn function(&mut self, name: &str, words: usize) -> Vec<ValueId> {
        let params = vec!["i64"; words].join(", ");
        let f = LLVMFuncOp {
            sym_name: Attribute::Str { lit: String::from(name).into(), ty: None },
            function_type: Attribute::Type(Self::llvm("llvm.func", Some(format!("<i64 ({params})>")))),
            ..Default::default()
        };
        let f = self.dialects.create_op(&mut self.ssa, &f, At::End(self.module));
        self.function = self.ssa.op(f).region(0);
        let entry = self.block();
        self.start(entry);
        (0..words).map(|_| self.argument(entry, Ty::I64)).collect()
    }

    /// Ends the function: its blocks are laid out in `order`.
    pub(crate) fn lay_out(&mut self, order: Vec<BlockId>) {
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

    fn op<T: Op<'c>>(&mut self, op: &T) {
        self.dialects.create_op(&mut self.ssa, op, At::End(self.at));
    }

    fn value<T: Op<'c>>(&mut self, op: &T) -> ValueId {
        let op = self.dialects.create_op(&mut self.ssa, op, At::End(self.at));
        self.ssa.op(op).results()[0]
    }

    pub(crate) fn ty(&self, v: ValueId) -> Ty {
        self.ssa.value(v).ty_id()
    }

    /// An integer constant of `width` bits.
    pub(crate) fn int(&mut self, width: u32, value: i64) -> ValueId {
        let ty = Type::int(width);
        let res = self.ssa.interners().legacy_ty(&ty);
        self.value(&ConstantOp { value: Attribute::of_int(value.into(), ty), res, ..Default::default() })
    }

    pub(crate) fn binary(&mut self, op: Binary, lhs: ValueId, rhs: ValueId) -> ValueId {
        let res = self.ty(lhs);
        match op {
            Binary::Add => self.value(&AddOp { lhs, rhs, res, ..Default::default() }),
            Binary::Sub => self.value(&SubOp { lhs, rhs, res, ..Default::default() }),
            Binary::Mul => self.value(&MulOp { lhs, rhs, res, ..Default::default() }),
            Binary::DivS => self.value(&SDivOp { lhs, rhs, res, ..Default::default() }),
            Binary::DivU => self.value(&UDivOp { lhs, rhs, res, ..Default::default() }),
            Binary::RemS => self.value(&SRemOp { lhs, rhs, res, ..Default::default() }),
            Binary::RemU => self.value(&URemOp { lhs, rhs, res, ..Default::default() }),
            Binary::And => self.value(&AndOp { lhs, rhs, res, ..Default::default() }),
            Binary::Or => self.value(&OrOp { lhs, rhs, res, ..Default::default() }),
            Binary::Xor => self.value(&XOrOp { lhs, rhs, res, ..Default::default() }),
            Binary::Shl => self.value(&ShlOp { lhs, rhs, res, ..Default::default() }),
            Binary::ShrS => self.value(&AShrOp { lhs, rhs, res, ..Default::default() }),
            Binary::ShrU => self.value(&LShrOp { lhs, rhs, res, ..Default::default() }),
            Binary::FAdd => self.value(&FAddOp { lhs, rhs, res, ..Default::default() }),
            Binary::FSub => self.value(&FSubOp { lhs, rhs, res, ..Default::default() }),
            Binary::FMul => self.value(&FMulOp { lhs, rhs, res, ..Default::default() }),
            Binary::FDiv => self.value(&FDivOp { lhs, rhs, res, ..Default::default() }),
            Binary::Minimum => self.value(&MinimumOp { a: lhs, b: rhs, res, ..Default::default() }),
            Binary::Maximum => self.value(&MaximumOp { a: lhs, b: rhs, res, ..Default::default() }),
        }
    }

    pub(crate) fn unary(&mut self, op: Unary, in_: ValueId) -> ValueId {
        let res = self.ty(in_);
        // Of 0 they give the width
        let is_zero_poison = || Attribute::of_int(0, Type::int(1));
        match op {
            Unary::Sqrt => self.value(&SqrtOp { in_, res, ..Default::default() }),
            Unary::Ceil => self.value(&FCeilOp { in_, res, ..Default::default() }),
            Unary::Floor => self.value(&FFloorOp { in_, res, ..Default::default() }),
            Unary::Trunc => self.value(&FTruncOp { in_, res, ..Default::default() }),
            Unary::RoundEven => self.value(&RoundEvenOp { in_, res, ..Default::default() }),
            Unary::Clz => self.value(&CountLeadingZerosOp { in_, is_zero_poison: is_zero_poison(), res, ..Default::default() }),
            Unary::Ctz => self.value(&CountTrailingZerosOp { in_, is_zero_poison: is_zero_poison(), res, ..Default::default() }),
        }
    }

    pub(crate) fn convert(&mut self, op: Convert, arg: ValueId, res: Ty) -> ValueId {
        match op {
            Convert::Trunc => self.value(&TruncOp { arg, res, ..Default::default() }),
            Convert::SExt => self.value(&SExtOp { arg, res, ..Default::default() }),
            Convert::ZExt => self.value(&ZExtOp { arg, res, ..Default::default() }),
            Convert::SignedToFloat => self.value(&SIToFPOp { arg, res, ..Default::default() }),
            Convert::UnsignedToFloat => self.value(&UIToFPOp { arg, res, ..Default::default() }),
            Convert::FloatTrunc => self.value(&FPTruncOp { arg, res, ..Default::default() }),
            Convert::FloatExt => self.value(&FPExtOp { arg, res, ..Default::default() }),
            Convert::FloatToSigned => self.value(&FPToSIOp { arg, res, ..Default::default() }),
            Convert::FloatToUnsigned => self.value(&FPToUIOp { arg, res, ..Default::default() }),
            Convert::Bits => self.value(&BitcastOp { arg, res, ..Default::default() }),
        }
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
        let raw_constant_indices = Attribute::DenseArray { ty: Type::int(32), values: vec![i64::from(off)].into() };
        self.value(&GEPOp { base, raw_constant_indices, elem_type: Attribute::Type(Type::int(8)), res: self.pointer, ..Default::default() })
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
        let op_bundle_sizes = Attribute::DenseArray { ty: Type::int(32), values: Vec::new().into() };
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
