//! Graphs to machine code: their `llvm.func`s (`lower.rs`) are optimized, instructions selected and registers allocated by mliruno.

use std::sync::Arc;

use mliruno::context::RegionId;
use mliruno::format::dialects::builtin::BuiltinDialect;
use mliruno::format::dialects::func::{FuncDialect, FuncOp};
use mliruno::format::dialects::llvm::LlvmDialect;
use mliruno::format::{Dialect, Dialects, SsaCfg};
use mliruno::pass::{Canonicalize, CommonSubexpressionElimination, LoopHoist, P64, PassCx, PassManager};

use crate::lower::Lower;
use crate::unit::Unit;
use crate::{Compiled, Graph, Host, Language};

/// Heads of innermost loops are aligned to a fetch block, unless that takes more padding than this.
const LOOP_ALIGN: usize = 16;
const LOOP_MAX_PAD: usize = 8;

/// What is known of the host's instructions. It takes long to put together (tens of milliseconds for x86) and is only read then: every backend of a process
/// can have the same.
#[derive(Clone)]
pub struct Isa(Arc<Dialects>);

/// Compiles for the host, on one thread.
pub struct Backend {
    dialects: Arc<Dialects>,
    ctx: mliruno::context::Context,
    pipeline: PassManager,
}

impl Default for Isa {
    fn default() -> Self {
        let mut dialects = Dialects::new();
        #[cfg(target_arch = "aarch64")]
        dialects.add(mliruno::format::dialects::aarch64::Aarch64::default());
        #[cfg(target_arch = "x86_64")]
        dialects.add(<mliruno::format::dialects::x86::X86>::default());
        #[cfg(target_arch = "riscv64")]
        {
            let mut isa = mliruno::format::dialects::riscv::Riscv::<mliruno::format::dialects::riscv::Rv64>::default();
            isa.register_c();
            dialects.add(isa);
        }
        let mut f = FuncDialect::default();
        f.register_op::<FuncOp>();
        dialects.add(f);
        dialects.add(BuiltinDialect::all());
        dialects.add(LlvmDialect::all());
        Self(Arc::new(dialects))
    }
}

impl Isa {
    pub fn backend(&self) -> Backend {
        let pipeline = PassManager::new().add(Canonicalize::new()).add(CommonSubexpressionElimination::new()).add(LoopHoist::<P64>::new()).add(Canonicalize::new());
        #[cfg(target_arch = "aarch64")]
        let pipeline = {
            let mut lower = mliruno::pass::LlvmToAarch64::new();
            crate::a64::register(lower.rules_mut());
            pipeline.add(lower).add(mliruno::pass::Aarch64RegAlloc::new())
        };
        #[cfg(target_arch = "x86_64")]
        let pipeline = pipeline.add(mliruno::pass::LlvmToX86::new()).add(mliruno::pass::X86ExtElim::new()).add(mliruno::pass::X86RegAlloc::new());
        // RV64GC, LP64D
        #[cfg(target_arch = "riscv64")]
        let pipeline = pipeline.add(<mliruno::pass::LlvmToRiscv>::rv64()).add(<mliruno::pass::RiscvRegAlloc>::new());
        let mut ctx = mliruno::context::Context::new();
        self.0.declare_traits(&mut ctx);
        Backend { dialects: Arc::clone(&self.0), ctx, pipeline }
    }
}

impl Backend {
    /// The machine code of `g`, a function of `params` words that gives one, and where it leaves. The first word is the address of its [`Context`](crate::Context).
    ///
    /// It has no node of the language any more ([`Graph::expand`]). An error says what in it there is no code for; the interpreter does as well.
    pub fn compile<L: Language>(&self, g: &Graph<L>, params: usize, host: &Host) -> Result<Compiled, String> {
        g.verify().map_err(|e| format!("not a graph: {e:?}"))?;
        let (unit, exits) = Lower::run(g, params, host, Unit::new(&self.ctx, &self.dialects))?;
        Ok(Compiled { code: self.assemble(unit.finish())?, exits })
    }

    fn assemble(&self, mut ssa: SsaCfg<'_>) -> Result<Vec<u8>, String> {
        let exec = functable::SingleThreadExecutor;
        self.pipeline.run(PassCx::new(&self.ctx, &self.dialects), &mut ssa, &exec).map_err(|e| format!("{e}\n{}", self.dialects.print(&self.ctx, &ssa, false, &exec)))?;
        let body = Self::body(&ssa).ok_or("no function is left")?;
        let (code, fixups) = self.dialects.print_mc(&self.ctx, &ssa, body, LOOP_ALIGN, LOOP_MAX_PAD).map_err(|e| e.to_string())?.into_parts();
        // Everything outside is called by address, so nothing is left to patch
        fixups.first().map_or(Ok(code), |x| Err(format!("the code refers to {:?}", x.target)))
    }

    /// The body of the one `func.func`, at the top or in the `builtin.module`.
    fn body(ssa: &SsaCfg<'_>) -> Option<RegionId> {
        let mut blocks = vec![ssa.top()];
        while let Some(b) = blocks.pop() {
            for op in ssa.block(b).ops() {
                let op = ssa.op(op);
                if op.get::<FuncOp>().is_some() {
                    return op.regions().first().copied();
                }
                if op.name() == "builtin.module" {
                    blocks.extend(op.regions().iter().flat_map(|&r| ssa.region(r).blocks()));
                }
            }
        }
        None
    }
}
