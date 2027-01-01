//! Graphs to machine code: their `llvm.func`s (`lower.rs`) are optimized, instructions selected and registers allocated by mliruno.

use std::sync::Arc;

use functable::SingleThreadExecutor;
use mliruno::context::{ControlFlowGraph, RegionId, StaticSingleAssignment};
use mliruno::format::dialects::builtin::{BuiltinDialect, ModuleOp};
use mliruno::format::dialects::func::{FuncDialect, FuncOp};
use mliruno::format::dialects::llvm::LlvmDialect;
use mliruno::format::{Dialect, Dialects};
use mliruno::pass::{Behaviors, CommonSubexpressionElimination, LoopHoist, P64, PassManager};
use mliruno::target::CodeBlock;

use crate::graph::{Graph, Language};
use crate::lower::Lower;
use crate::lower::{Exit, Host};
use crate::unit::Unit;

/// Heads of innermost loops are aligned to a fetch block, unless that takes more padding than this.
const LOOP_ALIGN: usize = 16;
const LOOP_MAX_PAD: usize = 8;

/// What is known of the host's instructions. It takes long to put together (tens of milliseconds for x86) and is only read then: every backend of a process
/// can have the same.
#[derive(Clone)]
pub struct Isa(Arc<(Dialects, Behaviors)>);

/// Compiles for the host, on one thread.
pub struct Backend {
    isa: Arc<(Dialects, Behaviors)>,
    ctx: mliruno::context::Context,
    pipeline: PassManager<SingleThreadExecutor>,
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
        let behaviors = Behaviors::upstream(&dialects);
        Self(Arc::new((dialects, behaviors)))
    }
}

impl Isa {
    pub fn backend(&self) -> Backend {
        // No `Canonicalize`: the graph is small already, and it takes a tenth of the time without making the code any faster
        let pipeline = PassManager::new().add(CommonSubexpressionElimination::new()).add(LoopHoist::<P64>::new());
        #[cfg(target_arch = "aarch64")]
        let pipeline = pipeline.add(mliruno::pass::LlvmToAarch64::new()).add(mliruno::pass::Aarch64RegAlloc::new());
        #[cfg(target_arch = "x86_64")]
        let pipeline = pipeline.add(mliruno::pass::LlvmToX86::new()).add(mliruno::pass::X86ExtElim::new()).add(mliruno::pass::X86RegAlloc::new());
        // RV64GC, LP64D
        #[cfg(target_arch = "riscv64")]
        let pipeline = pipeline.add(<mliruno::pass::LlvmToRiscv>::rv64()).add(<mliruno::pass::RiscvRegAlloc>::new());
        let mut ctx = mliruno::context::Context::new();
        self.0.0.declare(&mut ctx);
        Backend { isa: Arc::clone(&self.0), ctx, pipeline }
    }
}

/// Machine code that is nowhere yet: [`Code::install`](crate::Code::install).
#[derive(Debug)]
pub struct Compiled {
    pub(crate) name: String,
    code: Vec<u8>,
    /// The number of its first exit.
    pub(crate) first: u64,
    pub(crate) values: usize,
    pub(crate) exits: Vec<Exit>,
}

impl Compiled {
    /// The code.
    pub fn bytes(&self) -> &[u8] {
        &self.code
    }

    pub(crate) fn block(&self) -> CodeBlock {
        CodeBlock::new(self.code.clone(), LOOP_ALIGN as u64).symbol(&*self.name, 0)
    }

    pub fn exits(&self) -> &[Exit] {
        &self.exits
    }
}

impl Backend {
    /// The machine code of `g`, which is called `name`: a function of `params` words that gives one, and where it leaves. The first word is the address of
    /// its [`Context`](crate::Context).
    ///
    /// It has no node of the language any more ([`Graph::expand`]). An error says what in it there is no code for; the interpreter does as well.
    pub fn compile<L: Language>(&self, g: &Graph<L>, name: &str, params: usize, host: &Host) -> Result<Compiled, String> {
        g.verify().map_err(|e| format!("not a graph: {e:?}"))?;
        let mut cfg = ControlFlowGraph::new(&self.ctx);
        let (unit, exits) = Lower::run(g, params, host, Unit::new(&self.ctx, &self.isa.0, StaticSingleAssignment::new(&mut cfg)))?;
        let code = self.assemble(unit.finish())?;
        #[cfg(windows)]
        if Self::passes_a_page(&code) {
            return Err("its frame is larger than a page".into());
        }
        Ok(Compiled { name: name.into(), code, first: host.first, values: host.values, exits })
    }

    fn assemble(&self, mut ssa: StaticSingleAssignment<'_>) -> Result<Vec<u8>, String> {
        let exec = SingleThreadExecutor;
        let (dialects, behaviors) = &*self.isa;
        let ran = self.pipeline.run(&exec, dialects, behaviors, &mut ssa);
        ran.map_err(|e| format!("{e}\n{}", dialects.print((&exec, &self.ctx), &ssa, false)))?;
        let body = Self::body(&ssa).ok_or("no function is left")?;
        let (code, fixups) = dialects.print_mc(&self.ctx, &ssa, body, LOOP_ALIGN, LOOP_MAX_PAD).map_err(|e| e.to_string())?.into_parts();
        // Everything outside is called by address, so nothing is left to patch
        fixups.first().map_or(Ok(code), |x| Err(format!("the code refers to {:?}", x.target)))
    }

    /// Whether the frame is a page or more, by the instruction that makes one, the first. Windows gives a stack its pages one by one as they are touched, in
    /// order, and the code does not see to that.
    #[cfg(windows)]
    fn passes_a_page(code: &[u8]) -> bool {
        // lea rsp, [rsp + disp32]
        #[cfg(target_arch = "x86_64")]
        return matches!(*code, [0x48, 0x8d, 0xa4, 0x24, a, b, c, d, ..] if i32::from_le_bytes([a, b, c, d]) <= -4096);
        // sub sp, sp, #pages, lsl #12
        #[cfg(target_arch = "aarch64")]
        return code.first_chunk().is_some_and(|&x| u32::from_le_bytes(x) & 0xffc0_03ff == 0xd140_03ff);
    }

    /// The body of the one `func.func`, at the top or in the `builtin.module`.
    fn body(ssa: &StaticSingleAssignment<'_>) -> Option<RegionId> {
        let mut blocks = vec![ssa.cfg().top()];
        while let Some(b) = blocks.pop() {
            for op in ssa.block(b).ops() {
                let op = ssa.op(op);
                if op.get::<FuncOp>().is_some() {
                    return op.regions().first().copied();
                }
                if op.is::<ModuleOp>() {
                    blocks.extend(op.regions().iter().flat_map(|&r| ssa.region(r).blocks()));
                }
            }
        }
        None
    }
}
