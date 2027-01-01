# 检查点：安全点、抛出、栈检查和退出

机器码跑得快，是因为它假定一切顺利。总有几处要停下来问一句"还顺利吗"。
各家 JIT 把这些地方叫作安全点、异常检查、栈检查、守卫，分开实现。它们其实是同一件事。

第 1–3 节总结现有的 JIT，第 4 节起说 jellygas 里怎么写。

## 1. 共性

**检查点 = 在某个位置，问一个便宜的问题；不对就走冷路；冷路要么接着跑，要么离开。**

```
        位置                问题               冷路（可以没有）          去向
  进函数 / 回边 /   ──►  读一个字，比一下  ──►  问运行时怎么办   ──►  接着跑
  调用之后 / 任意处         │ 没事                                └──►  退出（帧状态、原因）
                            ▼
                         接着跑
```

四件事只是四个格子填得不同：

| | 位置 | 问题 | 冷路 | 去向 |
|---|---|---|---|---|
| **安全点** | 进函数、回边 | 有人要我停吗 | 处理信号、GC | 接着跑，或退出 |
| **栈检查** | 进函数 | 还放得下一帧吗 | 一般没有 | 退出 |
| **抛出** | 调用之后 | 刚才那次调用抛了吗 | 没有 | 退出，由解释器找谁接住 |
| **守卫** | 任意处 | 猜对了吗 | 没有 | 退出，记一次猜错 |

**退出不是第四种检查，而是它们共同的出口。** 所以引擎只需要一种检查、一种退出。

## 2. 各家怎么做

| | 安全点读什么 | 触发后 | 栈检查 | 抛出怎么发现 | 退出怎么走 |
|---|---|---|---|---|---|
| **Ruby** ZJIT | `interrupt_flag` | 直接退出 | VM 栈剩余空间，进函数时 | 不检查：调用前先公布帧状态，运行时自己越过机器码 | 返回 `Qundef`，调用者看到后也退出 |
| **CPython** tier 2 | `eval_breaker`，一个字 9 种事 | 调运行时；出错走错误路径，否则接着跑 | `py_recursion_remaining` 计数 | 返回值（错误码） | 回到对应的字节码 |
| **RustPython** 解释器 | `eval_breaker_tripped()` | 调运行时，可能抛出 | 层数计数，另查 C 栈地址 | 返回值（`Err`） | 现有 JIT 没有退出 |
| **LuaJIT** | 缺省不查；可选编译开关读 `hookmask`。另有 GC 阈值 | 钩子：退出。GC：先走一步，必要时退出 | Lua 栈剩余空间 | 不检查：按返回地址找到对应的退出 | 按快照写回 Lua 栈 |
| **Luau** | `cb.interrupt` 是否为空；另有 GC 阈值 | 调运行时；协程被中断就退出，否则接着跑 | — | — | 每个检查可选：去某个块、退回 VM、直接中止 |
| **PHP** | `vm_interrupt` | 能退出就退出，否则跳去中断处理 | VM 栈剩余空间 | 标志：`EG(exception)` | 带标记：要不要再编、要不要先释放操作数 |
| **MoarVM**（Raku） | `gc_status` | 调运行时 | — | — | 单点退出，或让栈上所有帧都退出 |
| **j8** | 指令预算 | 调运行时，再定 | C 栈地址 | 标志：`pending` | 就地接着解释，结果当返回值 |

"—"表示这次没有查。Perl 5 核心里没有找到可用的 JIT，只查到 2010 年前后的试验。
它的解释器也是同一形状：查 `PL_sig_pending`，`die` 用 `longjmp`，子程序按层数计深度（只警告，不拦）。

出处见文末。

## 3. 从中能看出什么

**1. 一个字可以回答许多问题。**
CPython 把 GIL、信号、异步异常、GC 等 9 件事放进 `eval_breaker`，热路只读一次；出了事再看是哪一件。
所以不要给每件事加一条检查，要让它们共用一个字。引擎的 `Link::call` 也这样："抛出了"和"这段机器码作废了"共用 `Shared::leave`。

**2. 问题是什么，由语言定；怎么问，由引擎定。**
预算、标志、地址、计数，热路上都是"读一个字，比一下"。引擎不必知道那个字是什么意思。

**3. 帧状态一般由位置决定，不由问题决定。**

| 位置 | 退出后从哪里接着跑 |
|---|---|
| 进函数、回边 | 那条指令之前 |
| 调用之后 | 那条调用之后，结果还没写进寄存器 |
| 守卫 | 那条指令之前，重做一遍 |

有例外：j8 抛出时用调用前的状态，靠退出原因知道那条指令已经跑过。所以这只能当缺省。

**4. 冷路回不回来，决定外面能不能优化。**
冷路会跑任意代码（信号处理、析构），又回到循环里，循环里就什么都不能外提。
Ruby 直接退出，所以没有这个代价。很少触发的就该退出；常触发的才值得回来。

**5. 抛出有四种发现方式，分两类。**

| 方式 | 热路代价 | 前提 |
|---|---|---|
| 查标志、查返回值 | 每次调用后比一下 | 无 |
| 按返回地址找退出、直接越过机器码 | 没有 | 调用**之前**帧状态就要让别人找得到 |

前一类是"调用之后"的检查点；后一类没有检查点，换成了"调用之前"的公布。

**6. 退出分两种。**
猜错了，次数多了该重编；抛出、让出、被叫停是正常离开，不该算数。
PHP 的 `EXIT_TO_VM`、ZJIT 的 `recompile` 参数都在做这个区分。

## 4. 在 jellygas 里怎么写

**现有接口已经够用，不为检查点另加接口。** 位置有 `Source` 的 hook，问题用普通操作拼，出口是 `Check`。

| 要什么 | 怎么写 |
|---|---|
| 安全点放哪、问什么 | 改写 `Source::poll`：进函数和回边都会来问。什么都不推，就没有安全点；`toll` 和 `price` 给 0，就不扣费 |
| 停止标志 | `Op::Budget` 保证每轮重读：要叫停就把 `Context::budget` 写成 0。也可以 `Load` 自己的字 |
| 冷路先问运行时 | `Here::unless` 里调用，可以改寄存器 |
| 返回值表示抛出 | `Call`、`Compare`、`Check`，状态用 `state_called` |
| 标志表示抛出 | `Call` 之后 `Load` 自己的字，用 `Access::WORD` 就不会被外提；再 `Compare`、`Check` |
| 数层数 | 层数放在 `Context::own`，`Load`、`Compare`、`Check` |
| 比栈地址 | `reserve(1)`，拿 `Op::Reserved(0)` 和自己的下限 `Compare`，再 `Check` |
| 不带状态地结束 | `Here::stop_if`、`Here::return_unless` |
| 调用前公布帧状态 | `reserve` 几个字，`Store` 状态编号和值 |
| 说明为什么退出 | 构图时 `Here::note`，展开时 `Cursor::check` |

## 5. 量过的

2026-12-31，M5 Max，jellygas `6ded582`，只用公开接口。`Call` 带状态和 `Op::Room` 因为没有更快，量过以后删了。

| 试了什么 | 结果 |
|---|---|
| 停止标志：普通 `Load`，别的线程 20 ms 后置位 | 优化前后都停下 |
| 停止标志：`Op::Budget` | 停下 |
| 返回空指针表示抛出 | 退出原因、接着跑的指令、寄存器都对 |
| 数层数 | 够就跑，不够就退出 |
| 调用前公布状态 | 运行时读到编号和值 |
| `Call` 带状态，对比自己读标志再 `Check` | 机器码一样长，只差一个字节（字段偏移） |
| `Op::Room`，对比 `Reserved(0)` 加比较 | 机器码一样长，都是 100 字节 |
| `Memory` 分类，对比不分类：循环里查 4 个不变的字段、写另一类 | **65 ms 对 147 ms，快 2.25 倍** |
| `Op::Call` 说明写哪类，对比一律写 `ALL`：同样的循环，写换成一次调用 | **101 ms 对 174 ms，快 1.73 倍** |

普通 `Load` 每轮重读只是这次测到的结果，接口没有保证；要保证就用 `Op::Budget`。

## 6. 什么时候才该加东西

加一个字段、操作或 trait 之前，先用现有接口写一遍。满足下面一条才加：

1. 写不出来；
2. 写得出来，但量到更慢或更长；
3. 能顶替更多的旧东西，总数变少。

`Memory` 和 `Op::Call` 的 `Memory` 参数符合第 2 条。多线程下的 Acquire 读和内联的原子加减可能符合，等真有使用者时再量。

## 出处

2026-12-31 取自各项目主干（LuaJIT 为 `v2.1`，RustPython 为 `cb6a584`）。表里没写的都没有核实。

| | 文件和位置 |
|---|---|
| Ruby | `zjit/src/codegen.rs`：`gen_check_interrupts`、`gen_check_stack_overflow`、`gen_prepare_non_leaf_call`、`gen_send_iseq_direct` |
| CPython | `Python/bytecodes.c`：`_CHECK_PERIODIC`、`_CHECK_RECURSION_REMAINING`；`pycore_ceval.h`：`_PY_*_BIT` |
| RustPython | `vm/src/frame.rs`：`eval_breaker_work`；`vm/src/vm/mod.rs`：`check_recursive_call`、`check_c_stack_overflow` |
| LuaJIT | `lj_record.c`：`LUAJIT_ENABLE_CHECKHOOK`；`lj_asm_arm64.h`：`asm_stack_check`、`asm_gc_check`；`lj_trace.c`：`lj_trace_unwind` |
| Luau | `CodeGen/src/IrLoweringA64.cpp`：`INTERRUPT`、`CHECK_GC`；`CodeGenA64.cpp`：`emitInterrupt`；`IrData.h` |
| PHP | `ext/opcache/jit/zend_jit_ir.c`：`zend_jit_check_exception`、`zend_jit_stack_check`；`zend_jit_internal.h`：`ZEND_JIT_EXIT_*`；`zend_jit_check_timeout` |
| MoarVM | `src/jit/x64/emit.dasc`：`gc_sync_point`、`MVM_spesh_deopt_one` / `_all` |
| Perl | `perl.h`：`PERL_ASYNC_CHECK`；`cop.h`：`JMPENV_JUMP`；`pp_hot.c`：`CvDEPTH` |
