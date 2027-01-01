# 检查点：安全点、抛出、栈检查和退出

机器码跑得快，是因为它假定一切顺利。总有几处要停下来问一句"还顺利吗"。
各家 JIT 把这些地方叫作安全点、异常检查、栈检查、守卫，分开实现。它们其实是同一件事。

本文第 1–3 节是对现有 JIT 的总结，第 4 节起是 jellygas 要采用的设计，**还没有实现**。

## 1. 共性

**检查点 = 在某个位置，问一个便宜的问题；不对就走冷路；冷路要么接着跑，要么带着帧状态退出。**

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
| **j8** | 指令预算 | 调运行时，再定 | C 栈地址 | 标志：`thrown` | 就地接着解释，结果当返回值 |

"—"表示这次没有查。Perl 5 核心里没有找到可用的 JIT，只查到 2010 年前后的试验。
它的解释器也是同一形状：查 `PL_sig_pending`，`die` 用 `longjmp`，子程序按层数计深度（只警告，不拦）。

出处见文末。

## 3. 从中能看出什么

**1. 一个字可以回答许多问题。**
CPython 把 GIL、信号、异步异常、GC 等 9 件事放进 `eval_breaker`，热路只读一次；出了事再看是哪一件。
所以不要给每件事加一条检查，要让它们共用一个字。j8 的"抛出了"和"这段机器码作废了"共用 `thrown`，也是这个道理。

**2. 问题是什么，由语言定；怎么问，由引擎定。**
预算、标志、地址、计数，热路上都是"读一个字，比一下"。引擎不必知道那个字是什么意思。

**3. 帧状态由位置决定，不由问题决定。**

| 位置 | 退出后从哪里接着跑 |
|---|---|
| 进函数、回边 | 那条指令之前 |
| 调用之后 | 那条调用之后，结果还没写进寄存器 |
| 守卫 | 那条指令之前，重做一遍 |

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

## 4. jellygas 的设计

### 4.1 引擎提供位置，语言提供问题

```rust
/// 引擎在这些位置来问语言
pub enum Place {
    /// 进函数；内联进来的调用也算
    Enter { inlined: bool },
    /// 跳回同一条或更早的指令
    Back,
    /// 调用之前：要不要先公布帧状态
    Calling,
    /// 调用之后，这是它给的值
    Called(V),
}

/// 语言的回答
pub struct Question<L: Language> {
    /// 为真就是没事
    pub fine: V,
    /// 不对时先问运行时
    pub ask: Ask,
    /// 为什么退出
    pub why: L::Reason,
}

pub enum Ask {
    /// 不问，直接退出
    Leave,
    /// 调用它：给 0 就接着跑，否则退出。回到循环里的，它写的内存算循环写的
    Call { address: V, args: Vec<V>, effects: Effects },
}

/// 一个可以插拔的检查
pub trait Checkpoint<S: Source> {
    /// 这个位置不用问就给 `None`，不生成任何代码
    fn at(&self, place: Place, here: &mut Here<'_, S>) -> Result<Option<Question<S::Language>>, String>;
}
```

**分工：** 语言只给出"怎样算没事"。分块、冷热摆放、挑哪个帧状态、合并相同的出口，都归引擎。
语言没有机会选错帧状态，因为它由 `Place` 决定。

### 4.2 现成的检查件

现有的能力都留着，改成按需选用。没选的不生成代码。

| 检查件 | 位置 | 问题 | 来自现在的 |
|---|---|---|---|
| `Fuel` | `Enter` `Back` | 预算用完了吗；扣费照旧合并 | `Charge` `Budget` `Poll` |
| `Flag(地址)` | `Enter` `Back` | 这个字是 0 吗 | 新 |
| `StackFloor` | `Enter` | 栈地址不低于下限吗 | `Room` `Context::floor` |
| `Depth` | `Enter` | 层数还够吗 | `Link::room` |
| `Thrown` | `Called` | `thrown` 是 0 吗 | `Call` 的帧状态、`Context::thrown` |
| `Sentinel(值)` | `Called` | 返回的不是这个值吗 | 新 |

语言用元组拼出自己那一套；没有现成的就自己实现 `Checkpoint`，如下面 Ruby 的 `VmStack`：

```rust
// j8
type Checks = (Fuel, StackFloor, Thrown);
// RustPython：空指针表示抛出
type Checks = (Flag, Depth, StackFloor, Sentinel);
// Ruby：Qundef 表示被调者已经退出
type Checks = (Flag, VmStack, Sentinel);
// Lua，照 LuaJIT 的缺省
type Checks = ();
```

### 4.3 退出只有一种

```rust
pub struct Exit<L: Language> {
    pub state: Fs,
    pub why: L::Reason,
    /// 被外提之前的状态
    pub home: Option<Fs>,
}

pub trait Reason {
    /// 是猜错了，还是正常离开。只有猜错的计入重编
    fn is_miss(&self) -> bool;
}
```

退出后怎么走，由现有的 `Host::resume` 决定，已经能表达三种做法：

| 做法 | `resume` 怎么写 | 调用者要配什么 |
|---|---|---|
| 就地接着解释（j8） | 跑完，给出结果 | 无 |
| 一层层退回去（Ruby） | 建好帧，给出哨兵值 | `Sentinel` |
| 回到解释器主循环（Lua） | 写回 VM 栈，给出哨兵值 | `Sentinel` |

### 4.4 公布帧状态

`Place::Calling` 给不做检查的语言用：把此刻的帧状态编号和值写到运行时找得到的地方。
代价是每次调用前多几次写，所以缺省不做。

不写值、只按返回地址查表的做法需要栈映射，mliruno 还没有，**暂不支持**。

## 5. 规则

1. **没选就没有代价。** `()` 生成的机器码里不能有任何检查。
2. **位置决定状态。** 检查件不能自己挑帧状态。
3. **先合并再添加。** 新增一种要停的原因，先看能不能放进已有的字。
4. **会回来的冷路要报真实的副作用。** 说不清就写 `ALL`，或者改成退出。
5. **正常离开不算猜错。**
6. **抛出由语言接住。** 引擎只负责还原帧；异常表怎么查、要压几个值，都是语言的事。
7. **别人随时会改的字，每轮重新读。** 引擎对 `Flag` 和 `Fuel` 的读不外提、不合并。

## 6. 怎样算做成了

- 每个检查件都有正例（触发）和反例（不触发），解释执行和机器码结果一致。
- `()` 与手写的无检查版本，机器码逐字节相同。
- j8 换成 `(Fuel, StackFloor, Thrown)` 后，机器码不变长。
- 用 `Flag`、`Depth`、`Sentinel` 在 RustPython 上跑通一个函数，期间不改引擎。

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
