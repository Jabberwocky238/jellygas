# 检查点：安全点、抛出、栈检查和退出

机器码跑得快，是因为它假定一切顺利。总有几处要停下来问一句"还顺利吗"。
各家 JIT 把这些地方叫作安全点、异常检查、栈检查、守卫，分开实现。它们其实是同一件事。

本文第 1–3 节是对现有 JIT 的总结，第 4 节起是 jellygas 要采用的设计，**还没有实现**。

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

## 4. jellygas 的设计

### 4.1 引擎提供位置，语言提供问题

```rust
/// 进函数和回边。只在构图时出现，所以拿得到寄存器
pub enum Place {
    /// 内联进来的调用也算
    Enter { inlined: bool },
    /// 跳回同一条或更早的指令
    Back,
}

pub trait Pause<S: Source> {
    /// 为真就是没事；这个位置不用问就给 `None`，不生成任何代码
    fn fine(&self, place: Place, here: &mut Here<'_, S>) -> Option<V>;

    /// 不对时走的冷路，可以是任意一段代码，也可以改寄存器：与热路合流时由引擎补 phi
    fn cold(&self, place: Place, here: &mut Here<'_, S>) -> Then<S::Language>;
}

/// 调用之后。构图和展开时都会出现，所以不能改寄存器
pub trait After<L: Language> {
    /// `last`：是不是这条指令的最后一次调用
    fn fine(&self, value: V, last: bool, at: &mut dyn Site<L>) -> Option<V>;

    fn cold(&self, value: V, last: bool, at: &mut dyn Site<L>) -> Then<L>;

    /// 退出用的帧状态；`usual` 是按位置选的缺省
    fn state(&self, usual: Fs) -> Fs {
        usual
    }
}

/// 冷路走完以后
pub enum Then<L: Language> {
    /// 带着帧状态退回解释器
    Leave(L::Reason),
    /// 直接返回一个值，不需要帧状态；多处可以共用一个结尾
    Return(V),
    /// 这个值为真就接着跑，否则退出
    GoOnIf(V, L::Reason),
}
```

- **`Site` 是能放代码的地方**，`Here`（构图时）和 `Cursor`（展开节点时）都实现它。
  j8 的运行时调用多半在展开时才出现，所以两个阶段都要能提问。
- **冷路是代码，不只是一次调用**：wasm 问完以后还要重读内存基址，有的语言要把返回值写进寄存器。
- **分工**：语言说怎样算没事、冷路做什么；分块、冷热摆放、缺省的帧状态、合并相同的出口归引擎。
- **`last`**：一条指令里有几次调用时，中间那次之后没有能接着跑的状态，所以作废要留到最后一次再处理。
  抛出和作废共用一个字时，中间那次的冷路要先分清：抛出就 `Leave`；只是作废就 `GoOnIf` 真，**不清标志**。

### 4.2 现成的检查件

现有的能力都留着，改成按需选用。没选的不生成代码。

| 检查件 | 位置 | 问题 | 来自现在的 |
|---|---|---|---|
| `Fuel` | `Enter` `Back` | 预算用完了吗；扣费照旧合并 | `Charge` `Budget` `Poll` |
| `Flag(位置)` | `Enter` `Back` | 这个字是 0 吗。位置是 `Context` 里的偏移，或从 `Context` 读出的指针，不能写死地址：多个线程共用一份机器码 | 新 |
| `StackFloor` | `Enter` | 栈地址不低于下限吗 | `Room` `Context::floor` |
| `Depth` | `Enter` | 层数还够吗 | `Link::room` |
| `Thrown` | 调用之后 | `thrown` 是 0 吗 | `Call` 的帧状态、`Context::thrown` |
| `Stop` | 任意处 | 语言自己的条件 | `stop_if` `return_unless` |
| `Sentinel(值)` | 调用之后 | 返回的不是这个值吗 | 新 |

语言用元组拼出自己那一套；没有现成的就自己实现 `Pause` 或 `After`，如下面 Ruby 的 `VmStack`：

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

### 4.3 离开有两种

`Then::Return` 直接返回一个值，wasm 的陷阱就这样结束。其余都是带帧状态的退出，只有一种写法：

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

这不是提问，所以单独一个 hook：

```rust
pub trait Publish<L: Language> {
    /// 调用之前，把帧状态的编号和值放到运行时找得到的地方
    fn publish(&self, state: Fs, at: &mut dyn Site<L>);
}
```

给不在调用后检查的语言用。代价是每次调用前多几次写，所以缺省没有。

- 值要存在本帧自己的栈上，不能放 `Context::values`，否则嵌套的调用会盖掉。
- 运行时越过机器码时，被调者保存的寄存器没人还原，Rust 帧的析构也会跳过。这两件事由语言负责。

不写值、只按返回地址查表的做法需要栈映射，mliruno 还没有，**暂不支持**。

## 5. 规则

1. **没选就没有代价。** `()` 生成的机器码里不能有任何检查。
2. **位置给缺省状态。** 语言可以换，但要说得出为什么。
3. **先合并再添加。** 新增一种要停的原因，先看能不能放进已有的字。
4. **会回来的冷路要报真实的副作用。** 说不清就写 `ALL`，或者改成退出。
   `Fuel` 的冷路会回来，写哪几类内存由每种语言在选用时给出，引擎不写死。同在 j8 里就不一样：
   JS 的冷路接着跑时只记账、补预算，是 `NONE`；wasm 的会当场运行宿主的中断回调，只能是 `ALL`。
5. **正常离开不算猜错。**
6. **抛出由语言接住。** 引擎只负责还原帧；异常表怎么查、要压几个值，都是语言的事。
7. **别人随时会改的字，每轮重新读。** 引擎对 `Flag` 和 `Fuel` 的读不外提、不合并。

## 6. 怎样算做成了

- 每个检查件都有正例（触发）和反例（不触发），解释执行和机器码结果一致。
- `()` 与手写的无检查版本，机器码逐字节相同。
- j8 换成 `(Fuel, StackFloor, Thrown)` 后，热路不变长。只比热路，因为出口要存的值可能不同。
- 一条指令里有两次调用，中间那次之后代码已作废：这条指令照常做完，最后一次调用之后才退出，结果不丢。
- j8 现有的用法一样不少：展开时的调用、调用前的状态、wasm 的陷阱返回和重读基址，各有一条测试。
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
