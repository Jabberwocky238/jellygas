# jellygas

[English](README.md) · 简体中文

给托管语言用的推测式 JIT 引擎。第一个使用者是 [j8](https://github.com/0x00-Community/j8)（JS 与 WebAssembly）。

## 架构

```
j8（语言层）                    bytecode：自己的字节码 .j8s / .j8c
JS、wasm 语义，已接入            独立测试用，已接入
        │                              │
        └──────────────┬───────────────┘
                       │  实现 trait：Language / Source / Layout / Interpreter
                       ▼
┌─ jellygas ───────────────────────────────────────────────
│  engine    把下面几层串起来：何时编译、进入机器码、退出后恢复帧
│    │
│    ├──► build ──► graph ◄── opt（优化、展开）
│    │                ▲
│    ├──► stack       │
│    │                │
│    └──► backend ────┘   降级、装入、出口
└────────────┼─────────────────────────────────────────────
             ▼
mliruno      指令选择、寄存器分配、可执行内存、出口表
```

箭头是依赖方向，只能照着走：

| 层 | 管什么 | 可以用 |
|---|---|---|
| `frame` | 帧的定义，图和栈共用 | 无 |
| `graph` | SSA 图、操作、帧状态、合法性检查 | `frame` |
| `build` | 字节码到图：控制流、合并、循环、内联、虚拟对象、推迟的写入 | `graph` `frame` |
| `opt` | 化简 phi、循环外提、删死代码、展开语言节点 | `graph` |
| `backend` | 图到机器码、装入、出口；**引擎里只有这层出现 mliruno** | `graph` |
| `stack` | 帧、寄存器窗口、调用、退栈、给回收器看引用 | `frame` |
| `engine` | 热度、触发编译、进入机器码、退出后恢复帧 | 以上各层 |
| `bytecode` | 自己的字节码，用 mliruno 的 op 宏声明；对引擎来说只是一种语言 | 以上各层 |

引擎里不出现任何语言的概念，不依赖 `j8*`，也不依赖 paragc。

### 一个函数怎么跑

```
字节码 ──► 解释执行（帧在 Stack 上）◄──── 恢复帧，从那条指令接着跑
   │                                               ▲
   │ 热了                                          │
   ▼                                               │
build ──► optimize ──► expand ──► compile ──► 机器码 ── 守卫不成立、燃料用完、陷阱
                                                   │
                                                   └── 正常返回
```

每个可能退出的点都有一个 `FrameState`：解释器该从哪条指令、带哪些值接着跑。`build` 产生它，`engine` 按它在 `stack` 上恢复帧。

### 文件

`src/` 平铺，不建文件夹。每个文件属于一层，`tests/layers.rs` 查它只引用了上表允许的层、mliruno 只出现在 `backend` 和 `bytecode`：

| 层 | 文件 |
|---|---|
| `frame` | `frame.rs` |
| `graph` | `op.rs` `graph.rs` `order.rs` `verify.rs` |
| `build` | `source.rs`（trait） `flow.rs`（分块、活跃） `build.rs` |
| `opt` | `opt.rs` `expand.rs` |
| `backend` | `unit.rs` `lower.rs` `native.rs` `code.rs` |
| `stack` | `stack.rs` |
| `engine` | `engine.rs` `inbox.rs`（后台编完的机器码从这里交回，无锁） |
| `bytecode` | `instructions.rs`（指令声明） `isa.rs`（寄存器、类型、方言） `bytecode.rs` `check.rs` `binary.rs` `text.rs` `eval.rs` `heap.rs` `plain.rs`（构图） `program.rs` `steps.rs`（解释） |

### 核心类型和 trait

| trait | 在哪层 | 谁实现 | 回答什么 |
|---|---|---|---|
| `Language` / `Node` | `graph` | 语言 | 自己的节点、函数名、对象种类；节点有什么副作用 |
| `Source` / `Fact` | `build` | 语言 | 指令读写什么、跳到哪、怎么变成节点；哪些调用可以内联；事实何时失效 |
| `Layout` | `stack` | 语言 | 帧有几个寄存器、每个是不是引用 |
| `Interpreter` | `engine` | 语言 | 从栈顶那一帧接着跑；抛出的东西在哪接住 |
| `Policy` | `engine` | 引擎有缺省 | 跑了多少次该编译；同一处退出多少次就该重编 |
| `Background` | `engine` | functable 的 `Scope` | 在哪编译，解释器不等它 |

| 结构体 | 是什么 |
|---|---|
| `Frame<F, S>` | 函数、指令位置、返回值写到哪、寄存器。`FrameState` 里 `S` 是一组 `Slot`，`Stack` 里是一段窗口 |
| `Graph<L>` | 一个函数的图 |
| `Stack<C>` | 所有帧，一段连续的字 |
| `Code` | 装好的机器码和它们的出口 |
| `Engine<I, P>` | 拿着栈、机器码、每个函数的图和计数；`I` 是解释器，`P` 是 `Policy` |

### 前提：作废、重编、后台编译

机器码可以认定一些事一直成立，构图时用 `Here::assume` 记下（`Language::Assumption`，是什么由语言定）。三件事都靠它：

- **作废**：前提不再成立（解释器给出 `Event::Broken`，或从外面调 `Engine::invalidate`），依赖它的机器码不再进入；正在等调用返回的那些，
  返回时带着结果退回解释器；最后一份跑完就释放内存。
- **重编**：同一处退出到 `Policy::patience` 次，引擎问 `Interpreter::left`：那里认定过的事是否该放弃。是就按作废处理，下次热了重编，新图不再做
  这个推测；语言说再编也一样就不动，所以不会反复重编。
- **后台编译**：`Engine::behind(scope)` 之后，构图在解释器的线程上，生成机器码在别的线程上，期间继续解释。编完时前提已经不成立的，丢掉。

### functable 用在哪

- **解释器**（`steps.rs`）：装入时按“操作 × 类型”从 `JumpTable` 选出每条指令的处理函数，处理函数之间尾调用（`become`，要 nightly）。
- **编译**：`Engine::compile(&exec, &[(函数, 指令)])` 用 `Executor::scope` 让各函数同时生成机器码；构图和装入在调用者的线程上依次做。

每一步都量过、确实更快才留。M 系列 Mac 上（`cargo bench`）：

| 解释执行 | 大 `match` | 处理函数 |
|---|---|---|
| mandelbrot（浮点） | 91.1 ms | 20.3 ms |
| primes（内存） | 2.29 ms | 0.64 ms |
| table（循环） | 20.5 ms | 7.2 ms |
| sum（对象字段） | 12.9 ms | 5.7 ms |
| list（建对象） | 2.32 ms | 1.50 ms |
| fib（调用） | 8.8 ms | 5.7 ms |

这张表是换字节码之前量的，换完以后处理函数那一列持平或更快（table 5.3 ms）。编译夹具里的全部函数：1 个线程 23.7 ms，2 个 14.1，4 个 9.4，8 个 7.8。
试过把比较和它后面的跳转合成一步：有的快一成，有的慢一成，没有留。

## 现状

- [x] 图：SSA 块、帧状态、没有真正建出来的对象、推迟的写入
- [x] 优化：化简 phi、循环外提、删死代码；`Graph::verify` 检查图是否合法
- [x] 语言的节点展开成引擎的操作（`Graph::expand`）
- [x] 经 mliruno 生成机器码（x86-64、AArch64 已测；RV64 没跑过），守卫的出口，预算与轮询
- [x] 装入、入口和出口表用 mliruno 的 `CodeCache`（`Code`）；引擎里没有平台相关的代码
- [x] 通用构图（`Graph::build`，语言实现 `Source`）：沿控制流走、合并、循环头、类型变宽后重来、事实的合并与失效、帧状态、从循环头进入
- [x] 构图里的内联；一次出口恢复多个帧
- [x] 构图里没有真正建出来的对象、推迟的写入：汇合处、循环里都能带着走，退出时由解释器补建、补写
- [x] 执行栈（`Stack`）：帧、寄存器窗口、调用、尾调用、返回、逐帧退栈、给回收器看引用
- [x] 抛出与接住（跨解释的帧、机器码和内联的帧）；按热度自己编译，循环中途也能换过去
- [x] 自己的字节码（`.j8c`、`.j8s`），解释执行与机器码对照
- [x] 解释器按 functable 的表尾调用；几个函数同时编译
- [ ] 出口之间共用存值的代码
- [x] 机器码的作废、反复退出后重编、后台编译
- [ ] j8 换用本引擎，删去 `j8ir`

## 一个函数的路

1. 语言实现 `Source`，`Graph::build` 从字节码建图，自己的操作写成 `Op::Language`。
2. `optimize`：外提、去死代码，这时还认得语言的守卫。
3. `expand`：语言把自己的节点换成引擎的操作；可以再 `optimize` 一次。
4. `Backend::compile` 给出机器码和出口，`Code::install` 装入。

机器码是 C 调用约定的函数（x86-64 Windows 上是 System V 约定；对得上的函数和指针用 `native_fn!` 声明）：参数和返回值都是 64 位字，第一个参数是 `Context` 的地址。守卫不成立时，它把帧状态要用的值写进
`Context::values`、出口编号写进 `Context::exit`，再调 `Host::resume`；解释器接着跑出来的结果就是这个函数的返回值，调用者不用区分。
可能抛出的调用（带帧状态的 `Op::Call`）也是这样一个守卫：调用之后 `Context::thrown` 不是 0 就不成立。
`Op::Room` 说明栈上的帧是否不低于 `Context::floor`；低于时怎么办由语言决定。

安全点、抛出、栈检查和退出为什么是同一件事、接口要改成什么样，见[检查点](docs/checkpoints.zh-CN.md)（设计，还没实现）。

## 自己的字节码

用来不靠任何语言单独测试引擎，也是 `Source` 和 `Stack` 的第一个使用者。`Program` 解释它，`Engine` 把函数或循环换成机器码；
两种跑法的结果、内存和剩下的燃料都一样。

```
//! fib(20) = 6765
fib:
  li i32 r1, 2
  br lt i32 r0, r1, .small      // .small 只在 fib 里有效
  li i32 r2, 1
  sub i32 r2, r0, r2
  call i32 r2, fib, 2           // 被调者的 r0 就是这里的 r2，结果也写回 r2
  sub i32 r3, r0, r1
  call i32 r3, fib, 3
  add i32 r0, r2, r3
.small:
  ret i32 r0
```

- **指令用 mliruno 的 `#[mlir::op]` 声明**（`src/instructions.rs`）：文本和 64 位编码都从声明来，编码、解码、汇编、反汇编不另写。
  每条指令的解释在 [`bytecode.yaml`](bytecode.yaml)。
- **没有函数声明**。不以 `.` 开头的标签是入口，`.x` 是入口内部的标签，跳转不能出入口。入口里没写过就先读的寄存器是参数，返回类型看 `ret`。
- **寄存器没有类型**，类型写在指令上：操作数取寄存器的低位，结果高位补 0。`rN` 是数，`oN` 是引用，一个编号在一个入口里只能是其中一种，
  所以引用不会被当成数用，也伪造不出来。
- `call ty d, entry, n`：被调者的寄存器从调用者的第 n 个开始，参数事先放在那里，不用另抄。
- 推测是指令的一部分：`guard r, .L`、`add.try ty d, b, .L` 不成立时去 .L，机器码在这里退回解释器。
- `throw r` 抛一个 i64，`catch .from, .to, .L, r` 接住一段指令和它们调用的入口抛出的东西；陷阱接不住。
- `record` 声明对象有哪些字段，`new`、`get`、`set` 用它；对象到 `Program` 释放才回收。
- `.j8s` 是文本，一行一条，`//` 起注释。`Module::parse` 读，`Display` 写。
- `.j8c` 是二进制，格式见 `src/binary.rs`。一个模块只有一种编码，别的写法一律拒收。拿到手的 `Module` 一定检查过。

`tests/j8s` 里每个 `.j8s` 旁边是它的 `.j8c`，开头写着各入口该给出什么：

```
//! sum(65537) = 2147516416.0 exits 1
//! sum(1000000) fuel 100 = trap out of fuel
```

改了例子以后用 `J8C_BLESS=1 cargo test --test bytecode` 重写 `.j8c`。

## 开发

```sh
cargo clippy --all-targets -- -D warnings
cargo test
```

## 许可证

[AGPL-3.0-only，带例外条款](LICENSE)：使用 jellygas 的程序可以用任何许可证；jellygas 本身和对它的修改仍是 AGPL。
