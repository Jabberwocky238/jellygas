# jellygas

给托管语言用的推测式 JIT 引擎。第一个使用者是 [j8](https://github.com/0x00-Community/j8)（JS 与 WebAssembly）。

## 架构

```
j8（语言层）                    bytecode：自己的字节码 .j8s / .j8c
JS、wasm 语义，还没接入          独立测试用，已接入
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
| `backend` | 图到机器码、装入、出口；**只有这层出现 mliruno** | `graph` |
| `stack` | 帧、寄存器窗口、调用、退栈、给回收器看引用 | `frame` |
| `engine` | 热度、触发编译、进入机器码、退出后恢复帧 | 以上各层 |
| `bytecode` | 自己的字节码；对引擎来说只是一种语言 | 以上各层 |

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

### 文件（目标，还没搬）

现在 `src/` 是平铺的，`engine` 的内容还在 `machine.rs` 里。要搬成：

```
src/
  lib.rs            只有模块声明和 pub use
  frame.rs          Frame、Slot
  graph/            graph.rs  op.rs  state.rs  order.rs  verify.rs
  build/            source.rs（trait）  flow.rs（分块、活跃）  walk.rs  merge.rs  inline.rs  heap.rs（虚拟对象、推迟的写入）
  opt/              pass.rs（trait）  phi.rs  hoist.rs  dead.rs  expand.rs
  backend/          lower.rs  unit.rs  native.rs  code.rs
  stack/            stack.rs  layout.rs（trait）  unwind.rs
  engine/           engine.rs  interpreter.rs（trait）  restore.rs  tier.rs（trait）
  bytecode/         insn.rs  check.rs  binary.rs  text.rs  eval.rs  source.rs  interpreter.rs
tests/
  layers.rs         查每层只用了上表允许的层，mliruno 只在 backend/ 里
```

### 核心类型和 trait（目标）

| trait | 在哪层 | 谁实现 | 回答什么 |
|---|---|---|---|
| `Language` / `Node` | `graph` | 语言 | 自己的节点、函数名、对象种类；节点有什么副作用 |
| `Source` / `Fact` | `build` | 语言 | 指令读写什么、跳到哪、怎么变成节点；哪些调用可以内联；事实何时失效 |
| `Pass` | `opt` | 引擎，语言可加 | 改写一张图 |
| `Layout` | `stack` | 语言 | 帧有几个寄存器、每个是不是引用、某条指令抛出时去哪 |
| `Interpreter` | `engine` | 语言 | 从栈顶那一帧接着跑；补建对象、补做写入 |
| `Policy` | `engine` | 引擎有缺省 | 跑了多少次该编译、退出多少次该重编 |

| 结构体 | 是什么 |
|---|---|
| `Frame<F, S>` | 函数、指令位置、返回值写到哪、寄存器。`FrameState` 里 `S` 是一组 `Slot`，`Stack` 里是一段窗口 |
| `Graph<L>` | 一个函数的图 |
| `Stack<C>` | 所有帧，一段连续的字 |
| `Code` | 装好的机器码和它们的出口 |
| `Engine<I>` | 拿着栈、机器码、每个函数的图和计数 |

### functable 用在哪（目标）

- **解释器**：装入时把每条指令预解码成处理函数，用 `JumpTable` 建表，处理函数之间尾调用；不再每条指令走一次大 `match`。
- **编译**：接口第一个参数都是 `&impl Executor`。多个函数各编各的，用 `Executor::scope` 并行；装入仍在一个线程上依次做。

每一步都量过、确实更快才留。

## 现状

- [x] 图：SSA 块、帧状态、没有真正建出来的对象、推迟的写入
- [x] 优化：化简 phi、循环外提、删死代码；`Graph::verify` 检查图是否合法
- [x] 语言的节点展开成引擎的操作（`Graph::expand`）
- [x] 经 mliruno 生成机器码（x86-64、AArch64 已测；RV64 没跑过），守卫的出口，预算与轮询
- [x] 装入、入口和出口表用 mliruno 的 `CodeCache`（`Code`）；引擎里没有平台相关的代码
- [x] 通用构图（`Graph::build`，语言实现 `Source`）：沿控制流走、合并、循环头、类型变宽后重来、事实的合并与失效、帧状态、从循环头进入
- [ ] 构图里的内联、没有真正建出来的对象、推迟的写入（图能表示，构图还不会产生）
- [x] 执行栈（`Stack`）：帧、寄存器窗口、调用、尾调用、返回、逐帧退栈、给回收器看引用
- [ ] 执行栈里的异常处理表、热度计数；一次出口恢复多个帧
- [x] 自己的字节码（`.j8c`、`.j8s`），解释执行与机器码对照
- [ ] 出口之间共用存值的代码；64 位乘法的溢出检查
- [ ] 机器码的失效、分层与后台编译
- [ ] 内联
- [ ] j8 换用本引擎，删去 `j8ir`

## 一个函数的路

1. 语言实现 `Source`，`Graph::build` 从字节码建图，自己的操作写成 `Op::Language`。
2. `optimize`：外提、去死代码，这时还认得语言的守卫。
3. `expand`：语言把自己的节点换成引擎的操作；可以再 `optimize` 一次。
4. `Backend::compile` 给出机器码和出口，`Code::install` 装入。

机器码是 C 调用约定的函数：参数和返回值都是 64 位字，第一个参数是 `Context` 的地址。守卫不成立时，它把帧状态要用的值写进
`Context::values`、出口编号写进 `Context::exit`，再调 `Host::resume`；解释器接着跑出来的结果就是这个函数的返回值，调用者不用区分。

## 自己的字节码

用来不靠任何语言单独测试引擎，也是 `Source` 和 `Stack` 的第一个使用者。`Machine` 解释它，`Machine::compile` 把函数或循环换成机器码；
两种跑法的结果、内存和剩下的燃料都一样。

- 类型属于寄存器，不写在指令上；不是参数的寄存器从 0 开始。
- 推测是指令的一部分：`guard r, L`、`add.try d, a, b, L` 不成立时去 L，机器码在这里退回解释器。
- `.j8s` 是文本，一行一条，`;` 起注释。`Module::parse` 读，`Display` 写。
- `.j8c` 是二进制，格式见 `src/binary.rs`。一个模块只有一种编码，别的写法一律拒收。

`tests/j8s` 里每个 `.j8s` 旁边是它的 `.j8c`，开头写着各函数该给出什么：

```
;! sum(65537) = 2147516416.0 exits 1
;! sum(1000000) fuel 100 = trap out of fuel
```

改了例子以后用 `J8C_BLESS=1 cargo test --test bytecode` 重写 `.j8c`。

## 开发

```sh
cargo clippy --all-targets -- -D warnings
cargo test
```
