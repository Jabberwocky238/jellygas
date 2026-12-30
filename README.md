# jellygas

给托管语言用的推测式 JIT 引擎。第一个使用者是 [j8](https://github.com/0x00-Community/j8)（JS 与 WebAssembly）。

## 边界

| 层 | 管什么 |
|---|---|
| mliruno | 指令选择、寄存器分配、可执行内存、出口表 |
| **jellygas** | 图与优化、守卫与帧状态、退回解释器、内联、分层编译；别处不出现 mliruno |
| 语言（j8） | 对象、内置函数、执行栈与解释器、字节码到图的翻译 |

引擎里不出现任何语言的概念。语言实现 `Language`，给出自己的节点（`Node`）、函数名和对象种类；引擎只问一个节点用了哪些值、
退回到哪个帧状态、有什么副作用（`Effect`）。不依赖 `j8*`，也不依赖 paragc。

## 现状

- [x] 图：SSA 块、帧状态、没有真正建出来的对象、推迟的写入
- [x] 优化：化简 phi、循环外提、删死代码；`Graph::verify` 检查图是否合法
- [x] 语言的节点展开成引擎的操作（`Graph::expand`）
- [x] 经 mliruno 生成机器码（x86-64、AArch64 已测；RV64 没跑过），守卫的出口，预算与轮询
- [x] 装入、入口和出口表用 mliruno 的 `CodeCache`（`Code`）；引擎里没有平台相关的代码
- [ ] 出口之间共用存值的代码；64 位乘法的溢出检查
- [ ] 机器码的失效、分层与后台编译
- [ ] 内联
- [ ] j8 换用本引擎，删去 `j8ir`

## 一个函数的路

1. 语言从字节码建 `Graph`，自己的操作写成 `Op::Language`。
2. `optimize`：外提、去死代码，这时还认得语言的守卫。
3. `expand`：语言把自己的节点换成引擎的操作；可以再 `optimize` 一次。
4. `Backend::compile` 给出机器码和出口，`Code::install` 装入。

机器码是 C 调用约定的函数：参数和返回值都是 64 位字，第一个参数是 `Context` 的地址。守卫不成立时，它把帧状态要用的值写进
`Context::values`、出口编号写进 `Context::exit`，再调 `Host::resume`；解释器接着跑出来的结果就是这个函数的返回值，调用者不用区分。

## 开发

```sh
cargo clippy --all-targets -- -D warnings
cargo test
```
