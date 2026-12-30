# jellygas

给托管语言用的推测式 JIT 引擎。第一个使用者是 [j8](https://github.com/0x00-Community/j8)（JS 与 WebAssembly）。

## 边界

| 层 | 管什么 |
|---|---|
| mliruno | 指令选择、寄存器分配、可执行内存 |
| **jellygas** | 图与优化、守卫与帧状态、退回解释器、内联、分层编译 |
| 语言（j8） | 对象、内置函数、执行栈与解释器、字节码到图的翻译 |

引擎里不出现任何语言的概念。语言实现 `Language`，给出自己的节点（`Node`）、函数名和对象种类；引擎只问一个节点用了哪些值、
退回到哪个帧状态、有什么副作用（`Effect`）。不依赖 `j8*`，也不依赖 paragc。

## 现状

- [x] 图：SSA 块、帧状态、没有真正建出来的对象、推迟的写入
- [x] 优化：化简 phi、循环外提、删死代码；`Graph::verify` 检查图是否合法
- [ ] 下降到 mliruno，守卫的出口
- [ ] 机器码的装入与失效、分层与后台编译
- [ ] 内联
- [ ] j8 换用本引擎，删去 `j8ir`

## 开发

```sh
cargo clippy --all-targets -- -D warnings
cargo test
```
