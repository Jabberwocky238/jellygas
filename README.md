# jellygas

English · [简体中文](README.zh-CN.md)

A speculative JIT engine for managed languages. Its first user is [j8](https://github.com/0x00-Community/j8) (JS and WebAssembly).

## Architecture

```
j8 (the language)               bytecode: the engine's own, .j8s / .j8c
JS and wasm, connected          for testing on its own, connected
        │                              │
        └──────────────┬───────────────┘
                       │  implement the traits Language / Source / Layout / Interpreter
                       ▼
┌─ jellygas ───────────────────────────────────────────────
│  engine    ties the layers below together: when to compile, entering machine code, restoring frames after an exit
│    │
│    ├──► build ──► graph ◄── opt (optimizing, expanding)
│    │                ▲
│    ├──► stack       │
│    │                │
│    └──► backend ────┘   lowering, installing, exits
└────────────┼─────────────────────────────────────────────
             ▼
mliruno      instruction selection, register allocation, executable memory, exit tables
```

Arrows are dependencies, and there are no others:

| Layer | What it does | May use |
|---|---|---|
| `frame` | What a frame is, for both the graph and the stack | nothing |
| `graph` | The SSA graph, operations, frame states, the validity check | `frame` |
| `build` | Bytecode to graph: control flow, merges, loops, inlining, virtual objects, delayed stores | `graph` `frame` |
| `opt` | Simplifying phis, hoisting out of loops, removing dead code, expanding the language's nodes | `graph` |
| `backend` | Graph to machine code, installing it, exits; **the only layer of the engine that knows mliruno** | `graph` |
| `stack` | Frames, register windows, calls, unwinding, showing references to the collector | `frame` |
| `engine` | Hotness, starting compilation, entering machine code, restoring frames after an exit | all of the above |
| `bytecode` | The engine's own bytecode, declared with mliruno's op macro; to the engine it is just another language | all of the above |

The engine has no notion of any particular language, and depends on neither `j8*` nor paragc.

### How a function runs

```
bytecode ──► interpreted (frames on the Stack) ◄──── frames restored, going on at that instruction
   │                                               ▲
   │ hot                                           │
   ▼                                               │
build ──► optimize ──► expand ──► compile ──► machine code ── a guard fails, fuel runs out, a trap
                                                   │
                                                   └── returns normally
```

Every point that may exit has a `FrameState`: the instruction the interpreter goes on at, and the values it goes on with. `build` makes it; `engine` restores the frames on the `stack` from it.

### Files

`src/` is flat, without folders. Each file belongs to one layer. `tests/layers.rs` checks that it refers only to the layers the table above allows, and that mliruno appears only in `backend` and `bytecode`:

| Layer | Files |
|---|---|
| `frame` | `frame.rs` |
| `graph` | `op.rs` `graph.rs` `order.rs` `verify.rs` |
| `build` | `source.rs` (the traits) `flow.rs` (blocks, liveness) `build.rs` |
| `opt` | `opt.rs` `expand.rs` |
| `backend` | `unit.rs` `lower.rs` `native.rs` `code.rs` |
| `stack` | `stack.rs` |
| `engine` | `engine.rs` `inbox.rs` (machine code made in the background comes back through it, without locks) |
| `bytecode` | `instructions.rs` (what the instructions are) `isa.rs` (registers, types, the dialect) `bytecode.rs` `check.rs` `binary.rs` `text.rs` `eval.rs` `heap.rs` `plain.rs` (building graphs) `program.rs` `steps.rs` (interpreting) |

### Core types and traits

| Trait | Layer | Implemented by | What it answers |
|---|---|---|---|
| `Language` / `Node` | `graph` | the language | Its own nodes, function names and kinds of objects; the side effects of a node |
| `Source` / `Fact` | `build` | the language | What an instruction reads and writes, where it jumps, how it becomes nodes; which calls can be inlined; when a fact stops holding |
| `Layout` | `stack` | the language | How many registers a frame has, and whether each is a reference |
| `Interpreter` | `engine` | the language | Going on from the top frame; where something thrown is caught |
| `Policy` | `engine` | the engine has a default | After how many runs to compile; after how many exits at one place to compile again |
| `Background` | `engine` | `Scope` of functable | Where to compile while the interpreter goes on |

| Struct | What it is |
|---|---|
| `Frame<F, S>` | The function, the instruction, where the result goes, the registers. `S` is a list of `Slot`s in a `FrameState`, and a window in a `Stack` |
| `Graph<L>` | The graph of one function |
| `Stack<C>` | All frames, in one contiguous run of words |
| `Code` | Installed machine code and its exits |
| `Engine<I, P>` | Holds the stack, the machine code, and the graph and counters of each function; `I` is the interpreter, `P` the `Policy` |

### Assumptions: invalidation, compiling again, compiling in the background

Machine code may take things for granted. `Here::assume` notes them while the graph is built (`Language::Assumption`: what they are is up to the language).

- **Invalidation**: when one holds no more (`Event::Broken` from the interpreter, or `Engine::invalidate` from outside), the code that relies on it is not
  entered any more. Code that waits for a call goes back to the interpreter with the result when that returns. The memory is freed once nothing runs it.
- **Compiling again**: after `Policy::patience` exits at one place the engine asks `Interpreter::left` whether to give up what was assumed there. If so the
  code is invalidated, and the next graph does without the guess. If the same code would come out, nothing happens, so it does not go round in circles.
- **In the background**: after `Engine::behind(scope)` graphs are built on the interpreter's thread and turned into machine code on others, while the
  interpreter goes on. What relies on something that has changed by then is dropped.

### Where functable is used

- **The interpreter** (`steps.rs`): on loading, the handler of each instruction is picked from a `JumpTable` by operation × type. Handlers go to one another by tail calls (`become`, which needs nightly).
- **Compiling**: `Engine::compile(&exec, &[(function, instruction)])` uses `Executor::scope` to generate machine code for several functions at once; building graphs and installing code happen one after another on the caller's thread.

Each step was measured and kept only if it was faster. On an M-series Mac (`cargo bench`):

| Interpreting | One big `match` | Handlers |
|---|---|---|
| mandelbrot (floats) | 91.1 ms | 20.3 ms |
| primes (memory) | 2.29 ms | 0.64 ms |
| table (loops) | 20.5 ms | 7.2 ms |
| sum (object fields) | 12.9 ms | 5.7 ms |
| list (making objects) | 2.32 ms | 1.50 ms |
| fib (calls) | 8.8 ms | 5.7 ms |

The table is from before the bytecode was redesigned; since then the handlers are as fast or faster (table: 5.3 ms). Compiling every function of the fixtures takes 23.7 ms on 1 thread, 14.1 on 2, 9.4 on 4 and 7.8 on 8.
Fusing a comparison with the jump after it was tried: some programs got a tenth faster, others a tenth slower, so it was not kept.

## Status

- [x] The graph: SSA blocks, frame states, objects that are never made, delayed stores
- [x] Optimization: simplifying phis, hoisting out of loops, removing dead code; `Graph::verify` checks that a graph is valid
- [x] Expanding the language's nodes into the engine's operations (`Graph::expand`)
- [x] Machine code through mliruno (tested on x86-64 and AArch64; never run on RV64), exits of guards, budget and polling
- [x] Installing, entries and exit tables by mliruno's `CodeCache` (`Code`); no platform-specific code in the engine
- [x] Generic graph building (`Graph::build`, for a language that implements `Source`): following control flow, merges, loop heads, starting over when a type widens, merging and invalidating facts, frame states, entering at a loop head
- [x] Inlining while building; one exit restores several frames
- [x] Objects that are never made and delayed stores while building: carried through merges and loops, and made up for by the interpreter on an exit
- [x] The execution stack (`Stack`): frames, register windows, calls, tail calls, returns, unwinding frame by frame, showing references to the collector
- [x] Throwing and catching (across interpreted frames, machine code and inlined frames); compiling by hotness, also switching over in the middle of a loop
- [x] A bytecode of its own (`.j8c`, `.j8s`), with interpreter and machine code checked against each other
- [x] The interpreter goes by tail calls through functable's table; several functions compile at the same time
- [ ] Sharing the code that saves values between exits
- [x] Invalidation of machine code, compiling again after repeated exits, compiling in the background
- [ ] Moving j8 to this engine and deleting `j8ir`

Why safepoints, throws, stack checks and exits are one thing, and the interface that is to follow from it: [checkpoints](docs/checkpoints.zh-CN.md) (a design, in Chinese; not implemented).

## From bytecode to machine code

1. The language implements `Source`; `Graph::build` builds a graph from the bytecode, with the language's own operations as `Op::Language`.
2. `optimize`: hoists and removes dead code, while the language's guards are still recognizable.
3. `expand`: the language replaces its nodes with the engine's operations; `optimize` can then run once more.
4. `Backend::compile` gives machine code and exits, and `Code::install` installs them.

Machine code is a function of the C calling convention (on x86-64 Windows the System V one; `native_fn!` declares functions and pointers that fit): parameters and result are 64-bit words, and the first parameter is the address of the `Context`.
When a guard fails, it writes the values the frame state needs to `Context::values` and the number of the exit to `Context::exit`, then calls `Host::resume`.
What the interpreter then arrives at is the function's result, so the caller need not tell the two apart.
A call that may throw (`Op::Call` with a frame state) is such a guard too: it fails when `Context::thrown` is not 0 after the call.
`Op::Room` tells whether the frame on the stack is not below `Context::floor`; what happens when it is, is up to the language.

## The engine's own bytecode

It tests the engine without any other language, and is the first user of `Source` and `Stack`. `Program` interprets it, and `Engine` replaces functions or loops with
machine code; either way the results, the memory and the fuel left are the same.

```
//! fib(20) = 6765
fib:
  li i32 r1, 2
  br lt i32 r0, r1, .small      // .small is known in fib only
  li i32 r2, 1
  sub i32 r2, r0, r2
  call i32 r2, fib, 2           // r0 of the callee is r2 here, and so is the result
  sub i32 r3, r0, r1
  call i32 r3, fib, 3
  add i32 r0, r2, r3
.small:
  ret i32 r0
```

- **Instructions are declared with mliruno's `#[mlir::op]`** (`src/instructions.rs`). Both the text and the 64-bit words come from that; nothing else encodes, decodes, assembles or disassembles.
  [`bytecode.yaml`](bytecode.yaml) explains each one (in Chinese).
- **Functions are not declared.** A label that does not start with `.` is an entry; `.x` is a label inside one, and jumps stay inside. The registers an entry reads before it writes them are its
  parameters, and its `ret`s say what it returns.
- **Registers have no type**; instructions do. An operand is the low bits of a register, and a result has zeros above it. `rN` is a number and `oN` a reference. Within an entry a number stands for
  only one of the two, so a reference can be neither used as a number nor forged.
- `call ty d, entry, n`: the callee's registers begin at the caller's nth, where the arguments already are, so nothing is copied.
- Speculation is part of the instructions: `guard r, .L` and `add.try ty d, b, .L` go to .L when they fail, which is where machine code goes back to the interpreter.
- `throw r` throws an i64; `catch .from, .to, .L, r` catches what a range of instructions, and the entries they call, throw. Traps cannot be caught.
- `record` declares the fields of an object, for `new`, `get` and `set`. Objects are freed only with the `Program`.
- `.j8s` is text, one instruction per line, with comments after `//`. `Module::parse` reads it and `Display` writes it.
- `.j8c` is binary; `src/binary.rs` describes the format. A module has exactly one encoding, and anything else is rejected. Whoever has a `Module` has one that was checked.

In `tests/j8s`, each `.j8s` has its `.j8c` beside it, and begins with what its entries should give:

```
//! sum(65537) = 2147516416.0 exits 1
//! sum(1000000) fuel 100 = trap out of fuel
```

After changing an example, rewrite the `.j8c` files with `J8C_BLESS=1 cargo test --test bytecode`.

## Development

```sh
cargo clippy --all-targets -- -D warnings
cargo test
```

## License

[AGPL-3.0-only with an exception](LICENSE): a program that uses jellygas may have any license; jellygas itself, and changes to it, stay
under the AGPL.
