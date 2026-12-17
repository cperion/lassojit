# lassojit

A small, complete implementation of [`docs/JIT.md`](docs/JIT.md): one
partial evaluator, lazy basic block versioning over the interpreter's blocks, fusion of version cycles,
and copy-and-patch native code.

Linux x86-64, Clang (for `preserve_none`), objdump, pkg-config, Lua 5.4 and its development headers.

```sh
lua lassojit.lua                         # every example, fusion off and on, checked against the reference
lua lassojit.lua fib sum                 # only these examples
lua lassojit.lua fib --dump              # also print each native unit: stencils, offsets and operands
lua lassojit.lua compile fib fib.img     # write an example's image
lua lassojit.lua run fib.img 0 30 0      # run an image: main(n, f, k)
lua lassojit.lua lisp lisp/queens.lisp 8 # run a lassolisp program, checked against the reference
lua test.lua                             # regression tests against the reference
make -j                                  # build the native backend, the bundle and the executable
```

The first run builds the native backend with your Clang (`native/build.lua`) into `build/`, and
rebuilds it only when its sources change. `CC`, `OBJDUMP` and `LUA_PC` (the Lua pkg-config module, e.g. `lua5.4`) choose the tools. Use the same Lua version to build and run.


### Two ways to ship

`bundle.lua` (run by `make`) writes lassojit in one piece, two ways. Both take the same commands.

- `build/lassojit.lua` (`lua bundle.lua [output]`): every module and the C sources in one
  Lua file. Copy it anywhere with Lua 5.4; its first run builds the native backend with the user's Clang
  into `~/.cache/lassojit/<hash>/`.
- `build/lassojit` (`lua bundle.lua --exe [output]`): an executable. Lua, the native
  runtime (`native/main.c`, `native/native.c`) and the stencils are built in; it only needs the Lua
  shared library.

```sh
build/lassojit compile all all.img
build/lassojit run all.img 100000 22 1000
```

## Reading order

The modules follow the pipeline. Each starts with what it does and the section of `JIT.md` it implements.

| Module | What it is |
|---|---|
| `lassojit.lua` | The driver: compile, load, run each example with fusion off and on, check the result. |
| `programs.lua` | The example programs, written in HIR. |
| `lisp.lua` | lassolisp: a small Lisp read and compiled to HIR; programs in `lisp/`. |
| `hir.lua` | The HIR: a minimal set of statements, one meaning per operation, run-time values, shapes. |
| `expand.lua` | The library: arrays, tables, `+` with its metatable hook and `%` with its guards, written once in HIR over the primitives. |
| `memory.lua` | The names of the memory cells PE tracks (data and return stack, fresh object words, places). |
| `alu.lua` | The guest's numbers: 63-bit ints, doubles, and what each primitive does with them. |
| `reference.lua` | The concrete binding: a plain interpreter. Every result is checked against it. |
| `vm.lua` | The stack VM: two stacks (values, return addresses), the cache ring, and `INTERP`, the VM written in HIR. |
| `pe.lua` | The partial evaluator: values and locations, knowledge, memory, materialization. |
| `lower.lua` | HIR to LIR: liveness and stack scheduling. |
| `image.lua` | Compiling a program into its bytecode image, and loading it back. |
| `context.lua` | Contexts: entering a block, leaving it at an exit, keys, generalization. |
| `lbbv.lua` | Versions: PE of `INTERP`'s blocks under contexts, lazy linking, the run loop. |
| `fusion.lua` | Cycles of versions: the component stack, Patricia dispatch, fused regions. |
| `native/` | The copy-and-patch backend (below). |
| `util.lua` | Small table helpers. |
| `test.lua` | Regression tests: small programs checked against `reference.lua`, types included. |
| `bundle.lua` | Writes all of the above as one Lua file, or as an executable. |

A good first read is `hir.lua`, then `expand.lua` (the library over it), then `reference.lua` (the meaning of everything), then `vm.lua`
(what the JIT specializes), then `pe.lua`.

## The image

`image.lua` compiles the program once (PE, then lowering to stack LIR) into a bytecode image. Everything
after that runs from the image: varint operands, structure as `if`/`else`/`end` and
`loop`/`block`/`end` markers, `ip` = position in the image.

## The native backend

`native/build.lua` runs the steps below; `native/files.lua` says from which sources and where, and
`native/runtime.lua` loads what they built (the executable has both linked in).
`native/generate.lua` emits C functions with Clang's `preserve_none` convention and the argument
sequence `S, F, M, r0 .. r8` (`r12-r15, rdi, rsi, rdx, rcx, r8, r9, r11, rax`) and `f0 .. f7`
(`xmm0-7`): the state, the return stack, the top of the data stack, the registers and the float
registers. An operand is a register, a return stack cell (`F`-relative), a data stack cell
(`M`-relative) or a global cell (`S`-relative); a float operand is a float register. The stencils are
split into one part per processor ($JOBS), compiled and disassembled in parallel. `native/extract.lua` reads the ELF relocations and, with instruction
boundaries from `objdump`, lays each stencil out so the common path falls
through: branches to a `jmp NEXT/TARGET` trampoline go straight to the
continuation, `jcc L; jmp K; L:` becomes `j!cc K`, and the trailing `NEXT` jump
is removed. Set `OBJDUMP` to use another objdump.
To inspect an unpatched register addition (`r0 = r1 + r2`):

```sh
for o in build/stencils*.o; do objdump -dr -j .text.st_add012 $o 2>/dev/null; done
```

`native/backend.lua` maps `r0..r8` to argument positions, cells `R<k>` and `S<j>` to
`F+k` and `M+j`, and residual temporaries and constants to global cells. `F` and
`M` only move at the end of a unit (`bump`); a unit that reaches or moves past the top of a stack
first makes room (`ensure`). Arithmetic and comparisons on proven numbers, one of them a float, run
on the float registers: a value keeps an unboxed copy there until something reads it as a word, or
control joins or leaves straight-line code. All code goes into one code arena per run: main code
from its start, arithmetic slow paths and exit stubs in a cold half. A static exit is a `jmp` to a
stub that returns to Lua; the first time it is taken, its target is compiled and the `jmp` patched
to it, or, when that `jmp` is the last code compiled, the target is compiled over it and the
code falls through. Only stubs, dynamic exits and `halt` return to Lua. Every member of a fused
component has a native entry and internal edges jump directly to those labels; the jumps linked to
a member are patched to its new entry, and code that falls into its old entry finds a `jmp` there.
An arm going to a stub waits in the cold half; if it is taken first, its `if` is laid out again the
other way round, so that its target can be placed. Dynamic edges use Patricia splits with exact leaves.
`native/rt.c` maps the arena writable and executable, since linking patches it. Only use
trusted stencil files and HIR; this is not a sandbox.

### Values

A value is one 64-bit word (`native/abi.h`), told apart by its low bits:

| low bits | what |
|---|---|
| `0` | an integer, 63 bits, shifted left by one |
| `01` | a pointer into the run's heap |
| `11` | a *flonum*: a double stored in the word |

A flonum is the double's bits rotated left by three, with the two low bits set (Ruby's trick). It covers
`+0.0` and the doubles whose exponent is within about 2^-255 .. 2^257, which is nearly every number a
program computes; they cost no allocation anywhere: in registers, in cells, in tables and arrays. NaN,
the infinities, `-0.0`, the very small and the very large doubles, and integers beyond 63 bits are boxes
in the heap. Arithmetic and comparison stencils handle integers, flonums and an integer with a flonum
inline, and send everything else (a box, an overflow, a result outside the range) to the helper, which
runs Lua's own arithmetic. `test.lua` checks every operation on every pair of such edge values against
the reference.

The runtime keeps boxed values and objects for the lifetime of a run. Slow
numeric operations use the Lua C API. A scalar result or dynamic exit value
returns to Lua; guest registers and heap references stay in the native state.

## Numbers

Guest numbers are defined by lassojit, not by the host language (`alu.lua`): an INT is a signed 63-bit
integer and `+ - *` wrap at 63 bits; a FLOAT is an IEEE double; an INT meeting a FLOAT converts to a double;
`/` always gives a FLOAT; `%` is floored and needs two INTs and a divisor that is not zero (otherwise the
guest gets an error code). `tools/golden.lua` (run with Lua 5.4) computes the expected result of every
operation on 61 edge values independently, and `test.lua` checks both the ALU and the JIT against it.
