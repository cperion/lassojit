# lassojit

A small, complete implementation of [`docs/JIT.md`](docs/JIT.md): one
partial evaluator, lazy basic block versioning over the interpreter's blocks, fusion of version cycles,
and copy-and-patch native code.

Linux x86-64, Clang (for `preserve_none`), objdump, and PUC Lua 5.4 or 5.5
(with its development headers and `pkg-config`).

```sh
lua lassojit.lua                            # every example, fusion off and on, checked against the reference
lua lassojit.lua fib sum                    # only these examples
lua lassojit.lua fib --dump                 # also print each native unit: stencils, offsets and operands
lua lassojit.lua compile fib fib.img        # write an example's image
lua lassojit.lua run fib.img 0 30 0         # run an image: main(n, f, k)
lua lassojit.lua lisp lisp/queens.lisp 8    # run a lassolisp program, checked against the reference
lua lassojit.lua lisp lisp/hello.lisp 5 --run   # run it once, compiled: for programs with output
lua test.lua                                # regression tests against the reference
lua bench/run.lua [program ...]             # the benchmarks of § Results, against LuaJIT
make -j                                     # build the native backend, the bundle and the executable
```

The first run builds the native backend with your Clang (`native/build.lua`) into `build/`, and
rebuilds it only when its sources change. `CC`, `OBJDUMP`, and `LUA_PC` choose the tools and Lua
pkg-config package. The C runtime (`native/rt.c`) and its Lua C binding (`native/lua_rt.c`) are
compiled together with the stencil data into `rt.so` (loaded by `native/runtime.lua`).


### Two ways to ship

`bundle.lua` (run by `make`) writes lassojit in one piece, two ways. Both take the same commands.

- `build/lassojit.lua` (`lua bundle.lua [output]`): every module and the C sources in one
  Lua file. Copy it anywhere with Lua 5.4/5.5; its first run builds the native backend with the user's Clang
  into `~/.cache/lassojit/<hash>/`.
- `build/lassojit` (`lua bundle.lua --exe [output]`): an executable. Lua, the native
  runtime (`native/main.c`, `native/rt.c`, `native/lua_rt.c`) and the stencils are built in; it only needs
  the Lua shared library.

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
| `lisp.lua` | lassolisp: a small Lisp read and compiled to HIR, closures included (lassolisp's own: an array of code and captured values; HIR only has function references); programs in `lisp/`, its library in `lib/`. |
| `hir.lua` | The HIR: a minimal set of statements, one meaning per operation, run-time values, shapes. |
| `expand.lua` | The library: inline-8 records, typed grows (`u8`/`i32`/`f64`/`val`), arrays, strings, `+` hook and `%` guards, written once in HIR over the primitives. |
| `escape.lua` | HIR escape proof over call-graph SCCs: assigns allocations to `T(D)`, `D`, or the Immix heap and inserts `smark`/`sreset` scopes. |
| `memory.lua` | The names of the memory cells PE tracks (frame stack, fresh object words, places). |
| `alu.lua` | The guest's numbers: 32-bit ints, doubles, and what each primitive does with them. |
| `reference.lua` | The concrete binding: a plain interpreter. Every result is checked against it. |
| `vm.lua` | The hybrid register-stack VM (`fp`, `r0..r7`, `t0..t2`, `f0..f7`) and `INTERP` written in HIR matching the stencil shape. |
| `pe.lua` | The partial evaluator: values and locations, knowledge, memory, materialization. |
| `lower.lua` | HIR to LIR: liveness, Sethi–Ullman eval-stack scheduling (`t0..t2`), and loop-depth-weighted register allocation (`r0..r7`). |
| `image.lua` | Compiling a program into its bytecode image, and loading it back. |
| `context.lua` | Contexts: entering a block, leaving it at an exit, keys, generalization. |
| `lbbv.lua` | Versions: lazy basic block versioning over `INTERP`, lazy linking, the run loop. |
| `fusion.lua` | Shared `INTERP` walker (`fusion.walk`) and immediate SCC fusion over original `INTERP` HIR. |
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
sequence `fp, r0 .. r7, t0 .. t2` and `f0 .. f7` (`xmm0-7`). The frame pointer, eight block
registers and three evaluation slots fill the twelve integer argument registers. The code arena's
first two words hold the run pointer and frame-stack limit. The stencils are
split into one part per processor ($JOBS), compiled and disassembled in parallel. `native/extract.lua` reads the ELF relocations and, with instruction
boundaries from `objdump`, lays each stencil out so the common path falls
through: branches to a `jmp NEXT/TARGET` trampoline go straight to the
continuation, `jcc L; jmp K; L:` becomes `j!cc K`, and the trailing `NEXT` jump
is removed. Set `OBJDUMP` to use another objdump. The build links an indexed binary
stencil store into `rt.so` and the executable. Only the index is decoded at startup;
the backend decodes each selected template once.
To inspect an unpatched register addition (`r0 = r1 + r2`):

```sh
for o in build/stencils*.o; do objdump -dr -j .text.st_iadd012 $o 2>/dev/null; done
```

`native/backend.lua` maps `r0..r7` and `t0..t2` to argument positions, `S<j>` to `fp+j` in words,
and residual temporaries and constants to PC-relative cells. The saved return IP below local zero
becomes the result slot on return. `fp` moves at unit boundaries (`bump`); one capacity check
(`ensure`) covers the unit. Mixed numeric stencils read word and XMM inputs directly and operate
on the float registers. All eight can carry values across exits. Each run has one arena: main code
from its start, arithmetic slow paths and exit stubs in a cold half. A static exit is a `jmp` to a
stub that returns to Lua; the first time it is taken, its target is compiled and the `jmp` patched
to it, or, when that `jmp` is the last code compiled, the target is compiled over it and the
code falls through. Only stubs, dynamic exits and `halt` return to Lua. Every member of a fused
component has a native entry and internal edges jump directly to those labels; the jumps linked to
a member are patched to its new entry, and code that falls into its old entry finds a `jmp` there.
An arm going to a stub waits in the cold half; if it is taken first, its `if` is laid out again the
other way round, so that its target can be placed. A dynamic edge becomes a chain of equality tests on its observed values.
`native/rt.c` maps the arena writable and executable, since linking patches it. Only use
trusted stencil files and HIR; this is not a sandbox.

### C

C types are named (`hir.CTYPES`): `i8 u8 i16 u16 i32 u32 i64 u64 f32 f64`, and `bool`, `ptr`, `cstr`. A
pointer is an int. The HIR has four primitives for C, each with one meaning; the library (`expand.lua`)
checks the kinds of what they are given, which PE folds when it knows them:

- `ffi dst name sig args...` calls a C function: `name` is `"symbol"` or `"library:symbol"` (the
  library is loaded the first time), `sig` its signature, `"f64,i32>f64"`.
- `rload dst type base off` and `rstore type base off v` read and write C or raw-object memory, at a byte offset (`cget`/`cput` expand to them).
- `ralloc dst n` and `addr dst x` allocate an untraced raw byte object and obtain its payload address for C.
- `cstr dst text` is the address of a C string, which the runtime keeps for as long as the program runs.

C acts on the world: PE keeps each in its place, and never follows C memory, which is not the VM's (C
gets no address in it). In lassolisp, `(extern "libm.so.6" (hypot f64 f64 -> f64))` declares C
functions called by name, `(defstruct body (tag u8) (pos vec2) (hist i16 4))` lays a C struct out as
System V does (in the frontend: HIR knows no structs), and `(cget body.pos p)`, `(cput! vec2.x q v)`,
`(sizeof body)` and `"text"` use them (`lisp/ffi.lisp`). `((printf-int printf) cstr i64 -> i32)`
declares a C function under another name, so a variadic one can have a signature per use.

Output is library code over C's stdio: `(include "lib/io.lisp")` gives `print` (an int or a float, by
`int?`), `println`, `print-str` (a literal), `newline`, `space` and `flush` (`lisp/hello.lisp`). The
checked `lisp` command runs a program three times (reference, fusion off and on), so its output shows
three times; `--run` runs it once, compiled. Strings, input and files wait for the memory layer
(`docs/MEMORY.md`: raw memory and `u8` grows).

The backend has four stencils per C type: `<t>arg` puts an argument in a staging area (6 integers,
then 8 doubles), `<t>cc` calls through the function's address in a global cell, `<t>ld` and `<t>st`
read and write at a pointer plus an immediate offset. System V passes integers and doubles in
separate registers whatever their order, so one prototype of 6 integers and 8 doubles calls any
function of at most that many; the doubles go as variadic arguments, in the same registers with `al`
set, so a variadic function is called the same way, declared with the types of its call. The stencil
is the ABI adapter: Clang compiled the moves into the System V registers and the saving of the VM's
registers around the call; nothing is marshalled at run time.

### Values

A value is one 64-bit word (`native/abi.h`), NaN-boxed:

| word | what |
|---|---|
| below `0xfff9…` | a double, its own bits (every NaN made the one `0x7ff8…`) |
| `0xfff9` + 32 bits | an INT |
| `0xfffa` + 48 bits | a pointer into the run's heap |

A double costs nothing anywhere: a word and a float register hold the same bits, in cells, tables and
arrays alike. Nothing numeric is ever allocated.

The stencils are monomorphic: the facts PE has choose them. The library tests the kinds of every
arithmetic primitive's operands (`expand.lua`): an int, a float, or neither, which is a type error (but
`+`'s hook, and `==`/`~=`, which compare anything else by identity). A test PE can decide folds away;
the arms of one it cannot each know the kinds. So two ints take an int stencil (`iadd`, `ilt`, ...:
32-bit arithmetic, and on overflow the exact result as a double), numbers with a float take the float
registers, and `ieq`/`ine` compare a non-number by identity.
There is no generic arithmetic stencil and no arithmetic helper; the backend refuses an operation whose
operands' kinds it is not told. `test.lua` checks every operation on every pair of 63 edge values
against the reference.

The runtime keeps boxed values and objects for the lifetime of a run. A scalar result or dynamic exit value
returns to Lua; guest registers and heap references stay in the native state.

## Numbers

Guest numbers are defined by lassojit, not by the host language (`alu.lua`): an INT is a signed 32-bit
integer, and `+ - *` on two INTs give the exact result, as a FLOAT when it is not an INT (an integer
literal or C value beyond 32 bits is a FLOAT too, exact up to 2^53); a FLOAT is an IEEE double; an INT meeting a FLOAT converts to a double;
`/` always gives a FLOAT; `%` is floored and needs two INTs and a divisor that is not zero (otherwise the
guest gets an error code). `tools/golden.lua` (run with Lua 5.4) computes the expected result of every
operation on 63 edge values independently, and `test.lua` checks both the ALU and the JIT against it.

## Results

Measured on 2026-12-20 on the tree described above, unless a line says otherwise: an AMD Ryzen 7 PRO
8840HS (8 cores, 16 threads), Linux 7.2.8, Lua 5.4.8, clang 22.1.8.

### Correctness

`lua test.lua`: 35,721 ALU results, 206 programs and 35,910 JIT results, 0 failures — including
Immix audit + stress-GC (`stress = 1`, `0xde` poisoning of swept lines and popped scope slices)
and zero-GC scope-stack (`S0`/`S1`) verification. Every program runs with fusion off and on and is
compared with the reference interpreter, its result's kind included.
`lua lassojit.lua`: the 12 examples, 24 runs, all equal to the reference.

### Size and build

| | |
|---|---|
| stencils | 52,727, of which 52,465 end by falling through into the next |
| building the backend | ~20 s wall time over 16 parts in parallel |

### Speed of the generated code, against LuaJIT

`lua bench/run.lua` runs each program of `lisp/` with lassojit, and the same program in Lua
(`bench/lua/`) with LuaJIT, at two input sizes, each configuration three times in a process of its own,
and keeps the best time. The figure compared is the **slope**: the time the larger input adds over the
smaller one. It leaves out what does not grow with the input (starting, compiling the image, loading the
backend, and the versions and regions compiled once), so it measures the code that runs. lassojit's
setup (compiling the image and loading the backend) is 0.06 to 0.13 s per program.

| program | what it does | inputs | lassojit | LuaJIT | ratio |
|---|---|---|---|---|---|
| `sieve` | array loops | 1M → 10M | 0.133 s | 0.167 s | 0.80× (faster) |
| `queens` | recursion over an array | 8 → 9 | ~0.000 s | 0.002 s | — (both tiny) |
| `fib` | calls and returns only | 30 → 33 | 0.023 s | 0.020 s | 1.15× |
| `interp` | a bytecode interpreter written in lassolisp | 100k → 1M | 0.006 s | 0.057 s | 9.5× faster |
| `threaded` | the same interpreter threaded: each instruction tail-calls its successor's handler, nothing promoted | 100k → 1M | 0.006 s | 0.147 s | 24.5× faster |
| `sort` | insertion sort, integer arithmetic | 10k → 30k | 0.440 s | 0.338 s | 1.30× |
| `mandel` | float arithmetic in nested loops | 300 → 950 | 0.060 s | 0.045 s | 1.33× (`1.07×` off) |
| `bodies` | floats in table fields, calls | 200k → 2M | 0.061 s | 0.034 s | 1.79× |

lassojit with fusion on (immediate SCC fusion on cycle discovery).

### What fusion does

The same programs, fusion off and on. "Returns to Lua" counts the transfers to the run loop over the
larger run: a stub taken or a dynamic exit.

| program | slope, off | slope, on | speedup | returns to Lua, off → on |
|---|---|---|---|---|
| `fib` | 3.797 s | 0.023 s | 165× | 11,405,786 → 20 |
| `bodies` | 6.370 s | 0.061 s | 104× | 16,000,047 → 58 |
| `queens` | 0.031 s | ~0.000 s | — | 80,846 → 92 |
| `sort` | 0.700 s | 0.440 s | 1.6× | 30,083 → 86 |
| `interp` | 0.007 s | 0.006 s | 1.2× | 1,895 → 36 |
| `sieve` | 0.150 s | 0.133 s | 1.1× | 50 → 50 |
| `mandel` | 0.048 s | 0.060 s | 0.8× | 113 → 115 |

Without fusion, linked versions run natively from one to the next, so a loop never comes back to Lua;
what does come back is every return, a dynamic exit whose address is only known at run time. Fusion
turns those into branches inside a region and runs PE over the composed region again, so the call and
its return become straight code: that is where it wins, by 10 to 81 times on programs that call in
their hot loops. On loops without calls it adds what the composed PE knows, 0 to 60 %. With fusion on,
transfers to Lua go up on loops: a pending cycle comes back to be counted 512 times before it is fused.
`mandel`'s fused slope is higher because more cycles become hot on the larger input (measured earlier:
5 fusions at 300, 7 at 950, 0.045 s and 0.072 s of compiling), and the slope counts that compiling;
its native code is as fast fused as not (profiled: 17,315 and 18,038 samples).

### Experiments

What each step of development changed, measured when it was made. The trees were different (Lua 5.4
until the LuaJIT port, other value representations), so the numbers compare a step with the one before
it, not with the tables above. Slopes as above unless said.

| change | measured effect |
|---|---|
| Native linking: a taken stub patches its jump, or compiles the target over it so the code falls through | unfused `squares` (1M): 0.790 s → 0.023 s, transfers 5,000,003 → 17; unfused `fib(30)`: 1.191 s → 0.613 s |
| Branch flipping: an arm taken first is laid out inline | the hot path of a loop is straight code (`sum`: entry, body, body with no jump between) |
| Fusion when a cycle has run 512 times, not at once | `queens` (8) fused: 0.354 s → 0.070 s; `interp` (10k): 0.309 s → 0.103 s, from fewer re-fusions |
| Unboxed floats on `xmm` registers, PE knowing a primitive's result kind | `mandel` (600), unfused: 0.310 s → 0.123 s |
| Word loads and stores as one instruction (they called a C helper) | slopes: `sort` 0.051 → 0.021 s, `sieve` 0.326 → 0.212 s, `bodies` 0.651 → 0.325 s, `interp` 0.324 → 0.252 s |
| Kind tests in the library, constants in contexts, monomorphic stencils | `interp` 0.252 → about 0 s (the guest program was specialized away), `queens` 0.043 → 0.003 s, `sort` 0.021 → 0.013 s; stencils 44,821 → 27,541, executable 14.3 MB → 2.2 MB |
| NaN-boxing, 32-bit ints that overflow into floats (no allocation for any number) | `mandel` 0.235 → 0.143 s |
| Composed regions: one PE over a whole region, not one per member | `bodies` 0.331 → 0.184 s, `sort` (10k → 30k) 2.22 → 1.53 s |
| Ranges of ints, read off the comparisons PE knows | `sort` 1.53 → 0.99 s, `sieve` 0.225 → 0.204 s; `fib` unchanged (its facts do not survive a return) |
| Green variables: `(promote! pc)` in `interp.lisp`, whose constants are never generalized | `interp` 0.134 → 0.004 s, 127 → 33 versions: the guest program is compiled through the interpreter again |
| LuaJIT as the host, its JIT off for lassojit's compiler | the compiler twice as fast as with the JIT on: `mandel` (300) 0.33 → 0.16 s, `sort` (3000) 0.10 → 0.05 s, compiling included |

Profiles (`perf`, each sample mapped to the stencil at its address) guided most steps: `bodies` spent
72 % of its native time in the polymorphic arithmetic stencils, before they were made monomorphic;
`mandel` 66 % in boxing and unboxing, before NaN-boxing; `fib` 49 % in kind tests, before ranges.

### Open

- `interp` was specialized away by luck. Generalization drops a cell constant that changes from one
  visit of a block to the next, and the guest's `pc` is such a constant; it survived only because the
  contexts happened to differ in their kind facts. Ranges made those facts equal, and `interp` went to
  0.134 s and 127 versions. Green variables (`promote`, `docs/JIT.md` § Generalization) now say what an
  interpreter is specialized on.
- `mandel` and `bodies`: a float still goes through a stack cell or a table field at boundaries, and
  `bodies` tests the kind of every field it reads; `docs/MEMORY.md` (typed sequences) and keeping floats
  in registers across a region's edges address these.
