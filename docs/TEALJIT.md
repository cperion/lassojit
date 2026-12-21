# TealJIT: Unified Architecture Specification

Status: **sealed design specification**. Core frontend ([`teal.lua`](../teal.lua)) is implemented and verified (`35721 ALU results, 267 programs, 35910 JIT results: 0 failures`, zero-GC S0/S1 scopes, AVX2 `[VEC4 AVX2!]` on local and parameter arrays).

TealJIT pairs [Teal](https://github.com/teal-language/tl) (`third_party/tl.lua`, 0.25) with LassoJIT's HIR partial evaluator, destination-passing S0/S1 scope stacks, non-moving Immix heap, AVX2 vectorizer, and System V C FFI. Rather than cutting features from the design and bolting them on later, TealJIT is built from a **small set of orthogonal core mechanisms** from which every Teal feature falls out cleanly.

---

## 1. Principles & Pipeline

1. **Orthogonality over special cases.** One 5-tag value universe, one `Layout` product abstraction (`words` and `raw`), one `GROW` sequence primitive, one open-addressed map, and one uniform escaping-closure shape cover the entire language.
2. **Zero lost static type information.** Every fact Teal proves — primitive tags, record layouts, field types, array element types, scalar parameters, return scalarness, and return tags — flows directly into HIR (`expanded = true`), [`escape.lua`](../escape.lua), [`pe.lua`](../pe.lua), [`lower.lua`](../lower.lua), and [`fusion.lua`](../fusion.lua).
3. **Strict Teal first; no Lua dynamism tax.** Teal compiles with `gen_target = "5.4"`, `gen_compat = "off"`. Concrete records never allocate dynamic shape dictionaries or `EXT` overflow tables; typed arrays never allocate `empty` and never widen.
4. **One VM, one HIR.** Every new language feature lowers onto LassoJIT's existing primitives (`mcall`/`mret`, `fref`/`calli`, `loadk`, `promote`, `smark`/`sreset`, `ffi`, `ralloc`/`rload`/`rstore`, `v4*` AVX2).
5. **Soundness over cleverness.** Overflow semantics, GC root invariants, alias classes, and FFI lifetimes are explicit and conservative wherever proofs are absent.

### End-to-End Pipeline

```text
*.tl sources
  │  third_party/tl.lua (typecheck + env.report_types + tl.process for require)
  ▼
teal.lua + teal_lib.lua (direct primitive HIR, expanded = true; bypasses expand.lua)
  │  emits: 5-tag values, Layout(words/raw), loadk tags, TBAA SHAPE IDs,
  │         scalar_params, returns_scalar, call.kind, sure_int, leaf inlining
  ▼
escape.lua (call-graph SCC points-to & containment proof)
  │  assigns R_HEAP / R_D / R_T and inserts smark / sreset for S0 & S1
  ▼
pe.lua (static partial evaluation + raw/record TBAA)
  ▼
lower.lua (Sethi–Ullman reorder + bank r0..r7 / XMM f0..f7 homing)
  ▼
image (compact LIR bytecode, ≤64 base opcodes + sub-bytes; instant startup without tl.lua)
  ▼
lbbv.lua + fusion.lua (LBBV specialization, GROW_BUF hoisting, [VEC4 AVX2!])
  ▼
native/backend.lua + native/rt.c (dual-mapped W^X x86-64 + Immix + S0/S1 + C FFI)
```

### Measured Baseline

| Benchmark | Inner | Teal (LassoJIT) | Lassolisp | LuaJIT | PUC Lua | Teal vs LuaJIT | Teal compile (`ver/fus`) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `sieve` | 500 | **28.15 ms** | 25.91 ms | 21.20 ms | 140.4 ms | 0.75× | 126.6 ms (`49/5`) |
| `mandelbrot` | 500 | **41.93 ms** | 41.81 ms | 44.63 ms | 371.4 ms | **1.06×** | 633.1 ms (`184/31`) |
| `queens` | 50 | **3.52 ms** | 3.83 ms | 3.44 ms | 24.2 ms | 0.98× | 476.0 ms (`113/15`) |
| `nbody` | 250k | **38.63 ms** | 43.72 ms | 41.84 ms | 571.9 ms | **1.08×** | 296.2 ms (`59/7`) |
| `dot_saxpy` (AVX2) | 100k×100 | **4.81 ms** | — | 11.35 ms | 271.6 ms | **2.36×** | — |

All four AWFY Teal benchmarks and `dot_saxpy` run with **zero heap allocations and zero GC** (`audit = true, stress = 1`).

> **Image opcode ceiling ([`image.lua`](../image.lua#L78-L87)):** Currently 60 of 64 6-bit opcodes are used (`47` base + `9` `bin` + `4` `un`). In Phase 1, `image.lua` encodes `bin <subop>`, `un <subop>`, and `kget <table_id>` as 1 opcode plus 1 sub-byte — freeing **19 slots** (`60 -> 41`) with zero runtime cost (decoded once in `image.load`) to accommodate `NIL`/`BOOL` constants and bitwise ops.

---

## 2. The 5-Tag NaN-Boxed Value Universe

[`native/abi.h`](../native/abi.h) already reserves the high 16-bit tag space above `CANON_NAN` (`0x7ff8000000000000`), currently using only `INT_TAG` (`0xfff9`) and `PTR_TAG` (`0xfffa`). Using two more slots yields one completely uniform value universe with **zero hidden `L` state table** (unlike `lua.lua`):

```text
0x0000_0000_0000_0000 .. 0xfff8_ffff_ffff_ffff   FLOAT  IEEE-754 double (NaNs -> CANON_NAN 0x7ff8...)
0xfff9_0000_0000_0000 | (uint32_t)n              INT    signed 32-bit integer (tag 1)
0xfffa_0000_0000_0000 | (48-bit Box*)            PTR    non-moving object (header word -1: ARRAY/TABLE/RAW/GROW)
0xfffb_0000_0000_0000                            NIL    universal nil (hir.NIL = 6, truth = 0)
0xfffc_0000_0000_0000 | (0 or 1)                 BOOL   false (0) / true (1) (hir.BOOL = 7, truth = payload)
```

*(Note: `lua.lua` keeps its own object-based Lua tags `10..13` independently; TealJIT uses the unboxed NaN-box tags `NIL` and `BOOL` directly with zero allocations.)*

### Design Guarantees
- **Unions & optionals are uniform and zero-box:** `integer | nil`, `boolean | nil`, `boolean | integer`, `Rec | nil`, `any`, `type(x)`, `tostring(x)`, `print(x)`, and empty map slots all distinguish `0`, `false`, and `nil` with a single tag check and zero heap boxing.
- **Teal truthiness vs HIR `truth`:** HIR `truth(x)` ([`abi.h`](../native/abi.h#L77-L81), [`alu.lua`](../alu.lua#L70-L73)) keeps `0`, `0.0`, `NIL`, and `BOOL(false)` falsy for HIR/Lisp compatibility. In Teal, **`0` and `0.0` are truthy** (only `nil` and `false` are falsy), so `teal.lua` lowers `if e` by static type:
  - `boolean` -> direct `if e`
  - `T | nil` (non-boolean `T`) -> `e ~= nil` (uses `branchieq x, NIL`, zero `tag` load)
  - `any` or `boolean | T` -> `e ~= nil and e ~= false`
- **Unified `boolean` representation:** All materialized Teal `boolean` values use `BOOL_TAG` (so `boolean -> any`, `type(b)`, `G_VAL`, and generics `<T>` never mix representations). HIR `CMP` still returns `INT 0/1` for direct `if (a < b)` fusion (`branchilt`/`branchflt`), materializing `BOOL_TAG` only when a comparison escapes as a value. `{boolean}` still packs 1 byte/element inside `G_U8`.
- **Numeric `integer` & bitwise semantics:** keep LassoJIT's `INT` (`i32`) with exact overflow-to-`FLOAT` (`f64`, exact up to 2^53). This matches all existing stencils and AVX2 `v4i32`/`v4i29ok` reductions without duplicating the VM's numeric tower. Add 5 binary `i32` bitwise ops (`band` `&`, `bor` `|`, `bxor` `~`, `shl` `<<`, `shr` `>>`) with **Lua 5.4 range-safe 32-bit shift semantics** (`>>` logical via `uint32_t`, negative shift reverses direction, `|shift| >= 32` yields `0` — never C UB). Lower unary `~x` (`bnot`) in `teal.lua` to `bin bxor x, -1` to avoid extending the float-only `hir.UN` path.
- **FFI `i64`/`u64` exactness ceiling:** wide C integers crossing via `mknumber` box into IEEE-754 `double` ([`generate.lua`](../native/generate.lua#L287)). 48-bit Linux x86-64 user pointers (`Ptr<T>`, `CStr`) are exact; arbitrary `i64`/`u64` values beyond `±2^53` lose low bits unless held in an 8-byte `RAW` box.
- **Static `sure_int` proofs:** [`teal.lua`](../teal.lua) already eliminates redundant `INT`/`FLOAT` guards on `#a`, `rload i32/u8`, `%`, comparisons, `not`, and unmodified `fornum` induction variables.
- **Single batched stencil rebuild (Phase 1 checklist):** adding `NIL_TAG`, `BOOL_TAG`, and the 5 binary `i32` bitwise ops happens once in Phase 1 (~2.5 min rebuild). Update together:
  - [`native/abi.h`](../native/abi.h#L74-L76): update `tag(Val)` so `NIL`/`BOOL` never dereference `payload(box(x))[-1]` (SIGSEGV).
  - [`alu.lua`](../alu.lua): represent `NIL`, `FALSE`, and `TRUE` as interned sentinel tables (never raw Lua `nil`/`false`, which collide with "unknown" in `S.learned`/`v.const`).
  - [`pe.lua`](../pe.lua#L282): extend `KINDS` with `hir.NIL` and `hir.BOOL`.
  - [`native/generate.lua`](../native/generate.lua#L126-L133): add `branchbool` alongside `branchint`/`branchfloat` and the 5 bitwise stencils.
  - [`native/rt.c`](../native/rt.c#L599-L603), [`native/lua_rt.c`](../native/lua_rt.c#L121-L162), [`native/api.lua`](../native/api.lua#L47-L60): extend `rt_unpack`, `slot_*`, `l_enter`, and Lua marshaling to handle `NIL`/`BOOL` alongside `INT`/`FLOAT`.
  - [`image.lua`](../image.lua#L78-L87): switch `bin`/`un`/`kget` to opcode + sub-byte encoding.

---

## 3. One Product Abstraction: `Layout(words)` and `Layout(raw)`

Instead of separate mechanisms for records, tuples, closures, interfaces, C structs, and flat arrays, TealJIT uses one compile-time `Layout` descriptor in two storage modes:

### 3.1 `Layout(words)` — NaN-Boxed Slots in `Box(TABLE)`

Fixed 0-based 8-byte word slots `0..k-1`, with header word `-2` (`hir.SHAPE`) holding a unique negative TBAA/type ID (`-1, -2, ...`), strictly disjoint from dynamic `hir.SHAPES` IDs (`0, 1, ...`).

Every word-based product shares this layout:
- **`record`:** sorted field names mapped to fixed slots; field reads emit `loadk` with `load_kind(field_type)` (so `b.x` compiles directly to `fieldf xmm, r, off`).
- **`tuple` `{A, B, ...}`:** slots `0..#tuple-1` with per-slot `load_kind`.
- **Flat `closure`:** slot `0` holds `fn_ref` (`fref`), slots `1..k` hold captured values (or 1-slot ref cells only for mutated captures).
- **Mutable `module` state:** one fixed-slot `Layout(words)` record per module holding its non-constant top-level locals (zero dynamic global table lookups). Only module functions transitively touching mutable module state take it as an implicit parameter (stateless functions keep zero hidden params). Because module state lives in `main`, `escape.lua` automatically lifts anything stored into it to `HEAP`.

Two major Teal features fall out **for free** from the negative `SHAPE` ID:
1. **TBAA:** [`pe.lua`](../pe.lua) already checks `o_sid ~= id_sid` on `TABLE` stores, so storing slot `i` of record `A` never invalidates cached loads of slot `i` of record `B`.
2. **`interface` & multiple inheritance (`record C is A, B`):**
   - Concrete receivers dispatch statically with zero checks.
   - Polymorphic `s: Interface` receivers execute `promote sh, s, SHAPE` followed by a **static HIR dispatch tree** (`if`/`elseif` or binary search on `sh`) over the known implementors of `I` (emitted directly in HIR — **no external `kget` dispatch tables**).
   - This lives inside ordinary `.lj` bytecode (zero image-format or IP-relocation changes), LBBV constant-folds the promoted `sh` to a single direct `call` or `loadk` (**zero extra vtable slot on records**), and `escape.lua` sees direct `call` summaries — preserving **S0/S1 zero-GC** and `call.kind` float homing.
3. **Record metamethods (`__add`, `__sub`, `__mul`, `__div`, `__unm`, `__eq`, `__lt`, `__le`, `__len`, `__index`, `__call`, `__tostring`):**
   - Concrete record receivers emit direct static calls `Rec____add(a, b)` (zero metatable lookup, inlineable, and scalar-replaceable in PE).
   - Interface/union receivers dispatch through the same `promote SHAPE` + static HIR dispatch tree.

### 3.2 `Layout(raw)` — System V Aligned Byte Offsets

Compile-time byte offset table (`offset` aligned to `hir.ctype(t).align`, total `stride` rounded to max field alignment), lowered directly to `rload`/`rstore`:
- **C structs (`Ptr<C>`):** typed views over unmanaged C pointers or `ralloc` buffers.
- **Flat value-packed primitive record arrays (`{Body}` AoS / SoA):** records whose fields are all primitives (`number`/`integer`/`boolean`) can store elements contiguously inside a single `ralloc` buffer with stride `sizeof(Body)` (or split SoA buffers) — eliminating per-element `Box` headers and pointer chasing while unlocking AVX2 over record fields.
- **`raw_disjoint` TBAA invariant ([`pe.lua`](../pe.lua#L618-L626)):** `rload`/`rstore` of distinct C types (`t1 ~= t2`) on `RAW` objects are treated as non-aliasing. This is sound for non-union `Layout(raw)` structs and typed `GROW`s as long as direct `RAW` buffers are not type-punned across conflicting element types in the same trace (`ffi` calls and non-`RAW` pointer stores already clear `raw_places`).

---

## 4. Sequences (`GROW`) & Open-Addressed Maps (`{K:V}`)

### Sequences (`Box(GROW)`)

| Teal Type | Grow Kind | Element Storage | `GROW_BUF` `loadk` | Notes |
|---|---|---|---|---|
| `{boolean}` | `G_U8` | `uint8_t[]` (1 B) | `hir.RAW` | `memset` fill in `table.create`. |
| `string` | `G_STR` (`5`) | `uint8_t[]` (len + 1 B) | `hir.RAW` | Distinct `KIND` from `{boolean}`; NUL-terminated for zero-copy C `cstr`/FFI; `LEN` = logical `#s` (excl. NUL); unused `GROW_CAP` (slot `0`) caches 32-bit hash. |
| `{integer}` | `G_I32` | `int32_t[]` (4 B) | `hir.RAW` | AVX2 `v4i32ld`/`v4i32st` + `v4i29ok` overflow guard. |
| `{number}` | `G_F64` | `double[]` (8 B) | `hir.RAW` | AVX2 `v4f64ld`/`v4f64st`. |
| `{T}` (refs/unions) | `G_VAL` | tagged `Val[]` (8 B) | `hir.ARRAY` | Per-element `load_kind(T)` on read. |
| Flat `{PrimRec}` | `G_RAW(stride)` | contiguous `Layout(raw)` | `hir.RAW` | Phase 5 optimization; reuses `rload`/`rstore`. |

- Inside bounds-checked `@index` reads/writes (`0 <= idx < len`), `len >= 1` guarantees `GROW_BUF` is allocated, enabling `loadk RAW`/`ARRAY`, parameter-array `GROW_BUF` hoisting in [`fusion.lua`](../fusion.lua), and `[VEC4 AVX2!]`.
- Raw buffers of distinct element ctypes (`u8`, `i32`, `f64`) are strictly disjoint in both [`pe.lua`](../pe.lua) (`raw_disjoint`) and [`fusion.lua`](../fusion.lua) (`alias_pairs`).
- Cold raw appends (`a[i] = v` at `i == #a + 1`) call lazy outlined `__tl_push_<ctype>(arr, val)` helpers; `G_VAL` appends and `table.insert` stay inline to preserve S0/S1 destination passing.

### Maps (`{K:V}`)

One open-addressed hash table built directly on top of typed `GROW`s:
- `states` (`G_U8`: empty / occupied / tombstone)
- `keys` (`G_I32` for integer keys, `G_F64` or `G_VAL` for number keys — normalizing `-0.0 -> +0.0` and rejecting `NaN` per Lua semantics, `G_VAL` for `G_STR`/ref keys)
- `vals` (reuses `G_F64`, `G_I32`, `G_U8`, or `G_VAL`!)

Values remain unboxed, the probe loop is identical across all `{K:V}` types, `pairs(m)` walks occupied slots with zero closure allocation, and short-lived maps stay on **S0/S1** via `escape.lua`.

---

## 5. Functions, Closures, Multi-Return, Generics & Modules

- **Direct calls:** bare `call`/`tail` with zero hidden env parameter. Function metadata carries `returns_scalar` (into `escape.lua`), `ret_kind` (`call.kind` into `pe.lua` and `lower.lua`), and `scalar_params`.
- **Escaping function values & closures:**
  - Every function value stored in a variable, table, or parameter is a flat `Layout(words)` closure record `{ fn_ref, cap1, ... }`.
  - Indirect calls always load slot `0` and execute `calli fn, { cb, args... }` (zero branching between capturing and non-capturing values).
  - Non-capturing functions escaping as values emit a 1-line wrapper `foo__clo(env, ...) return foo(...) end`.
  - Mutable captured locals allocate a 1-slot cell only when mutated; immutable captures copy straight into the closure record.
  - Non-escaping closures stay on **S0/S1** — because [`escape.lua`](../escape.lua#L265-L270) currently forces all `calli` args to `HEAP`, either `escape.lua` resolves `calli` targets from slot-0 `fref`s in the closure's points-to set, or `teal.lua` specializes local non-escaping closures to direct `call`s.
- **Multi-return (`return a, b` / `local x, y = f()`):** lowers directly onto LassoJIT's existing `mret` / `mcall` opcodes (up to `vm.MAX_RETS = 10` in [`vm.lua`](../vm.lua#L47-L48)). Teal knows exact arities and per-slot types statically, eliminating runtime `nret` dispatch. Extend [`escape.lua`](../escape.lua#L311-L320) with full `mcall` summary propagation (`calls` tracking, `param_heap`/`param_ret`/`param_stores`, `st.dest`, `loop_is_scoped`/`insert_scopes`) plus per-slot `returns_scalar` and `returns_fresh`.
- **Varargs (`...`):** fixed-arity specialization for internal calls; packed `{T}` fallback when arity is dynamic.
- **Representation-based generics (`<T>`):** specialize by **machine representation** (`f64`, `i32`, `bool`, `val` for scalar values; `G_F64`, `G_I32`, `G_U8`, `G_VAL` for `{T}` containers) rather than every nominal record name:
  - `sort<number>` -> `sort__f64`, `sort<integer>` -> `sort__i32`, `sort<Body>` and `sort<Node>` share `sort__val`.
  - Full unboxed primitive performance with at most 4 specializations per type parameter; applies uniformly to generic functions, methods, and records.
  - Generic code invoking metamethods on `T` (e.g., `sort<Rec>` using `__lt`) dispatches via `promote SHAPE` + static dispatch tree (devirtualized by LBBV) or includes the metamethod binding in the specialization key.
- **Whole-program modules (`require "mod"`):** `third_party/tl.lua` (`tl.process` / `env.loaded`) already resolves and typechecks dependency graphs. TealJIT compiles every module into one HIR program, giving cross-module direct calls, inlining, TBAA, and S0/S1 proofs with zero dynamic `require` overhead.

---

## 6. Typed C FFI

Built directly on LassoJIT's existing FFI primitives ([`hir.lua`](../hir.lua#L191-L216), [`native/rt.c`](../native/rt.c#L634-L681)): `i8..u64`, `f32`, `f64`, `bool`, `ptr`, `cstr`, `void`, `rt_symbol("lib:sym")`, `ffi`, `ralloc`, `rload`, `rstore`, `addr`, and `cstr`.

### Core Teal-Native Surface
- `ffi.load(soname)` and `ffi.bind(lib, sym, sig, opts)` — compile-time resolved direct HIR `ffi` instructions (zero dynamic dispatch or marshaling).
- `Ptr<T>`, `CStr`, and `ffi.data(arr_or_str)` — zero-copy `addr(buf[GROW_BUF])` pointer to contiguous `{number}`, `{integer}`, `{boolean}`, or NUL-terminated `string` buffers.
- Typed C structs via `Layout(raw)` — compile-time System V offsets lowered directly to `rload`/`rstore`.
- Unmanaged memory: `ffi.malloc`, `ffi.free`, `ffi.sizeof`, `ffi.copy`, `ffi.fill`.

### Memory Safety & S0/S1 Escape Rules

LassoJIT's Immix heap and S0/S1 scope stacks are **non-moving** — pointers never relocate during synchronous C calls. `ffi` HIR statements carry a `noescape` boolean field read by [`escape.lua`](../escape.lua#L258) (replacing the hardcoded `memcpy`/`memset` check).

| C Call Annotation | `escape.lua` Effect on Pointer Args | Typical Use |
|---|---|---|
| `noescape = true` | Buffers may stay on **S0/S1** (zero GC, zero heap alloc) | `memcpy`, `memset`, `libm`, `zlib`, `BLAS` |
| Default (unknown) | Forces passed buffers to **`HEAP`** (`R_HEAP`) | C code that may retain pointers |
| Unmanaged `Ptr<T>` | Outside GC & S0/S1; explicit `ffi.free` | `malloc`, `SDL_Window*`, `sqlite3*` |

### Optional `cdef` Layer & ABI Limits
- A standalone build-time `cdef` tool (outside the JIT core) can parse C headers and emit Teal `Layout(raw)` + `ffi.bind` declarations without bloating `teal.lua`.
- System V AMD64 ABI limits in `hir.signature`: up to **6 integer/pointer** and **8 floating-point** arguments per call; struct-by-value and C-to-Teal callback trampolines are deferred cleanly until needed. See §2 for the 53-bit `i64`/`u64` exactness ceiling and §3.2 for the `raw_disjoint` TBAA invariant (do not type-pun a direct `RAW` buffer in place within the same trace).

---

## 7. Layered Stdlib, Error Handling, Performance Levers & Layout

### 3-Layer Standard Library

Injected into Teal's `env.globals` (same pattern as `table.create` in [`teal.lua`](../teal.lua)) so every call is strictly typechecked before lowering:

- **Layer 0 — Compiler intrinsics:** `ipairs` (desugars to canonical 0-based `fornum`, getting `[VEC4 AVX2!]` for free), `pairs`, `type`, `assert`, `math.sqrt`/`abs`/`floor`/`ceil`/`min`/`max`, `string.len`/`byte`, `table.create`, `ffi.*`.
- **Layer 1 — Pure HIR / Teal helpers** *(get S0/S1, PE, TBAA, and AVX2 automatically)*: `table.insert`/`remove`/`move`/`concat`/`sort`/`unpack`, `string.sub`/`rep`/`char`/`lower`/`upper`/`reverse`/`find`/`match` (pattern subset), `math.random` (`xorshift64`/`pcg32`), `{K:V}` maps.
- **Layer 2 — Thin `ffi` over libc/libm:** `math.sin`/`cos`/`tan`/`asin`/`acos`/`atan`/`exp`/`log`/`sinh`/`cosh`/`tanh`/`pow` (also powers `^`), `print`, `tostring`, `tonumber`, `string.format` (specialized on literal formats), `os.clock`/`time`/`getenv`/`exit`, `io.write`/`open`/`File`.

### `macroexp` & `where` Metaprogramming
- **`macroexp` (compile-time typed macros):** `local macroexp` and record `macroexp` methods are typechecked and expanded at the AST level by `third_party/tl.lua` before HIR lowering — zero `loadstring`, zero runtime call overhead, full PE constant folding, S0/S1 escape elimination, and AVX2 vectorization. Single-use parameter checking prevents accidental double evaluation.
- **`where` (user-defined union discrimination):** `record Foo is Bar where <predicate>` lowers to an inline predicate during `is` narrowing checks — no runtime RTTI table required, and PE folds redundant checks across branches.

### `pcall`/`error` & Coroutines
- **`pcall`/`error`:** do **not** use C `jmp_buf` ([`rt.c`](../native/rt.c#L721-L732) resets `setjmp` on every JIT entry and returns to Lua on LBBV compilation transfers). Instead, keep an explicit guest-side handler stack on `State` (`{ saved_fp, resume_ip, saved_dest, s0_mark, s1_mark }`). `error(msg)` restores `fp` and S0/S1 watermarks, places `(false, msg)` in return registers, and dispatches to `resume_ip` — safe across LBBV transfers and coroutines with zero leaked scope memory.
- **Coroutines:** LassoJIT already keeps explicit guest frames on `fp` and per-`State` S0/S1 stacks (not the C stack), so a coroutine is cleanly a heap `State` + `fp` stack + S0/S1 pair when implemented.

### Next Performance Levers
1. **Loop Bounds-Check Elimination (BCE):** omit both `0 <= idx` and `idx < len(a)` inside `for i = 1, #a` (or `n <= #a` entry guard) when `a` is never resized in the loop (targets `sieve`, `queens`, and AVX2 scalar tails).
2. **Range-proven `INT`:** propagate Teal `for` bounds and `% N` masks into `sure_int` / PE intervals to eliminate remaining `INT`/`FLOAT` guards.
3. **Flat `G_RAW(stride)` primitive record arrays:** contiguous `Layout(raw)` AoS/SoA buffers for zero pointer chasing and AVX2 over record fields.
4. **Cost/pragma HIR inlining:** allow hot non-recursive callers (e.g., `Queens:get_rc`/`set_rc`, which measured **1.45× faster** steady-state at the cost of extra versions) to opt in via weight or `@inline`.

### Code Organization & CLI

```text
teal.lua      Teal AST + reporter types -> direct primitive HIR
teal_lib.lua  Prelude signatures + stdlib, map, and FFI HIR builders
tealjit.lua   CLI driver: `check`, `build` (.lj image, no tl.lua at runtime), `run`
```

`third_party/tl.lua` remains dynamically loaded and excluded from `bundle.lua`, keeping compiled `.lj` images and runtime binaries tiny with fast startup.

---

## 8. Coverage Matrix & 5-Phase Roadmap

### Complete Coverage Matrix

| Feature | Phase | Core Mechanism |
|---|---|---|
| `number`, `integer`, `boolean`, `string` | **Done** *(refine P1)* | `FLOAT`, `INT`(+`FLOAT`), `BOOL_TAG` (unifying current `INT` in P1), `G_STR` (split from `G_U8`, NUL-terminated + cached hash in P1) |
| `local record`, `Rec.new`, `Rec:method`, TBAA | **Done** | `Layout(words)` + negative `SHAPE` IDs |
| `{number}`, `{integer}`, `{boolean}`, `{T}`, `table.create` | **Done** | `G_F64`, `G_I32`, `G_U8`, `G_VAL` + `loadk RAW`/`ARRAY` |
| `if`/`elseif`/`else`, `while`, `repeat`, `fornum`, `do`, `break` | **Done** | Structured HIR + canonical 0-based `for` |
| Direct calls, recursion, tail calls, pure leaf inlining | **Done** | `call`/`tail` + `call.kind` + `returns_scalar` |
| `+ - * / // %`, `< <= > >= == ~=`, `and`/`or`/`not`, `#`, `as`, `math.sqrt/abs/floor/ceil` | **Done** | `hir.PRIM` / `hir.UN` / `sure_int` |
| `NIL`/`BOOL` tags, bitwise (`& \| ~ << >>`), sub-opcodes | **P1** | `abi.h` + `hir.lua` + `alu.lua` + `image.lua` (single rebuild; unary `~` -> `bxor -1`) |
| `T \| nil` & general unions + `is` narrowing | **P1** | `NIL`/`BOOL` tags + type-driven truthiness + PE narrowing |
| Multi-return (`return a, b`, `local x, y = f()`) | **P1** | `mret`/`mcall` + full `mcall` summaries & per-slot `returns_scalar`/`returns_fresh` in `escape.lua` |
| Tuples, `enum`, `for i, v in ipairs(a)` | **P1** | `Layout(words)`, consts, canonical 0-based `fornum` |
| Record metamethods (`__add`..`__tostring`) | **P1** | Static call (concrete) / `promote SHAPE` dispatch tree (abstract) |
| `interface` & multiple inheritance (`is`) | **P1** | Negative `SHAPE` + `promote` + static HIR dispatch tree (`.lj`-native, S0/S1-safe) |
| Closures & first-class functions | **P2** | Uniform flat `Layout(words)` closure + `calli` (slot-0 `fref` or devirt for S0/S1) |
| Multi-file `require` & mutable module state | **P2** | `tl.process` whole-program HIR + module `Layout(words)` |
| Maps `{K:V}` + `pairs(m)` | **P2** | Open-addressed `states`/`keys`/`vals` over `GROW` (`-0.0 -> +0.0`, reject `NaN`) |
| `varargs (...)` | **P2** | Fixed-arity specialization / packed `{T}` |
| Stdlib (`print`, `assert`, `math`, `string`, `table`, `io`/`os`, `^`, `..`) | **P3** | 3-layer stdlib (§7) |
| `pcall`/`error` (and coroutine-ready state layout) | **P3** | Guest handler stack on `State` (`fp`, `resume_ip`, `dest`, S0/S1 watermarks) |
| `macroexp` & `where` metaprogramming | **P3** | AST-level typed expansion + inline union predicates (zero `loadstring`, zero runtime cost) |
| `tealjit` CLI (`check` / `build` `.lj` / `run`) | **P3** | Precompiled LIR image without `tl.lua` |
| Typed C FFI (`ffi.load`/`bind`/`data`/`Layout(raw)` structs) | **P4** | Existing `ffi`/`rload`/`rstore`/`addr` + `ffi.noescape` flag |
| Optional standalone `cdef` generator | **P4+** | Emits Teal `Layout(raw)` + `ffi.bind` stubs |
| Representation-based generics (`<T>` -> `f64`/`i32`/`bool`/`val`) | **P5** | At most 4 specializations per type param (`G_*` for `{T}`) |
| Loop BCE, range-proven `INT`, selective inlining | **P5** | Eliminates inner-loop bounds/overflow checks |
| Flat primitive record arrays (`G_RAW(stride)` AoS/SoA) | **P5** | Reuses `Layout(raw)` + AVX2 over record fields |

### Phase Verification Gates
- **P1:** single stencil rebuild passes `lua test.lua` (0 failures); `image.lua` stays well under 64 base opcodes; `0`/`0.0` are truthy in `if x`; `integer | nil` distinguishes `0` from `nil`; `boolean | nil` distinguishes `false` from `nil`; `string` and `{boolean}` are distinct at runtime (`G_STR` vs `G_U8`); multi-return & `ipairs` stay zero-GC S0/S1 and `ipairs` vectorizes with `[VEC4 AVX2!]`; `interface` dispatches via static HIR tree and devirtualizes cleanly.
- **P2:** non-escaping closures and `{K:V}` maps pass `audit = true, stress = 1` with zero heap allocs; multi-file `require` program compiles to one LIR image.
- **P3:** `tealjit build` produces a `.lj` image executing without loading `third_party/tl.lua`; `pcall` recovers without leaking S0/S1 bytes under `audit = true`; `macroexp` and `where` execute with zero GC/heap allocs.
- **P4:** end-to-end C binding (`libm` / `zlib` or `sqlite3`) with zero-copy `ffi.data(buf)` and verified `noescape` zero-GC execution.
- **P5:** `sort<number>`/`sort<integer>`/`sort<Rec>` specialize to `f64`/`i32`/`val`; BCE measurably closes the `sieve` gap vs LuaJIT; flat `{Body}` improves `nbody` memory density and speed.

---

## 9. Gradual Lua (`any` Everywhere + `.lua` Mode)

TealJIT runs plain untyped `.lua` code and `any`-typed values in `.tl` on the **exact same 5-tag runtime** with zero C/stencil/VM changes and zero cost to strict `.tl` paths.

### Frontend Modes & Mixed `require`
- **`.tl` files:** strict `tl.check_string` (full Teal 0.25 type proofs, zero guards on proven types).
- **`.lua` files:** syntax-only `tl.parse` into the exact same AST (avoiding Teal lax mode's spurious narrow-type errors on valid Lua like `local s = 0; s = s + 0.5`). Every binding defaults to `TI_ANY`; literals and local constants still fold. Top-level scripts without `return fn` or `main` are wrapped directly as `main`.
- **Mixed `require`:** `.tl` and `.lua` modules compile into a single HIR program and `.lj` image. When `.tl` calls `require("foo")` and `foo.lua` exists: if `foo.d.tl` exists alongside it, callers typecheck against `foo.d.tl`; otherwise `require("foo")` is permitted and yields `any`.

### Unified 5-Tag Universe & Disjoint `SHAPE` Space
Every value across `.tl` and `.lua` shares the existing runtime tags (`INT`, `FLOAT`, `NIL`, `BOOL`, `GROW`, `TABLE`, `RAW`), partitioned cleanly by `SHAPE`:

| Tag | Discriminator | Meaning | Lua `type(v)` |
|---|---|---|---|
| `INT` / `FLOAT` | — | Integer / IEEE double | `"number"` |
| `NIL` / `BOOL` | — | `nil` / `false` / `true` | `"nil"` / `"boolean"` |
| `RAW` | — | C buffers / `CStruct` / `CPtr` | `"userdata"` |
| `GROW` | `KIND == G_STR` | Immutable NUL-terminated byte string (with cached FNV-1a hash) | `"string"` |
| `GROW` | `KIND ~= G_STR` | Strict Teal typed array (`G_I32`/`G_F64`/`G_U8`/`G_VAL`) | `"table"` |
| `TABLE` | `SHAPE == clo_tbaa` | Function / closure | `"function"` |
| `TABLE` | `SHAPE >= 0` | **`DynTable`** (dynamic Lua table using `hir.SHAPES`) | `"table"` |
| `TABLE` | `SHAPE < 0` and `~= clo_tbaa` | Strict Teal `record` / `tuple` / `{K:V}` map / flat SoA | `"table"` |

Because strict Teal `TABLE`s always have negative `SHAPE < 0` and `DynTable` always has `SHAPE >= 0`, `pe.lua` TBAA proves they never alias at zero cost.

### `DynTable` Layout & String-Key Unification
A `DynTable` is a `Box(TABLE)` of 8 inline slots (`hir.INLINE_SLOTS`):
- `[-1] TAG = hir.TABLE`, `[-2] SHAPE >= 0` (`hir.SHAPES`: `slots`, `count`, `fkind`, `successor_{i,f,g,_}`, `widen`, `slot_sym`), `[-3] META` (metatable or `0`), `[-4] EXT` (`0` lazily, or a 3-word `Box(TABLE)` `{ EXT_OVER, EXT_ARR, EXT_HASH }`).
- **`EXT_OVER` (slot 0):** `G_VAL` grow for symbol-keyed fields at slot `>= 8`.
- **`EXT_ARR` (slot 1):** typed `GROW` (`G_EMPTY -> G_I32/G_F64/G_U8 -> G_VAL`) for dense `1..len` integer keys — enabling unboxed loads/stores and `[VEC4 AVX2!]` vectorization even in untyped `.lua` array loops.
- **`EXT_HASH` (slot 2):** open-addressed `{any:any}` map (reusing `teal_lib.lua`) for sparse, non-positive, float, bool, table, and non-symbol string keys.
- **String-key unification:** literal `t.x` and `t["x"]` compile directly to `hir.symbol("x")` → `promote SHAPE` + `kget` + `loadk`. Dynamic `t[s]` checks finalized `__lua_str_to_sym(s)` (covering only static field symbols actually used in the program): if `sym > 0`, it dispatches via finalized `__lua_dyn_sym_get`/`set` (so `kget` always folds in PE); if `sym == 0`, it accesses `EXT_HASH`.

### Dynamic `any` Operations (Lua 5.4 Semantics)
Hot paths stay inline in HIR so LBBV eliminates guards in 1 iteration and hands monomorphic loops to `fusion.lua`; cold/slow paths live in `teal_dyn.lua`:
- **Arithmetic (`+ - * / // % ^`, unary `-`):** inline `INT`/`FLOAT` fast paths (with overflow-to-`FLOAT`, floored `%` for both int and float, and integer/float `//`). Non-numbers fall to `__dyn_arith_slow`, which implements **Lua 5.4 string-to-number coercion** (e.g. `"10" + 5 == 15`) via `__dyn_str_to_num` before raising a `pcall`-catchable `throw`.
- **Comparisons & equality:** inline numeric (`1 == 1.0`) and `G_STR` comparisons; `NaN` never equals itself; table keys normalize integer-valued floats (`t[1.0] == t[1]`).
- **Bitwise (`& | ~ << >>`, unary `~`):** inline `INT` fast path + exact-integer `FLOAT` coercion + Lua 5.4 signed/oversized shift rules.
- **Loops:** dynamic numeric `for` guards integer bounds to enter the exact same canonical 0-based / bottom-tested `INT` loop as strict Teal, with a `FLOAT` fallback. `ipairs`/`pairs` iterate `DynTable` (and strict `GROW` arrays) cleanly.

### Phased Rollout (G1–G3)
- **G1:** `DynTable`, `teal_dyn.lua`, dynamic `any` ops with Lua 5.4 semantics, `.lua` mode via `tl.parse`, `tealjit.lua` `.lua` CLI support, unit tests, and AWFY `.lua` benchmarks.
- **G2:** Full `META` hooks (`__index`, `__newindex`, `__call`, `__add`..`__unm`, `__eq`/`__lt`/`__le`, `__len`, `__concat`, `__tostring`, `__pairs`), `setmetatable`/`getmetatable`/`raw*`, 3-word dynamic closure header `[direct_fn, arity, dyn_fn]` with runtime arity/vararg normalization, lazy `_G` via `mod_params`, general `for ... in f, s, var` iterators.
- **G3:** Mixed `.tl` ↔ `.lua` transitive `require` (with optional `.d.tl` typed boundaries) and zero-copy Teal `GROW` / `record` / `{K:V}` interop from `any`/`.lua`.
