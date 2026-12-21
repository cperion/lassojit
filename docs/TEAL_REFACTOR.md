# TealJIT Strict-Teal & Clean-OOP Refactor Plan

A compaction-proof specification for migrating the TealJIT / LassoJIT Lua codebase to **strict, type-checked Teal (`.tl`)** with clean record-based OOP and zero overengineering.

> **How to resume after compaction:** Read this file first. Pick the next `pending` item in §5, follow the build rules in §2 and style rules in §4, run every hard gate in §1, and update the status column in §5 before finishing the turn.

---

## 1. Goals, Non-Goals, and Hard Invariants

### Goals
- **100% strict Teal typechecking** across compiler, runtime, and tooling modules (`make check` → 0 errors).
- **Clean, flat record-based OOP** (`local record` + methods with explicit fields) replacing nested closure upvalue soup — especially in `teal.lua` (7,662 LOC) and `sugar.lua` (2,841 LOC).
- **Zero startup tax on Lua 5.4** via pre-generated side-by-side `.lua` files (`make gen`).
- **Beginner-friendly, small modules** with obvious ownership and data flow.
- **Zero behavioral or performance regressions** on strict Teal, Gradual Lua (`.lua` / `--!lua`), TurboLua (`.tul`), S0/S1 zero-GC, and `[VEC4 AVX2!]`.

### Non-Goals
- No deep inheritance hierarchies, abstract factories, or dependency-injection frameworks.
- No edits to C files, stencils, or `third_party/tl.lua`.
- No breaking changes to the HIR/LIR binary image format (`.lj`) or public module APIs (`teal.program`, `teal.file`, `sugar.compile`, `inspect.analyze`, `lsp.new_server`, `dap.new_server`, etc.).
- `test.lua` and `programs.lua` stay plain `.lua` unless explicitly promoted later.

### Hard Verification Gates (Required After EVERY Wave)
1. **`make check`** — `0` Teal syntax or type errors across all tracked `.tl` modules.
2. **`make gen`** — regenerates `.lua` cleanly from `.tl`; `make check-sync` (and `git diff`) confirms generated `.lua` matches `.tl` with zero hand-edits.
3. **`p5_flat_soa_vec`** — all 4 `[VEC4 AVX2!]` fusions fire, result `448.0`, zero GC (`col=0 used=0`).
4. **`nbody.lua` (`250000`)** — no compile-time or runtime regression (baseline: `comp~10.3s`, `run2~0.14s`, `res=-0.16908598899093`).
5. **Full `lua test.lua`** — `0 failures` (baseline: `35721 ALU results, 365 programs, 35978 JIT results: 0 failures`).

---

## 2. Bootstrap & Build Architecture (`tools/tlbuild.lua` + `Makefile`)

Standard `/usr/bin/lua` loads `.lua` directly with zero loader overhead. Therefore:

- **Source of truth:** `foo.tl` (strict Teal, checked into git).
- **Generated runtime:** `foo.lua` side-by-side in the repo root (checked into git so `lua test.lua`, `lua tealjit.lua`, and `bundle.lua` work out of the box with zero startup cost).
- **Generated header:** every generated `.lua` starts with:
  ```lua
  -- Generated from foo.tl via tools/tlbuild.lua — do not edit directly.
  ```

### `tools/tlbuild.lua` (~80 LOC)
Uses vendored `third_party/tl.lua` (`tl.new_env({ defaults = { gen_target = "5.4", gen_compat = "off" } })`, `tl.check_string`, `tl.generate(..., "5.4", { preserve_indent = true, preserve_newlines = true })`).

Subcommands:
- `lua tools/tlbuild.lua check` — strictly typechecks every tracked `.tl` module in topological order; exits non-zero on any syntax or type error.
- `lua tools/tlbuild.lua gen` — typechecks **all** modules first (aborts before writing any file on error), then writes each generated `.lua` with the generated header.
- `lua tools/tlbuild.lua check-sync` — verifies every generated `.lua` matches the current output of its `.tl` source byte-for-byte (prevents accidental hand-edits to generated `.lua`).

### External Boundary Declaration Files (`.d.tl`)
Add minimal `.d.tl` files so strict `.tl` modules never collapse to `any` at external seams:
- `third_party/tl.d.tl` — `tl.new_env`, `tl.check_string`, `tl.parse`, `tl.generate`, `tl.search_module`, AST/TypeInfo shapes used by `teal.lua` and `tools/tlbuild.lua`.
- `native/runtime.d.tl` — `symbol`, `ccall`, `cload`, `cstore`, `raw_alloc`, `raw_addr`, `cstr`.
- `native/backend.d.tl` — backend factory, `compile`, `enter`, `patch`, `redirect`, `flip`, `last`, `pcall_push`, `pcall_pop`, `pcall_throw`, `gc_config`, `gc_stats`.

### `Makefile` Targets
```makefile
check:
	$(LUA) tools/tlbuild.lua check

gen:
	$(LUA) tools/tlbuild.lua gen

check-sync:
	$(LUA) tools/tlbuild.lua check-sync

test:
	$(LUA) test.lua
```
Existing targets (`$(OUT)/stamp`, `$(OUT)/lassojit.lua`, `$(OUT)/lassojit`) continue working unchanged because generated `.lua` files remain in place.

---

## 3. Dependency DAG & Migration Waves

Actual acyclic `require` layers from the current codebase (24 modules, excluding `test.lua`, `programs.lua`, `bundle.lua`, `lisp.lua`, `lua.lua`, `lassojit.lua`):

```text
Layer 0 (leaves):      memory, util, alu, asdl, sugar
Layer 1 (IR/lib):      hir(alu, util, asdl), teal_lib(alu, hir)
Layer 2 (passes):      expand(hir, alu, util), escape(hir), vm(alu, hir, util, memory),
                       regalloc(hir, alu, vm), teal_dyn(alu, hir, teal_lib)
Layer 3 (PE/interp):   reference(hir, alu, expand, native.runtime),
                       pe(hir, vm, util, alu, asdl, memory),
                       lower(hir, vm, util, alu)
Layer 4 (JIT/front):   context(hir, vm, pe, alu, memory, asdl, util),
                       image(hir, vm, pe, lower, util, alu, expand, escape, memory),
                       teal(alu, hir, teal_lib, teal_dyn, sugar, third_party.tl)
Layer 5 (opt/tools):   fusion(hir, alu, vm, pe, context, util),
                       inspect(hir, alu, pe, escape, expand, teal)
Layer 6 (entry/srv):   lbbv(alu, vm, pe, context, fusion),
                       lsp(inspect), dap(alu, hir, teal, reference, lsp),
                       tealjit(alu, hir, vm, image, lbbv, teal, inspect, lsp, dap, native.backend)
```

---

### Wave 1 — Build Tooling + Leaf Foundation (4 modules, ~684 LOC)
Establishes the build loop and types the core scalar/IR vocabulary.

| File | Current LOC | Target OOP Records / Types |
|---|---:|---|
| `tools/tlbuild.lua` | new (~80) | Build driver: `check`, `gen`, `check-sync` |
| `Makefile` | 19 | Add `check`, `gen`, `check-sync`, `test` targets |
| `third_party/tl.d.tl` | new | Typed boundary for vendored Teal compiler |
| `native/runtime.d.tl` | new | Typed boundary for native C runtime |
| `native/backend.d.tl` | new | Typed boundary for native backend |
| `memory.tl` | 26 | `Memory` module (strict `string` / `integer` signatures) |
| `util.tl` | 34 | Generic helpers (`copy<T>`, `cat<T>`, `sorted_keys<T>`, `count`) |
| `alu.tl` | 198 | `FloatVal`, `BoolVal`, `NilVal`, `Scalar`, `BinOp`, `UnOp`, `Alu` |
| `hir.tl` | 426 | `Stmt`, `Func`, `Program`, `ShapeTables`, `Liveness`, `HirBinding`, `Hir` |

---

### Wave 2 — TurboLua & Tooling OOP Refactor (5 modules, ~4,214 LOC)
Cleanest first real OOP refactor; dogfoods TurboLua + Neovim `tealjit-lsp` immediately.

| File | Current LOC | Target OOP Records |
|---|---:|---|
| `sugar.tl` | 2,841 | Replace nested closures with explicit records: `Token`, `AstNode`, `Lexer`, `Parser`, `Expander`, `DeferLowerer`, `Emitter` (keep methods focused, <150 lines each) |
| `inspect.tl` | 444 | `Diagnostic`, `EscapeSite`, `Symbol`, `InlayHint`, `Analysis` |
| `lsp.tl` | 351 | `Json`, `LspServer`, `DocEntry` |
| `dap.tl` | 441 | `DebugFrame`, `DebugSession`, `DapServer` |
| `tealjit.tl` | 137 | Typed CLI entry (`CliOpts`, command dispatch) |

*(Note: `sugar.tl` can optionally be split into `sugar_lex.tl`, `sugar_parse.tl`, `sugar_expand.tl`, `sugar_defer.tl`, `sugar_emit.tl` + thin `sugar.tl` if it makes individual files easier to read; decide at Wave 2 start.)*

---

### Wave 3 — Core JIT Engine (12 modules, ~6,629 LOC)
Already compact and modular; focus is strict typing and explicit state records without changing algorithms.

**Group 3a — IR, Interpreter & VM:**
| File | Current LOC | Target OOP Records |
|---|---:|---|
| `asdl.tl` | 377 | `AsdlContext`, `TypeDef`, `Variant` |
| `expand.tl` | 407 | Typed HIR macro expanders over `hir.Stmt` |
| `reference.tl` | 191 | `DebugHook`, `DebugFrame`, reference interpreter |
| `vm.tl` | 526 | `VmProgram`, `VmState`, `LiveMap` |

**Group 3b — Analysis, Lowering & Image:**
| File | Current LOC | Target OOP Records |
|---|---:|---|
| `escape.tl` | 1,154 | `EscapeAnalyzer`, `FnEscapeInfo`, `PointToState` |
| `lower.tl` | 368 | `Lowerer`, `RegBank` |
| `regalloc.tl` | 276 | `RegAlloc`, `Interval` |
| `image.tl` | 352 | `CompiledImage`, `LoadedImage` |

**Group 3c — PE, Context, Fusion & LBBV:**
| File | Current LOC | Target OOP Records |
|---|---:|---|
| `pe.tl` | 1,164 | `PeVal`, `PeScope`, `PeState`, `LoopFrame` |
| `context.tl` | 755 | `Context`, `VirtualObj`, `WordInfo` |
| `fusion.tl` | 1,278 | `FusionEngine`, `VecLoop`, `Component` |
| `lbbv.tl` | 188 | `JitState`, `Version`, `ExitRec`, `JitStats` |

---

### Wave 4 — Splitting the `teal.lua` Monolith (3 modules → 6 clean OOP modules, ~13,400 LOC)
**Highest structural payoff.** Today `teal.lua` (7,662 LOC) is one giant `teal.program()` closure sharing ~40 mutable upvalues. Replace those upvalues with explicit fields on focused Teal records:

| Target File | Source | Responsibility & Primary Records |
|---|---|---|
| `teal_lib.tl` | `teal_lib.lua` (2,055) | `StdLib` record: FFI prelude, string/math/table/io/grow emitters |
| `teal_dyn.tl` | `teal_dyn.lua` (3,683) | `DynRuntime` record: Gradual Lua `DynTable`, metatables, strict-boundary helpers |
| `teal_types.tl` | extracted from `teal.lua` | `TypeEnv` record: `resolve`, `type_of`, `record_info`, `cstruct_info`, `flat_array_spec`, `tclass`, `load_kind`, `RecordInfo`, `CStructInfo`, `TypeInfo` |
| `teal_mod.tl` | extracted from `teal.lua` | `ModGraph` record: `.tl`/`.lua`/`.tul` discovery, `scan_ast_requires`, `ModInfo`, `FnInfo`, Pass 1 discovery, `__mod_init` generation |
| `teal_fn.tl` | extracted from `teal.lua` | `FnCompiler` record: `emit`, `nested`, `temp`, `scopes`, `bind_var`, `lookup`, `narrow_stack`, `expr`, `stat`, `block`, `call`, `closure` (replaces the ~5,000-line nested `compile_fn` closure) |
| `teal.tl` | thin orchestrator (~200) | Wires `ModGraph` → `TypeEnv` → `FnCompiler` → `DynRuntime`; preserves exact `teal.program` and `teal.file` API |

---

## 4. Teal OOP Style Guide (Anti-Overengineering Rules)

1. **Flat records + methods only.**
   ```lua
   local record Parser
     toks: {Token}
     pos: integer
     spine_depth: integer
   end

   function Parser.new(toks: {Token}): Parser
     return { toks = toks, pos = 1, spine_depth = 0 }
   end

   function Parser:peek(k?: integer): Token
     return self.toks[self.pos + (k or 0)] or self.toks[#self.toks]
   end
   ```
   No metatables unless needed, no inheritance hierarchies, no wrapper classes around single functions.
2. **Explicit state over closure soup.** If a pass shares more than 3 mutable variables across helpers, put them in a `record` and make the helpers methods on it.
3. **Strict `any` budget.** `any` is allowed **only** where guest values are genuinely polymorphic (e.g., HIR operand arrays `{any}`, raw JSON values, dynamic Lua values). All compiler state structs, AST nodes, symbol tables, passes, and module APIs must be strictly typed.
4. **Preserve algorithms and hot paths.** Do not rewrite working JIT logic during the typing wave; migrate faithfully first, optimize separately.
5. **One source of truth.** Never edit generated `.lua` files directly. Always edit `.tl` and run `make gen`.
6. **Verify `tealjit` CLI and `bundle.lua`.** `bundle.lua` continues reading generated `.lua` files untouched.

---

## 5. Live Migration Checklist

Update `Status` (`pending` / `in_progress` / `done`) as each item passes all hard gates in §1.

| Wave | Module | Status | Notes |
|---|---|---|---|
| **W1** | `tools/tlbuild.lua` | `pending` | `check`, `gen`, `check-sync` |
| **W1** | `Makefile` | `pending` | add `check`, `gen`, `check-sync`, `test` |
| **W1** | `third_party/tl.d.tl` | `pending` | vendored Teal API boundary |
| **W1** | `native/runtime.d.tl` | `pending` | native C runtime boundary |
| **W1** | `native/backend.d.tl` | `pending` | native backend boundary |
| **W1** | `memory.tl` | `pending` | 26 LOC |
| **W1** | `util.tl` | `pending` | 34 LOC |
| **W1** | `alu.tl` | `pending` | 198 LOC |
| **W1** | `hir.tl` | `pending` | 426 LOC |
| **W2** | `sugar.tl` | `pending` | 2,841 LOC → 5 clean pass records |
| **W2** | `inspect.tl` | `pending` | 444 LOC |
| **W2** | `lsp.tl` | `pending` | 351 LOC |
| **W2** | `dap.tl` | `pending` | 441 LOC |
| **W2** | `tealjit.tl` | `pending` | 137 LOC |
| **W3a** | `asdl.tl` | `pending` | 377 LOC |
| **W3a** | `expand.tl` | `pending` | 407 LOC |
| **W3a** | `reference.tl` | `pending` | 191 LOC |
| **W3a** | `vm.tl` | `pending` | 526 LOC |
| **W3b** | `escape.tl` | `pending` | 1,154 LOC |
| **W3b** | `lower.tl` | `pending` | 368 LOC |
| **W3b** | `regalloc.tl` | `pending` | 276 LOC |
| **W3b** | `image.tl` | `pending` | 352 LOC |
| **W3c** | `pe.tl` | `pending` | 1,164 LOC |
| **W3c** | `context.tl` | `pending` | 755 LOC |
| **W3c** | `fusion.tl` | `pending` | 1,278 LOC |
| **W3c** | `lbbv.tl` | `pending` | 188 LOC |
| **W4** | `teal_lib.tl` | `pending` | 2,055 LOC |
| **W4** | `teal_dyn.tl` | `pending` | 3,683 LOC |
| **W4** | `teal_types.tl` | `pending` | split from `teal.lua` (`TypeEnv`) |
| **W4** | `teal_mod.tl` | `pending` | split from `teal.lua` (`ModGraph`) |
| **W4** | `teal_fn.tl` | `pending` | split from `teal.lua` (`FnCompiler`) |
| **W4** | `teal.tl` | `pending` | ~200 LOC thin orchestrator |

---

## 6. Session Handoff Protocol

When starting or resuming a refactor session:
1. Read `docs/TEAL_REFACTOR.md` (§1 invariants, §4 style guide, §5 checklist).
2. Confirm the current baseline is clean (`make check && make check-sync` once W1 exists).
3. Work on **one wave or sub-wave at a time**; mark files `in_progress` while editing.
4. Before concluding a wave:
   - Run `make check && make gen && make check-sync`.
   - Run `p5_flat_soa_vec` (verify all 4 `[VEC4 AVX2!]` fusions + `448.0` + `col=0 used=0`).
   - Run `nbody.lua` (`250000`) and compare compile/runtime against baseline.
   - Run full `lua test.lua` (verify `0 failures`).
   - Mark completed rows `done` in §5 with any notable design notes.
