# LassoJIT partial evaluator refactor

**Status: implemented.** This records the design and cutover plan. See [JIT.md](JIT.md) for the architecture. Source references below name the pre-refactor code, not permanent line numbers.

## Decision: change the representation and its consumers together

Keep one evaluator over `hir.MEANING`. Give definitions, path facts, virtual memory and physical locations distinct owners. Make control-flow joins explicit. Keep the two useful ways to run PE: structured HIR and incremental interpretation of a VM block.

**Hard cutover.** Change the producer and every consumer of a representation in the same change. Delete the old representation, its parsers and its exports. Intermediate edits can break the build. Do not spend code making an intermediate checkout work.

- No compatibility wrappers, dual writes, old/new switches, migration readers, shadow evaluator or temporary translation tables. If two changes cannot stand alone without one, combine them.
- Keep real compiler boundaries: HIR, the image format, version contexts and native calling conventions. Translating between PE identities and target cells is real work. Translating between two generations of PE is not.
- In particular, keep the **generated** layout adapters in `lbbv.lua` when a generalized version expects a different physical layout. They serve running code, not the refactor.
- Start in `pe.lua` with local functions and plain Lua tables. No new framework, pass manager, class hierarchy or file per concept. Extract a module only if it owns a complete mechanism and cuts dependencies.
- No new optimization passes, allocator policy, versioning heuristics, image revision or native ABI changes. Do not turn this into a general rewrite of the VM.

## What must survive

1. `image.lua` specializes expanded source HIR before lowering. Static PE does not virtualize allocations. It produces ordinary structured HIR.
2. `lbbv.lua` steps the same partial binding one statement at a time, stopping at promotions, unknown branches, dispatch boundaries and halts. It must not manufacture a structured program just to call PE.
3. `context.lua` describes what a target version accepts, independent of the evaluation that discovered it. It owns cell renaming, frame liveness, cache policy, object numbering, context keys and generalization.
4. `fusion.lua` composes residuals, specializes them, lowers and reinterprets them, then specializes against destination layouts. Keep both specializations. `inputs`, `ends`, `live`, `after`, exit values and relative stack positions have semantic meaning.
5. `lower.lua`, `vm.lua` and `native/backend.lua` consume residuals, not PE state. Keep positional instructions, kind annotations, stack/register conventions and ordering of effects. Do not teach the backend to look up PE facts.

The refactor succeeds when a reader can follow a primitive from `hir.MEANING` to a folded value, reuse, or one emitted instruction without reconstructing the context serializer or register allocator.

## Two failures that determine the design

Both cases are in `test.lua`, alongside a third regression found during implementation: when both arms overwrite `n`, an earlier alias `x = n` must retain the original value even if `n` was its only physical location. The existing harness compares each result with the reference with fusion off and on.

### A. A fact on the last path is not a fact at the loop exit

```lua
-- n = 1: reference 1, JIT 0 in both modes
{ { 'bin', 'eq', 'c', 'n', 1 },
  { 'loop', { { 'if', 'c', { { 'break' } }, {} }, { 'break' } } },
  { 'ret', 'c' } }
```

The first break reaches the exit with `c = 1`. Only the other path reaches the second break, with `c = 0`. The current `run` continues after the loop with facts from the last path it visited. Resetting assigned variables does not help: `c` was defined outside the loop. The correct residual returns the comparison, not either constant. The same issue applies to blocks and breaks to enclosing scopes.

### B. Two references to one child must stay aliases

```lua
-- n = 0, k = 1: reference 42, JIT -1 in both modes
{ { 'anew', 'a', 2 }, { 'anew', 'b', 1 },
  { 'aset', 'a', 0, 'b' }, { 'aset', 'a', 1, 'b' },
  { 'aget', 'x', 'a', 'n' }, { 'aset', 'x', 0, 42 },
  { 'aget', 'y', 'a', 'k' }, { 'aget', 'z', 'y', 0 }, { 'ret', 'z' } }
```

Keep **both** indices dynamic. Replacing `k` with a literal masked the failure in the audit. Separately, calling `pe.escape` on that virtual graph emitted three allocations: the parent and two copies of its child. The old escape snapshots the words before rewriting aliases, so a later word still points at the old virtual child. This proves an identity defect, not yet that it fully explains `-1`. Trace the first dynamic access, the mutation and the second load through the new representation. If the program still fails, inspect stale place facts and boundary reconstruction rather than declaring the allocation fix sufficient.

## Target representation

One evaluation starts at `pe.new_state` (also used by `context.enter`). Its forks share definitions, not execution history. A new compilation of a block or a new specialization of a fused region starts a fresh evaluation. No process-wide PE IDs or definition registry. A context or residual must not keep an evaluation alive.

The following is the target data model, not an instruction to create a wrapper around every table. Names are chosen to make ownership visible.

```lua
S = {
  scope = { next_id, next_object, defs, sizes }, -- shared by forks
  env = {},          -- logical variable / stack or frame cell -> value
  ops = {},          -- canonical pure operation key -> result id
  learned = {},      -- id -> exact guest constant on this path
  heap = {},         -- virtual object id -> words or realized pointer
  places = {},       -- pointer id -> offset -> observed value
  holder = {},       -- physical location -> id
  locations = {},    -- id -> set of physical locations
  out = {},          -- residual list for this path
  -- static, turn, cache, stack_base: evaluation and placement policy
}
```

`scope` allocates names monotonically within this evaluation. Entries in `defs` and `sizes` are immutable once published. No module-level `OP_OF`, value counter or object counter. Keep `hir.temp()` separate: residual temporary names may meet when independently compiled regions are composed. Audit name collisions there before changing that unrelated lifetime.

### Values and definitions

Retain the small value forms: `{const = k}`, `{id = i}`, `{base = b, offset = n}`. Frame/stack bases and virtual allocation bases are distinguishable; neither is an integer. A symbolic input or effect result has an ID but no pure definition. An ID is not a register number. A value may have no location, one location, or several.

A pure definition is structured, for example:

```lua
defs[12] = { op = 'tag', a = { id = 7 } }
defs[13] = { op = 'bin', prim = 'lt', a = { id = 7 }, b = { const = 2 } }
```

Store operand values, not the names of variables that once held them. Treat values as immutable; update a binding by replacement. Preserve operand order. Do not add algebraic normalization here.

`ops` is a path-local index. A single private key builder may still encode constants, addresses and IDs as a string for Lua lookup. It must distinguish integer zero, both float zeros and other guest literals using the existing literal codec. **No code decodes this string.** Inference, learning and context export walk `defs`. Context keys are a separate target-relative encoding.

Use one path to get or create the ID of a pure operation, whether it comes from HIR, a restored context tree or an operand proof. Recording a known result means binding that ID in `learned`, not replacing its definition with a constant. A lookup-only query must not invent facts or populate the index. Pure definitions can outlive a branch in `scope`; their existence proves neither availability nor execution on any other path.

### Knowledge is still values

Preserve the algorithm in `JIT.md`: tags, comparisons and bounds are facts about values, not three new mutable analyses.

- `refine` substitutes exact constants and resolves realized virtual identities. `known` asks for a fact. `available` asks whether a constant or readable location can supply the result now. Never use the first as proof of the second.
- An imported expression can have an ID before it has code. If later demanded, compute it into its home and attach the location to the existing ID. If its last physical copy disappears, a pure operation may be recomputed. Loads, allocations, calls and FFI are not pure operations in this index.
- `learn` reads the condition's definition. Comparisons produce INT 0 or 1. A true arbitrary condition is not necessarily 1. A false number is not necessarily INT 0. Numeric equality alone does not establish representation identity (`1 == 1.0`, signed zeros, NaN). Keep integer equality substitution restricted to justified integer cases.
- `tag_of`, negative tag proofs, result kind and bounded interval queries consume structured operands. Keep ranges derived on demand. Preserve the existing depth bound and conservative unknown result. Do not infer INT for INT arithmetic without a non-overflow proof; division, remainder and comparisons keep their guest rules.
- `inputs` describe operand kinds **before** the destination is overwritten. Re-teaching those facts during composition uses the same operation path as a branch or context import. Do not infer a fact from a physical register name after that register has been reused.

### Memory and object identity

`env` is for logical bindings only. Stop scanning it for `O…:` and `*…:` entries. Known stack and frame addresses still resolve to their logical cells. `heap` owns virtual words; `places` owns observations of real memory. A virtual word is a strong use of its value. A place is not: losing its last readable copy may simply force a reload.

Each allocation has a stable identity and immutable size. On a given path its entry is either `{words = {[offset] = value}}` or `{real = pointerValue}`. Absent virtual words read as guest **INT 0**, not FLOAT 0.0. Preserve negative header offsets. A fork must not share mutable words or realization state with its sibling. Start with ordinary table copies; don't introduce a persistent data structure.

Escape is a graph operation, not a tree walk:

1. If this path already realized the object, return that pointer. Resolve references through this mapping even when they were captured before the escape.
2. Otherwise emit the allocation, give the result an ID and a location, and publish `real` **before** descending into any words. Keep the old words locally until initialized.
3. Visit offsets in deterministic order. Resolve each child at the moment it is used. Self references, shared children and cycles all use the published pointer. Skip only stores equal to the allocator's exact INT-zero default.
4. Record the actual stored values in `places` and the justified tag fact. All reads, stores, comparisons, materialization and context export must agree on whether a base is still virtual. No stale `{base=…}` may compare unequal to its own realized pointer.
5. Keep the pointer available while any live binding or reachable virtual word still needs it. Do not make every historical allocation permanently live. Do not serialize `real` as a fresh object.

A dynamic access that forces escape must continue with the **resolved pointer ID**, not the old virtual base. Use the same write-through and alias invalidation rules as other real stores. Invalidate observations that may alias, retain disjoint constant offsets and proven header/payload separation. Index by a constant offset or a symbolic index identity, not its current register. Calls that can reach guest memory invalidate affected observations; keep the existing separate C memory contract.

### Layout and residual emission

Keep the current destination-home policy, ring order, spill preference and parallel move algorithm. They are not the problem. Make their inputs explicit.

- `hold` and `drop` own both directions of the location map. A move changes locations, not definitions. A logical assignment changes a binding, not necessarily memory.
- `needed` considers logical live uses, reachable virtual words and pending moves, not cached real-memory observations. Last-use operands (`ends`) can release their locations after their values and input proofs have been captured.
- For a residual result: capture operands and annotations, select the home, preserve any last live copy it overwrites, emit the instruction once, publish its result location and bind the destination. Preserve the current delayed destination mechanism if it still expresses this cleanly.
- Materialization takes explicit source values and physical destinations. Resolve escapes before scheduling moves. Elide identities, schedule destinations no pending read or live value needs, break cycles with a temp. Do not create fake `env` names for virtual words just to reuse the scheduler. Delete the unused `dsts` bookkeeping.
- Keep deterministic ordering where choices affect generated code. Do not rely on Lua table iteration to assign object numbers, select spills or order boundary writes.

## Control flow: define the join before writing the walker

`run` should dispatch statements and follow known control. Put the semantics of fork, join, residual loops and transfers in named local functions. The shared partial binding remains the only implementation of data semantics.

### Fork and branch

A fork shares `scope` and read-only policy, copies path-local bindings, facts, heap, places and location sets, and starts a fresh output list. Never copy a cached binding closure that closes over the parent. Arm-local output belongs to the arm; the parent emits the structured `if` once.

- No continuing arms: the list terminates. One continuing arm: adopt its state, not its output buffer. Two continuing arms: merge only the incoming paths that actually reach this join.
- Retain equal values when they have a common readable representation. Equal IDs alone are insufficient if the arms leave them in disjoint locations. Materialize live differences on the corresponding edges and bind the resulting homes at the join. Keep a common kind even when the incoming values differ.
- Keep only facts true on all incoming paths and expressible over surviving values. Compare pure operations by structure over surviving operand identities, not branch-local result numbers alone. Intersect valid places and physical copies; never union them.
- Keep a virtual object across a join only if its reachable state agrees. If one arm realized it or its words differ, reconcile live aliases on the incoming edges before joining. Never interpret a missing word caused by disagreement as the INT-zero default.

### Loops, blocks and nonlocal transfers

Use the existing structured scope stack. Each scope has a head contract, an after contract and the incoming exits that actually reach it. A `break depth` targets that scope's **after**, a `cont depth` its **head**. Neither is ordinary fallthrough. A block's normal completion is an after-edge; a residual loop's normal completion is a backedge.

1. Derive live head and after homes from assignments and the existing liveness metadata. With no metadata, preserve the current conservative treatment of assignments. Include values that must survive clobbers even if they are not assigned by source name.
2. Establish the loop head before evaluating the body. Materialize loop-carried inputs, give changing bindings fresh identities and forget facts dependent on prior iterations. Preserve invariant facts only where justified. Invalidate mutable memory observations. Reconcile reachable mutable virtual objects before a backedge can invalidate their assumed contents; materialize at entry when necessary. Do not introduce iterative PE or a fixed-point analysis.
3. Evaluate the residual body once. Each transfer emits the moves required by its target, then records the outgoing state for that target, then terminates that path. Never append a move after a `break` or `cont`. If reconciliation needs information from later edges, keep the predecessor output position and insert moves before its terminator.
4. Build the continuation from the reachable after-edges, **not from the state left by walking the body**. Use the same join rules as for `if`. Backedges do not contribute facts directly to the after-state. No after-edge means no continuation. A nested transfer must not pollute an intermediate scope.
5. Keep the common case small: one predecessor needs no intersection. A scope can accumulate a meet instead of retaining full states when all incoming layouts are already fixed. Do not implement both strategies without a reason.

## Version boundaries and fusion

Make the following edits with the representation change they consume, not in a later compatibility phase.

| File | Final responsibility | Remove |
|---|---|---|
| `pe.lua` | Value definitions, facts, memory semantics, fork/join, placement and emission | Global provenance, parsing keys, mixed memory namespace, implicit last-path joins |
| `context.lua` | Project facts to live target cells and object words; rebuild them in a fresh scope; choose layouts | `parts` for PE keys, `pe.op_of(id)` global reads, direct construction of PE key strings, fake word slots |
| `lbbv.lua` | Step VM nodes and choose exits; derive both successor contexts from the same boundary | Saving, swapping and restoring selected tables on `S` for branch facts |
| `fusion.lua` | Compose residuals and choose entry/exit layout policies | Assumptions about PE-internal word names or the structure of fact tables |
| `memory.lua` | VM cell naming and offsets still used by lowering, VM and contexts | Encoders/parsers used only by the removed PE namespaces; check remaining callers first |
| `image.lua`, `lower.lua`, `vm.lua` | Existing program and residual contracts | No churn unless a concrete caller requires it |
| `docs/JIT.md` | State the actual knowledge, integer overflow and merge rules | Unqualified INT + INT gives INT, and any description contradicted by the final evaluator |

### Context projection

- On exit, name live values deterministically by target cells or virtual words. Walk structured definitions recursively until reaching those names or constants. Drop facts with unnameable leaves and fully constant expressions. Keep the existing target-relative tree format, stable ordering and generalization behavior. Scope IDs must not leak into version keys.
- On entry, reconstruct aliases and virtual identities first, then words and places, then intern operation trees over the new values and learn their constants. A proof does not imply a machine location. Support references between objects by creating all identities before populating words.
- Compute boundary moves once. Change the current `facts` closure to consume the path state explicitly rather than reading a captured mutable `S` for arm-specific knowledge. Build each successor from a fork of the same post-placement state and teach its condition there. Neither arm changes the other or emits the common moves twice.
- Preserve dynamic return and promotion behavior: resolve the outgoing operand before moving F/M, retain target-relative frame information until the target is known, and avoid retaining the entire PE scope in a long-lived exit record. Inspect delayed callbacks for captured state.
- During fusion, keep slot remapping and operand-proof remapping together. Both PE passes get fresh scopes. No identity from an earlier pass is meaningful unless translated through its residual operands or the target context.

## Implementation order

These are work units, not compatibility milestones. Work through a unit across files before running the suite. If a target invariant spans units, land the relevant pieces together rather than building a bridge.

### 1. Establish the two reproductions and replace provenance

Add the two small HIR cases above. Record their failures once; no expected-failure flags or duplicated test harness. Replace global IDs and `OP_OF` with the evaluation scope and structured pure definitions. Convert `tag_of`, `learn`, `fits`, `teach`, pure result publication and context tree import/export in the same sweep. Delete key decoding and obsolete exports. The two known failures are the work list, not a reason to maintain a parallel evaluator.

### 2. Replace memory representation and escape

Move virtual words and observations out of `env`. Convert `partial.read/load/store`, promotion, escape, use tracking, materialization, `context.enter/leave/cached_top`, and fusion entry/exit handling together. Remove obsolete name codecs. Use the shared-child case to follow the emitted allocations and mutation. Finish when aliasing survives the boundary and the program returns 42.

### 3. Replace state branching and structured control

Implement one fork and one join discipline over the final state. Replace inline branch merging, loop/block exit handling and LBBV's temporary state swaps. Pass the selected path to context projection. Keep the residual walker short enough to see the control algorithm. Finish when both ways out of the loop preserve the right result and nested transfers still target the right scope.

### 4. Finish the cut

Remove unused fields, duplicated fact construction, exports without callers and comments describing deleted representations. Update `docs/JIT.md` alongside the code. Review the final data flow from one arithmetic instruction and one virtual allocation through an exit. Do not add a cleanup layer or preserve an old internal API for hypothetical consumers.

## Verification budget

Use the existing reference runner. The permanent additions are the two regression programs, not a new verification subsystem. While debugging, inspect the smallest residual that answers the question. Add another focused case only for a distinct failure uncovered during the work.

```sh
lua test.lua
lua lassojit.lua lisp lisp/interp.lisp 20
```

Run these on the coherent replacement, and earlier if useful. `interp` must still return **2470** in both modes; it exercises fresh INT-zero words and range-driven specialization. Before the new cases the suite reported 35,721 ALU results, 94 programs and 35,910 JIT results with zero failures. Counts are context, not assertions. Check that the existing suite actually exercises fusion; enabling it is not evidence that a region fused.

Use the CLI's existing versions, fusions, transfers and timing output on a representative loop if code shape changes materially. Investigate unexplained jumps in version count, lost specialization or extra allocations. Do not demand identical residual text, exact register names or a timing threshold. No permanent verifier, fuzzing project, benchmark harness or assertion pass is a prerequisite.

## Definition of done

- One evaluator and one representation. No global PE provenance, semantic key parsing, duplicate datastructures for migration or obsolete caller APIs.
- A definition says what a value is; a path says what it knows; a location says where the value can be read. None substitutes for another.
- One realized object per virtual identity on a path. Merges account for all reachable predecessors. Both observed failures are fixed through the actual compiler.
- Version keys, residuals and images are independent of evaluation-local IDs. Existing PE clients use the final model directly.
- Existing tests and the two regressions pass. The architecture document describes the resulting implementation. Stop there.
