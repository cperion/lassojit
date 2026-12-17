# lassojit's memory layer: design

Status: design, not implemented. Ideas taken from QuartzVM (`docs/architecture/GC.md`, `SPEC.md` §10,
`vm/rt/gc.qz`, the language's tables and grows), not its code.

Today lassojit has no memory management: every object is `calloc`ed into a list freed at the end of the
run (`native/rt.c`), a table reserves a slot for every symbol of the program, and an array is a fixed
number of tagged words. This note designs the whole layer at once: what objects are, where they live,
and how they are reclaimed.

## Principles

- **Orthogonal aggregates.** Two kinds of aggregate, each with one job: a **record** (a table: named
  fields, laid out by a shape) and a **sequence** (a grow: indexed elements of one kind, in a buffer).
  Behaviour (metatables, hooks) is separate from storage and applies to both. A string is a sequence of
  bytes with the `string` metatable, not a third kind.
- **No new IR concept for them.** Records and sequences are library code (`expand.lua`) over the
  primitives HIR already has: header words at negative offsets, `alloc`, `load`, `store`, `promote`,
  `kget`, and the typed memory access of C (`cload`, `cstore`). The JIT specializes them with the
  mechanisms it already has: a table's shape and a grow's element kind are header words, made known by
  `promote`, and what follows from them is constant.
- **One meaning.** The reference interpreter needs no memory management (Lua's GC serves it); the JIT
  must give the same results. The collector and the scope stacks are runtime and backend concerns, and
  the HIR they need is a few primitives with one meaning each.
- **Precise and non-moving.** NaN-boxing makes every heap pointer recognizable (`PTR_TAG`), the VM's
  roots are few and known, and nothing in native code ever has to be updated because an object moved.

## 1. Objects

Every heap object has a **physical header** for the collector, then the words HIR sees: its header
words at negative offsets (`TAG`, and per kind `SHAPE`/`KIND`, `META`, `LEN`, ...) and its payload at
offsets 0, 1, ...

```text
physical header   size (in words), mark epoch, flags (large, on S0, on S1), layout (traced or raw)
HIR header        words -4 .. -1
payload           words 0 .. size-1
```

The layout says whether the payload is words to trace (`Val`s) or raw bytes (never traced).

### 1.1 Records (tables)

- Header words: `TAG = TABLE`, `SHAPE`, `META`, and what reaches the fields (below).
- Storage: open (below). A record can gain fields after it is allocated, and objects do not move, so a
  record cannot grow in place: something is indirect. Two answers:
  - **A shape plus a sequence**: the record's fields are a `val` grow, at the index the shape gives;
    adding a field is a `push`, which may move the buffer but never the record. No constant, nothing new:
    the grow already covers storage, growth and scope allocation. One load more per access, to reach the
    buffer, which PE forwards within a unit.
  - **Inline slots and an extension** (QuartzVM: 8 inline slots): saves that load for the first fields,
    at the price of a constant with nothing to derive it from.
- `tget`/`tset` promote the shape as today; with the slot a constant, the access is a `load`/`store` at
  a known place.
- This replaces "a slot for every symbol of the program" with records of their own size.

### 1.2 Sequences (grows)

- Header words: `TAG = GROW`, `KIND` (the element kind), `LEN`, `CAP`, `META`, and `BUF`, the buffer:
  a heap object of its own, raw for scalar kinds, traced for `val`.
- Element kinds: `u8`, `i32`, `f64`, `val` (any value), and `empty` (no element yet). An empty grow takes
  the kind of its first element; storing an element of another kind widens it to `val` (a new buffer,
  same header, so every reference stays valid).
- `gget`/`gset`/`gpush`/`glen` are library code: check the tag, promote `KIND`, check the index against
  `LEN`, then one typed access into the buffer. With the kind known:
  - the element's size and C type are constants (`kget` on a table of kinds), and an access is an
    `rload`/`rstore` at the index times the size;
  - what an element read gives is known: `f64` gives a FLOAT, `i32` and `u8` an INT, so the kind tests
    that follow a load from a record or an array today disappear;
  - `push` is a bounds check against `CAP`, a store, and `LEN + 1`; a full buffer goes to a helper that
    allocates a bigger one and copies.
- Strings are `u8` grows with the `string` metatable; C strings (`cstr`) become their buffers, with a
  zero byte past `LEN`.
- Arrays (`anew aget aset alen`) become `val` grows; the language keeps both spellings or keeps grows only.

### 1.3 Word memory and raw memory

HIR names two memories, kept apart:

- **Word memory**: the payload words of objects, each a tagged value (`Val`). `alloc`, `load`, `store`
  and `promote` access it by word index (the header words at negative indices). PE models it fully:
  places, forwarding, fresh objects followed until they escape. The collector traces it.
- **Raw memory**: bytes holding C-typed values (`hir.CTYPES`). PE never forwards it: every access is
  residual and keeps its place among the others and among C calls, which may write it. The collector
  never traces it.

Raw memory is C memory (an address, a number) or the payload of a **raw object**, which the collector
owns. Four primitives, one meaning each:

| Statement | Meaning |
|-----------|---------|
| `ralloc dst n` | a raw object: the header words every object has (`TAG = RAW`, `LEN = n`), then `n` bytes |
| `rload dst type base off` | the `type` value at byte `off` of `base`'s raw memory: `base` is a raw object (its payload) or a C address; `off` is an operand |
| `rstore type base off v` | the store of one |
| `addr dst x` | the raw address of raw object `x`'s payload, a number, to hand to C |

- `rload`/`rstore` with a number as the base are what `cload`/`cstore` are today: those two go, and raw
  access is one thing.
- Offsets are operands, so an element's offset is its index times its size, and a pointer word is never
  turned into a number by arithmetic.
- A copy is `memcpy` through the FFI (`addr` on both buffers): between taking the addresses and the call
  nothing allocates, and nothing moves anyway.
- What `rload` gives is of the kind its C type says: an `f64` element is a FLOAT, with no test.
- An address from `addr` stays valid while its object is reachable (the collector does not move
  objects); C must not keep it past the call it was given to.
- In the reference, a raw object is an object holding an FFI byte buffer; `rload`/`rstore` go through the
  runtime's typed access, and `addr` is the buffer's address.

A grow's buffer is a raw object for the scalar kinds, and a word object for `val`.

## 2. The heap: Immix, mark-region, non-moving

In `native/rt.c`, one heap per run.

- **Blocks and lines.** 32 KiB blocks of 128-byte lines; the first lines of a block hold its line marks,
  its free-line count and its state (free, recyclable, full).
- **Allocation.** A bump pointer (`cur`, `limit`) in a hole, a run of free lines in the current block.
  When it runs out: the next hole of the block, then a recyclable block, then a free block; collect only
  when the heap is due (blocks in use and large bytes past the limit). Objects over one line and up to
  8 KiB bump in a separate overflow block so they do not waste small holes; larger objects are allocated
  one by one and listed.
- **Marking.** An epoch in each object's physical header (marks are never cleared), an explicit mark
  stack, and each live object marks the lines it spans.
- **Sweeping.** Per block, count the marked lines: free, recyclable or full. Nothing moves.
- **Growth.** After a collection, the limit grows with what survived.

### 2.1 Roots

All precise:

- the data stack, from its base to `M`: every word with `PTR_TAG` is a root;
- the registers live at the safepoint (§2.2);
- the global cells the backend uses as scratch (`S`-relative), which may hold pointers;
- the live parts of the scope stacks (§3).

The return stack holds only return addresses, and shapes are compile-time tables (heap words hold shape
numbers): nothing there to scan.

### 2.2 Safepoint and the live-register mask

Only allocation collects, and allocation is a call of the runtime from a stencil (`alloc`). At that
call, `r0 .. r8` hold values only some of which are live; a dead register may hold a stale pointer into
memory swept since, so the registers cannot all be roots.

PE knows, at every statement it emits, which locations hold values still needed. The `alloc` statement
records the registers live across it (like `inputs`, an annotation); the backend passes it as an
immediate, the stencil saves the registers into the state, and the collector scans those named by the
mask.

### 2.3 Write barriers

None: the collector is neither moving nor generational.

## 3. Scope stacks: S0 and S1

Goose-style destination-passing regions, as in QuartzVM.

- **Two stacks per run**, each a bump pointer over 32 KiB slabs. A slab is never given to the heap.
- **A function version has a destination `D`** (heap, S0 or S1), where it builds the values it returns,
  and a temporary stack `T`: the other stack when `D` is one, S0 when `D` is the heap. Its scopes (its
  body, each loop iteration) mark `T` on entry and restore it on exit, one store each. It never restores
  `D`, so what it builds for its caller survives its own scopes.
- **HIR:** an allocation names where it goes (heap, `D` or `T`), and a scope's entry and exit are two
  primitives (mark a stack, restore it). One meaning each: in the reference, a scope's restore does
  nothing and every allocation is the heap's.
- **The destination is VM state.** A call passes its callee's destination; the callee's entry context
  holds it, like `ip`. LBBV then makes the versions of a function per destination lazily, only for the
  destinations that occur: what QuartzVM clones by hand (up to three versions) comes from versioning.
- **The proof** that an object never outlives its scope is a pass over HIR before compile-time PE
  (lifetime groups with containment, summaries over the call graph's strongly connected components, the
  nesting check between the two stacks), so any frontend gets it. Without the proof, everything is on
  the heap: the proof only ever moves allocations off it.
- **With the collector.** Scope objects are flagged and never marked or swept; the live parts of both
  stacks are scanned as roots (a scope object may point into the heap). A grow's buffer is allocated
  where its header is, and may extend in place at the top of a scope stack.
- PE's own fresh objects stay what they are: never allocated unless they escape. The scope stacks cover
  what PE cannot remove, objects that cross versions and calls.

## 4. Checking

- **Audit mode:** swept lines and popped scope slices are poisoned; a use of freed memory then faults.
- **Stress mode:** a collection every N allocations.
- `test.lua` runs its programs, and the lassolisp programs, in both modes, against the reference.

## 5. Order of work

1. The object model and the Immix heap in `rt.c`, with the live-register mask at `alloc`.
2. Raw memory (§1.3): `ralloc`, `rload`, `rstore`, `addr`, replacing `cload`/`cstore`. Records with
   inline slots and an extension; sequences (grows) with element kinds; strings as `u8` grows.
3. The scope stacks: their primitives, the destination in contexts, the proof.

## Open questions

- How a record stores its fields (§1.1): a shape plus a sequence, or inline slots and an extension.
- Whether arrays stay as a spelling of `val` grows.
- Where exactly the live-register mask is computed: in the PE that emits register code (the projection
  through `INTERP`), since that is where registers are decided.
- The heap limit's growth policy.
