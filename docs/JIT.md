# LassoJIT: compiling by specializing a VM

LassoJIT compiles a program by partially evaluating the VM that interprets it. The VM's
instructions are known at compile time. The values in its stack and heap need not be.
A **residual** is the code the partial evaluator (PE) leaves for run time.

This document describes the implementation in this repository. The QuartzVM QIR section and
the threaded backend comparison describe related designs, not additional LassoJIT requirements.

## The big picture

There are two representations and **one language that PE evaluates**:

- **HIR** is structured code. It expresses source operations, the VM's handlers, and the residuals
  of specialized handlers. Source HIR can name a local `x`; residual HIR can name a register `r0`
  or a cell `S-1`. The operations have the same meaning in both cases.
- **LIR** is the stack instruction stream produced by lowering HIR. It determines evaluation
  order, local slots and calling convention. The VM interprets it as data. PE does not need a
  second evaluator for LIR.

```text
source HIR  → expand → escape proof → static PE → lower → LIR image
                                                              │ known instructions
                                                              ▼
entry context + VM handlers in HIR → specialize → residual HIR → native code
                                                      │
                       observed cycle → re-specialize original INTERP HIR per label
                                     → residual HIR → native code
```

`image.lua` compiles each function. `lbbv.lua` decides which interpreter state to specialize
next. `fusion.lua` provides the shared `INTERP` walker and fuses any cycle of versions as soon as
it closes. **PE does not decide which code is hot.** It evaluates the HIR it is given under the
facts it is given.

## The first Futamura projection

For an interpreter `I`, a fixed program `P` and run-time input `x`, the correctness condition is:

```text
run(PE(I, P), x) ≡ I(P, x)
```

LassoJIT applies this equation incrementally. Fix the decoded program, an interpreter node and
an entry context `C`. For **every** machine state satisfying `C`, the specialized code must
perform the same observable effects in the same order as the interpreter. It must either return
the same result or reach the corresponding continuation with the values and layout that
continuation requires. The state that triggered compilation is only one such state.

### Example: specialize an addition

Suppose the VM has already checked that `x` is an INT. The next instruction adds the literal
`1`. The instruction, its destination and the literal are known. The value of `x` is not.

| What PE knows | What remains to execute |
|---|---|
| `x = INT 41` | Result is INT 42. No arithmetic remains. |
| `x = INT 2147483647` | Result is FLOAT 2147483648.0. No arithmetic remains. |
| `x` is INT, `0 ≤ x < 10` | Compute `x + 1`. A later test that the result is INT folds to true. |
| `x` is INT, no tighter bound | Compute `x + 1`. The result may be FLOAT; a later INT test cannot be assumed true. |

Folding a result does not say whether it must be written anywhere. That depends on the next
use or exit layout. Likewise, proving the result kind can remove a later test without changing
the arithmetic stencil itself. See [the layout example](#worked-example-learning-a-constant-is-not-a-write).

### What is shared

`hir.MEANING` defines how each data statement reads operands, invokes a primitive and writes
a result. `reference.lua` supplies concrete values. `pe.lua` supplies literals, addresses and
symbolic identities. For example, both bindings read the two operands of `bin` before writing
its destination, even when that destination aliases an operand.

The bindings have different responsibilities. A reference load reads memory. A partial load
may return a virtual word, reuse a valid observation, or emit a load. An effect such as a C
call stays in the residual even if its arguments are known. Removing a call would require
a proof about its effects, not just its return value.

The first projection here specializes `INTERP`. It does not generate the Lisp parser, lowering
algorithm or native backend. Those are written directly in Lua and C.

## Data

```text
VM        : a hybrid register-stack VM (see below); its code is the LIR
INTERP    : VM handlers expressed in HIR directly over `fp`, `r0..r7`, `t0..t2` (matching the
            copy-and-patch stencil shape). A known `ip` selects a decoded LIR instruction.

Cell      = a word of memory at a place: a base plus an offset. The base is the block's fixed `fp`,
            a fresh object, or any value PE has (a pointer); the offset is a constant or a value
            (an index). Frame cells are named by offset (`S0` = `fp[0]`, `S-1` = return IP).
Value     = a literal, an address (base + offset), or a symbolic identity. PE can know the exact
            constant of an identity and also know which physical locations hold it.
Context   = what is known at the entry of a block:
            `ip`; `dest` (0 = heap, 1 = S0, 2 = S1 for destination-passing scope stacks);
            the local count of the running function; `regs` mapping live VM registers
            (`r0..r7`, `t0..t2`) and proven-`FLOAT` current-frame slots (`S<k>`) to their physical
            homes (`r0..r7`, `t0..t2`, or independent `f0..f7` XMM registers); which live locations
            hold exact constants; operations on values whose
            results are known (`tag(r0) = int`, `r0 < 2` is true), equalities between live
            locations, the words and raw elements known through pointers they hold; and the fresh
            objects they hold, with their words. Kept for the running frame's live registers and
            frame cells only, never a caller's, so that a function's versions do not depend on
            where it is called from and the context stays bounded.
Version   = { node: a HIR block of INTERP, ctx: Context, exits: [Exit], dm: fp delta }
Entry     = { version: Version, component: SCC, code: executable }
Exit      = static:  { target: node, ctx: Context, link: Entry | none }
          | dynamic: { target: node, known part of the context, links: value -> Entry }
Edge      = (source Entry, exit, observed value if dynamic, destination Entry)
SCC       = a component of the observed graph; its members retain stable entries across fusion
table     : (node, Context) -> Entry                     -- stable identity, not a code address
stack     : active path of components in the condensation DAG
```

## HIR

The evaluator follows structured control directly. It can select an `if` arm, specialize both
arms or record a transfer to an enclosing scope. The data operations inside those structures
use the shared binding described above.

### LassoJIT's HIR

`lisp.lua` translates Lisp forms into HIR. `expand.lua` expresses higher-level operations as
checks, calls and primitive operations. Both the reference interpreter and the static compiler
use that expansion. Lowering receives the specialized result, not the original Lisp forms.

| Statement | Meaning |
|-----------|---------|
| `const dst c`, `mov dst x` | a literal; a copy |
| `bin p dst a b` | a primitive of `alu.lua` (`add sub mul div mod`, comparisons, …) |
| `un p dst a` | a unary float math primitive of `alu.lua` (`sqrt abs floor ceil`) |
| `tag dst x` | the kind of a value (int, float, array, table) |
| `alloc dst n [region]` | a fresh traced object of `n` payload words (on heap, `D`, or `T(D)`) |
| `ralloc dst n [region]`, `rload`, `rstore`, `addr` | untraced raw byte objects (`RAW`), C-typed raw/C memory access, and payload address |
| `smark dst`, `sreset mark` | save and restore the current function's temporary scope stack `T(D)` (`S0` or `S1`) |
| `load dst x off`, `store x off v` | read and write a word of an object; header words (`TAG`, `SHAPE`/`KIND`, `META`, `LEN`/`EXT`) sit at negative offsets |
| `promote dst x off` | Read a word. When versioning cannot determine it, exit with its value and resume at the same operation with the word known. |
| `promote dst x` | `dst = x`, made known the same way, and `dst` becomes **green**: its value is part of what code is specialized on, and is never generalized (§ Generalization). |
| `kget dst name i [j]` | a read of a constant shape table (`slots`, `count`, `fkind`, `successor*`, `widen`); folded when the shape is known |
| `fref dst f` | a function as a value |
| `call dst f args`, `calli dst f args`, `tail f args` | a call by name; a call through a variable; a tail call |
| `if`, `loop`, `block`, `break`, `cont`, `ret`, `halt` | Structured control. `ret` returns to the caller; `halt` ends execution with a result or guest error code. |
| `ffi`, `cstr` | Call C or obtain a C string address at run time. |

The library on top (see also `docs/MEMORY.md`):

- **Sequences (grows)** `gnew glen gget gset gpush`, `anew alen aget aset`, `snew`: typed grows
  (`empty`, `u8`, `i32`, `f64`, `val`) backed by raw or traced buffers; `anew` starts as a packed
  `i32` grow widening to `val` on non-INT; strings (`snew`) are `u8` grows with a trailing zero byte.
- **Records (tables)** `tnew tmeta tsetmeta tget tset`: 8 inline payload slots (fitting in one 128-byte
  Immix line) plus an `EXT` overflow `val` grow; a table's shape is `promote`d so `slot < 8` folds
  to a single `field`/`fieldf`/`put`/`putf`. Inline slots monotonically track their field kind
  (`INT`, `FLOAT`, `GROW`, or polymorphic `0` via `widen`), so `pe.lua` infers the loaded field's
  tag directly from the promoted shape without runtime tag checks.
- **`+` on a table** calls the `@add` hook of its metatable: promote the metatable's shape, find the
  hook's slot, `load` the function, `calli` it with both operands. Other operands go to the primitive.
- **`%`** checks that both operands are ints (`ERR_TYPE`) and that the divisor is not zero (`ERR_ZERO`).

`alu.lua` defines guest arithmetic. INT is signed 32-bit; FLOAT is IEEE binary64. For two INTs,
`+`, `-` and `*` produce an INT if the mathematical result fits, otherwise a FLOAT rounded to
binary64. Mixed arithmetic converts the INT. Division returns FLOAT. Remainder uses floored
division and requires INT operands.

Native values occupy one 64-bit word (`native/abi.h`). Doubles use their own bits with NaNs
canonicalized. Other NaN patterns encode INTs and object pointers. All-zero bits mean FLOAT
`+0.0`, **not** INT zero. The allocator initializes fresh words to the latter, which is why PE
can omit a store of INT zero into an untouched virtual word.

### QuartzVM's HIR (QIR)

**Related design.** This section through “One definition per operation” describes QuartzVM,
not the instruction set accepted by `hir.lua`. Skip to [the registerized VM](#the-registerized-vm)
to continue with LassoJIT.

#### Values

Every HIR variable holds one dynamic value:

| Kind      | Notes                                                                      |
|-----------|----------------------------------------------------------------------------|
| `nil`     |                                                                            |
| `false`, `true` | booleans. `nil` and `false` are **falsy**; every other value is truthy |
| int       | 63-bit signed integer                                                      |
| double    | IEEE-754 64-bit                                                            |
| cptr      | raw C pointer                                                              |
| closure   | a function prototype plus its captured upvalues                            |
| table     | fields keyed by symbol; may have a **metatable**                           |
| grow      | growable array of one element kind: `u8` (strings), `i32`, `f64`, `val`, `raw`, `carray`; may have a metatable |
| actor     |                                                                            |

**Hooks.** A metatable entry named `@add`, `@sub`, … `@eq`, `@ne`, `@not`, `@neg`, `@bnot`, `@concat`,
`@get`, `@check`, `@iter`, `@str` is a hook: a closure an operation calls when its own rules do not
apply. The metatable itself is read as field `@meta`.

#### A HIR function

- `nparams` parameters and `nslots` **slots**: the function's variables. Any slot may be written any
  number of times. Slots `0 .. nparams-1` hold the arguments on entry; the others start as `nil`.
- a **constant pool**, the closure's **upvalues**, the program's **globals**, all referenced by index;
- an **argument pool**: lists of slots used by calls, returns and closure creation, referenced as
  `(offset, length)`;
- a sequence of **nodes** `0 .. nnodes-1`.

Every node has the same fields: `op`; `flags` (primitive, literal kind, scope, count, …); `dst` (a slot
or `NO_SLOT`); `a`, `b` (slot, index, or argument-pool offset/length); `c` (slot, constant, global,
symbol, immediate, or end node); `else` (`if` only); `next` (derived, below).

#### Structure

HIR is **structured**: control is expressed by nesting, never by arbitrary jumps. A function body is the
node range `[0, nnodes)`. Control nodes own the sub-ranges that follow them; `c` is the end of what they
own, and execution continues at `c` afterwards:

| Node at `i`               | Owns                                                        |
|---------------------------|-------------------------------------------------------------|
| `if` (else `e`, end `c`)  | then arm `[i+1, e)`, else arm `[e, c)` (empty if `e == c`)  |
| `loop` (end `c`)          | body `[i+1, c)`                                             |
| `block` (end `c`)         | body `[i+1, c)`                                             |
| `scope` (end `c`)         | body `[i+1, c-1)`; node `c-1` is its matching `scope.end`    |

Exits:

- `loop` and `block` are **break targets**; `loop` is also a **continue target**. `break d` / `cont d`
  name the target `d` levels out (0 = innermost). `cont` may only target a `loop`.
- Falling off the end of a `loop` body restarts it; a loop ends only through `break`, a return or a tail
  call. Falling off the end of a `block` continues after it.
- `ret`, `ret.pass`, `tail.s`, `tail` end the function.
- Every exit carries in `flags` the number of scopes it leaves; they are closed before the exit.

`next` is the node that runs after this one, derived from the structure: the following node or the
enclosing continuation; for `if` the node after both arms; for `loop`, `block`, `scope` their first body
node; for `break` the node after its target; for `cont` its loop; `END` for returns and tail calls.

A function is valid when every index is in range; every control range lies inside its parent's; every
`scope` ends with its own `scope.end`; every `break`/`cont` names an enclosing target (`cont` only a
loop) with the right unwind count; every return's unwind count equals the open scopes; and `next`
follows the structure.

#### Operations

`s[x]` is slot `x`; `K[i]` constant `i`; `G[i]` global `i`; `U[i]` upvalue `i`; `args(a,b)` the `b`
slots listed at pool offset `a`. The class says what kind of effect the operation has: `pure`; `prim`
(pure on base values, may call a hook or raise); `read` / `write` (mutable state); `alloc`; `call`;
`err` (may raise); `world` (observable outside); `ctrl`.

| Op          | Fields                                          | Class | Meaning |
|-------------|-------------------------------------------------|-------|---------|
| `lit`       | `flags`=nil/false/true, `dst`                   | pure  | `s[dst] = nil / false / true` |
| `int`       | `dst`, `c`=imm32                                | pure  | `s[dst] = c` |
| `const`     | `dst`, `c`                                      | pure  | `s[dst] = K[c]` |
| `mov`       | `dst`, `a`                                      | pure  | `s[dst] = s[a]` |
| `bin`       | `flags`=prim, `dst`, `a`, `b`                   | prim  | `s[dst] = prim(s[a], s[b])` |
| `bini`      | `flags`=prim, `dst`, `a`, `c`=imm32             | prim  | `s[dst] = prim(s[a], c)` |
| `un`        | `flags`=prim, `dst`, `a`                        | prim  | `s[dst] = prim(s[a])` |
| `call.s`    | `flags`=nwant, `dst`, `a`,`b`=args, `c`         | call  | call `K[c]` with `args(a,b)`; results to `s[dst .. dst+nwant-1]` |
| `call`      | `flags`=nwant, `dst`, `a`,`b`=args, `c`=slot    | call  | call `s[c]` likewise |
| `tail.s`    | `flags`=unwind, `a`,`b`=args, `c` or `END`      | call  | tail-call `K[c]`, or the running function when `c = END` |
| `tail`      | `flags`=unwind, `a`,`b`=args, `c`=slot          | call  | tail-call `s[c]` |
| `getg`      | `dst`, `c`                                      | read  | `s[dst] = G[c]` |
| `setg`      | `a`, `c`                                        | write | `G[c] = s[a]` |
| `getu`      | `dst`, `a`                                      | read  | `s[dst] = U[a]` |
| `newclo`    | `flags`=dest, `dst`, `a`,`b`=args, `c`          | alloc | new closure of `K[c]`'s prototype; upvalue `k` = `s[args[k]]`, or the new closure itself for `NO_SLOT` |
| `newobj`    | `flags`=dest, `dst`                             | alloc | `s[dst] =` new empty table |
| `getf`      | `dst`, `a`, `c`=symbol                          | read  | `s[dst] = s[a].c` |
| `setf`      | `a`, `b`, `c`=symbol                            | write | `s[a].c = s[b]` |
| `newgrow`   | `flags`=dest, `dst`, `a`=element kind           | alloc | `s[dst] =` new empty grow |
| `geti`      | `dst`, `a`, `b`                                 | read  | `s[dst] = s[a][s[b]]` |
| `seti`      | `a`, `b`, `c`=slot                              | write | `s[a][s[b]] = s[c]` |
| `push`      | `a`, `b`                                        | write | append `s[b]` to grow `s[a]` |
| `check`     | `dst` (optional), `a`, `b`                      | err   | raise unless `s[a]` matches type `s[b]`; `s[dst] = s[a]` |
| `is`        | `dst`, `a`, `b`                                 | pure  | `s[dst] =` whether `s[a]` matches type `s[b]` |
| `iter`      | `dst`, `a`, `b` (optional)                      | call  | `s[dst] =` step function of `s[a]`, `s[b] =` initial state |
| `nrets`     | `dst`                                           | read  | `s[dst] =` number of values the last call returned |
| `hole`      | `flags`=kind, `dst`, `a`, `c`=symbol            | world | raises the hole error |
| `print`     | `a`                                             | world | print `s[a]` (through `@str`) |
| `if`        | `a`, `else`, `c`=end                            | ctrl  | then arm if `s[a]` is truthy, else arm otherwise |
| `loop`      | `flags`, `c`=end                                | ctrl  | loop over the body; flag `counted` is a lowering hint only |
| `block`     | `c`=end                                         | ctrl  | run the body once; a break target |
| `scope`     | `flags`=S0/S1, `dst`=mark slot, `c`=end         | ctrl  | open a scope on stack S0 or S1 |
| `scope.end` | `flags`=S0/S1, `a`=mark slot                    | ctrl  | close it |
| `break`     | `flags`=unwind, `a`=depth                       | ctrl  | leave target `a` |
| `cont`      | `flags`=unwind, `a`=depth                       | ctrl  | restart loop `a` |
| `ret`       | `flags`=unwind, `a`,`b`=args                    | ctrl  | return `args(a,b)` |
| `ret.pass`  | `flags`=unwind                                  | ctrl  | return exactly what the last call returned |

#### Primitives

Each primitive tries its rules in order. "Number" is int or double. A binary hook is looked up on the
left operand's metatable, then the right's, and called with `(a, b)`.

| Primitive           | Rules, in order |
|---------------------|-----------------|
| `add` `sub` `mul`   | int ∘ int → int if no overflow; number ∘ number → double; hook; error |
| `div`               | number / number → double; hook; error |
| `mod`               | int % nonzero int → int (`x % -1 = 0`); hook; error |
| `lt` `le` `gt` `ge` | int ∘ int → bool; number ∘ number → bool; hook; error |
| `eq` `ne`           | **hook first** (`@eq`/`@ne`; for `ne`, `@eq` negated); int/int, number/number, `nil == nil`, same kind with identical bits; otherwise not equal |
| `band` `bor` `bxor` `shl` `shr` | int ∘ int → int (shift count mod 32); hook; error |
| `neg`               | int → int except −2³¹; number → double; hook; error |
| `not`               | **hook first** (`@not`); otherwise `true` iff falsy |
| `bnot`              | int → int; hook; error |
| `concat`            | string-convertible values → new string; hook; error |

#### Semantics of the rest

- **Field read**: `@meta` gives the metatable. On a grow: `len`, `cap`, then its metatable chain, then
  the grow namespace. On a table: its own field, otherwise its metatable's prototype chain, where a
  `@get` hook is called with `(object, name)`. Anything else is an error. `setf` writes the own field.
- **Indexing**: on a grow, an int index reads or writes an element of the grow's kind; on a table, a
  string index names a field. `push` appends to a grow.
- **Calls**: the callee receives the arguments (a vararg callee packs the extra ones). A call wanting
  `n` results writes the first `n` returned values, `nil` for missing ones; at most 8. `nrets` and
  `ret.pass` see what the last call returned. Calling a non-function goes through its call hook, else
  errors. A tail call closes its open scopes and the callee's results are the caller's.
- **Types**: a value matches a primitive type (`int`, `dbl`, `nil`, `bool`, `fn`, `table`, `grow`,
  `actor`, `cptr`, grow kinds) when it has that kind; an optional type when it is `nil` or matches the
  inner type; a type with a `@check` hook when the hook, called with `(type, value)`, is truthy; a
  structural record type when it is a table with every field matching; a nominal type when its
  metatable is the type. `check` raises "type check failed" otherwise.
- **Scopes**: besides the heap there are two scope stacks, S0 and S1. `newobj`, `newgrow`, `newclo`
  allocate on the heap, S0 or S1 per `flags`. `scope` saves its stack's mark in the mark slot;
  `scope.end` and every exit leaving the scope reset the stack to it, freeing what was allocated there.
  Scope allocation is only emitted where the object provably does not outlive the scope.
- **Iteration**: a closure is its own step function (state `nil`); a table or grow with `@iter` calls the
  hook, which returns step function and state; a grow without hook uses the default iterator; anything
  else is an error.

#### One definition per operation

Each operation's meaning is written **once**, as a body against an abstract binding:

```text
bin(h, n) = let a = h.read(n.a); let b = h.read(n.b); h.write(n.dst, h.prim2(n.flags, a, b)); h.next(n)
```

The binding supplies the leaves: `lit imm_i32 const_val read read_opt write next prim2 prim1 getg setg
getu newclo newobj getf setf newgrow geti seti push_el check_ty is_ty iter_op nrets hole_op print_op
call_op call_term branch loop_op block_op scope_op scope_end_op brk_op cont_op ret_op ret_pass_op`.

- The **concrete** binding runs operations on values: the reference semantics.
- The **partial** binding runs the same bodies on known/unknown values: this is `PE`.

## The registerized VM

The VM is a **hybrid register-stack machine** whose state matches the copy-and-patch stencil ABI
(`native/abi.h`) one-to-one:

- **`fp`** is a **fixed frame base** for the current activation. `fp[0..locals-1]` are the frame's
  local spill slots; `fp[-1]` holds the caller's return IP; negative offsets below `-1` belong to
  callers' frames. `fp` never moves during expression evaluation — only across calls and returns.
- **`r0..r7`** are 8 general-purpose word registers holding parameters, locals and loop-carried values.
- **`t0..t2`** are 3 evaluation-stack registers, addressed directly by static expression depth `0..2`
  (calls/FFI with more than 3 arguments spill overflow slots above `fp[locals]`).
- **`f0..f7`** are 8 XMM float registers (`r0..r4 → f0..f4`, `t0..t2 → f5..f7` for proven FLOATs).

### Why a stack

`lower.lua` schedules pure expression subtrees onto the 3-slot evaluation stack (`t0..t2`) before
allocating `r0..r7`. A single-use intermediate stays in `t0..t2` at zero register cost. For adjacent,
independent, pure expression subtrees, lowering evaluates the subtree that needs more stack space
first (Sethi–Ullman). This does not authorize reordering effects. A `perm` restores logical operand
order, so evaluating `b` first in `a - b` need not change the subtraction.

### Properties of the VM

- **Calling convention.** Arguments `0..7` arrive in `r0..r7` (excess arguments in `fp[8..]`). A
  `call` saves the caller's live banked registers into their own frame slots `fp[k]`, stores a
  return continuation IP at `fp[locals]`, advances `fp` by `locals + 1`, and dispatches. Return
  continuation IPs are versioned (`P.intern_ret`) on the caller's immutable saved-frame tags
  (`INT`/`FLOAT`/`GROW`/`TABLE`/`RAW`): the callee still sees an opaque negative int (preserving
  full caller/callee isolation), while `ret` dispatches straight into a post-call version that
  already knows the caller's saved tags. A `ret` leaves its result in `t0`, loads the return IP
  from `fp[-1]`, and dispatches to the caller's post-call stub (without moving `fp`); the post-call
  stub restores `fp` by `-(locals + 1)` and reloads the saved registers. A `tail` call reuses `fp`
  and `fp[-1]` directly with zero `fp` movement. When PE follows a static `call` and `ret`, it
  forwards every save to its reload and cancels the `fp` shifts completely.
- **Handler shape = stencil shape.** `vm.lua` writes every `INTERP` handler directly over `fp`,
  `r0..r7`, and `t0..t2` in HIR — no moving operand-stack pointer and no destination-guessing
  adapter in PE. When PE specializes `INTERP`, the residual HIR already names the exact registers
  and frame slots the stencils expect.
- **Checks.** An unresolved type test remains a real run-time operation. A proven kind can select a
  specialized stencil or remove a later check. A register name alone proves no kind.

### Function register allocation

`lower.lua` assigns each function one register bank (`r0..r7`), encoded on `frame` in the image:

- Parameters `0..min(nparams, 8)-1` are pinned to `r0..r7`; overflow parameters stay in `fp[8..]`.
- Non-parameter locals are prioritized by loop-nesting weight ($10^d$), with a bonus for
  loop-carried variables and de-weighting ($0.01\times$) for cold slow-path `if` arms (arms
  containing `halt`, `calli`, `alloc`, or `ralloc`) so slow-path temporaries do not steal hot
  inner-loop registers.
- Float-typed locals prefer `r0..r4` (which map to `f0..f4`); non-floats prefer `r5..r7` first so
  XMM-backed registers remain available for floats.
- `if`, `loop`, `block`, `call`, and `calli` are eval-stack barriers, so **`t0..t2` are guaranteed
  empty at every block and function boundary** — `r0..r7` / `f0..f7` form one uniform block
  parameter interface.

### Post-PE local/region register allocation (`regalloc.lua`)

After Futamura projection (`pe.lua` / `fusion.lua`), dead branches, guard temps, and virtualized
inlined callee frames leave unused hardware registers alongside frame-spilled locals (`S<k>`) and
PE temporaries (`tmp<k>`). Before stencil emission, `regalloc.run(body, exit_live)` runs a
standalone interference-based register allocator over the structured residual HIR:

- Values live at entry, live at external exits (shifted by `fp_delta`), or belonging to a caller
  frame across `bump fp, +dm` remain pinned.
- Dead-at-exit `S<k>` slots (including virtualized callee frames) and `tmp<k>` temporaries are
  colored onto non-interfering `f0..f7` (for proven `FLOAT`s) or `r0..r7` / `t0..t2` (for words,
  updating heap `alloc`/`ralloc` GC masks where live), spilling to `fp[max_frame + k]` only on
  overflow, and dropping trivial dead pure copies/constants.

At a version edge, live registers stay in their typed homes (`regs`), unbanked live locals stay in
`fp[k]`, and virtual objects place their live words in unused `r0..r7` registers.

### Memory: registers cache cells

PE distinguishes bindings it controls from observations that a store through an alias can invalidate.

- **Variables and stack cells** are logical bindings. A cell at a known offset from the entry
  `M` initially holds the value in its physical location. Assigning it changes the binding;
  it need not write that location yet. An entry constant describes the word already in its
  incoming register or memory cell. Learning its value does not erase its location. Materializing
  the same word there is a no-op; numerically equal but differently represented words still move.
- **Virtual objects** have words indexed by offset, including negative header offsets. An unwritten
  word holds INT zero. A reachable virtual word keeps its value alive just as a variable does.
- **A place is an observation of real memory** indexed by pointer identity and a constant offset or
  symbolic index. It does not keep a physical copy alive. A load can reuse the observation only
  while the value is available. A write invalidates potentially aliasing observations, then records
  what it stored.
- **Copies preserve identity.** After `y := x`, both names can refer to the same value without
  a machine move. Before overwriting its last physical copy, PE must preserve the value if a
  live use still needs it. A known constant can be reconstructed without a spill.
- **Registers cache cells.** A cached cell's memory word may be stale. At a boundary, satisfy
  the successor's layout before moving `M`. A dead cell imposes no write requirement.
- **Calls and returns.** If the return address is known, PE can follow the return directly.
  Otherwise the residual reads the address at run time and takes a dynamic exit.
- **Allocation is a store PE may never make.** Static PE leaves allocations in HIR. During VM
  specialization an allocation of known size can remain virtual. When a real pointer is needed,
  PE publishes the pointer for that identity on this path **before** initializing its words.
  Shared children and cycles therefore refer to one allocation per identity, not one per edge.
- **Fresh objects cross boundaries.** A live fresh object goes into the target's context: which cells
  hold it, its size, and each word as a constant, the value of a cell, another fresh object, or a
  register. Its words take word registers not occupied by the live block bank. An object
  whose words do not fit escapes, together with the objects it refers to and that refer to it.
- **A proof does not require a copy.** A fact can name the contents of a place such as
  `S-2>0` or `S-2>@S-1` when its base and index are live cells. On entry the word has an
  identity, not a location. A reload gives it a location and retains its proofs. A possibly
  aliasing store breaks the link between the place and that identity.
- **Aliasing.** Stack addresses never escape: nothing can take the address of a local, so a
  store through a pointer PE does not know never touches them. Places through pointers PE did not
  allocate may be the same word. A store through one forgets every place that might be its word: the
  same constant offset through another base, or offsets that are not both constants. The one
  exception is an index known not to be negative: it never reaches a header word, which has a
  negative offset. A shape, a length and a metatable are header words, so a store into an array
  element keeps them.
- **Room.** A unit checks its highest stack access or upward bump once. Growth can move the
  stack: all frame addresses are relative to the updated `fp`.

### Writing handlers

A feature expressed in existing HIR operations inherits their specialization rules. A new
primitive also needs concrete semantics, a partial binding and support for any residual form
that reaches the backend.

- **Checks.** An unknown `if` encountered while compiling a VM version ends that version.
  Its successors can rely on VM state and facts expressed over that state, not a private
  temporary from the preceding handler.
- **Promotion.** A table lookup needs a shape to choose a field offset. If PE knows the
  shape, the lookup can proceed immediately. Otherwise the version loads the shape and
  exits. The successor specializes the same lookup with that observation. A store that
  may change the shape invalidates it.
- **Hooks.** The library can expand an addition into a call to `@add`. This is an ordinary
  guest call. Its versions can participate in the same cycle as their caller.
- **Consumption.** Read the operands before overwriting the destination. A last use of `s`
  in `s = s + i` lets the result reuse its register, provided no other live binding needs
  the old word there. A call instead leaves its result on the stack for the return path.

## The backends: threaded interpreter and copy-and-patch

LassoJIT implements **copy-and-patch**. `native/generate.lua` describes C stencils,
`native/extract.lua` extracts compiled bytes and relocations, and `native/backend.lua` selects,
copies and patches them. The reference interpreter is in Lua. The threaded interpreter below
is a comparison design, not an alternative execution mode in this repository.

One residual statement need not produce one stencil. For example, floating arithmetic may
require conversions into float registers and a move back to a boxed word. Conversely, an
already satisfied move needs no instruction. A fixed object offset is a patched displacement,
not an index loaded from a literal cell. A FLOAT store can canonicalize and write the value
directly from its XMM register. An INT add or subtract by a constant can use an immediate
when PE has also proved the result fits.

A comparison followed by `if` can branch directly on the operands. For a test of the INT
or FLOAT tag the branch can inspect the encoded word itself. The backend uses the same
structured liveness analysis as lowering, counting the destination bank and virtual words
as implicit exit reads. It writes the Boolean or tag only on edges that still need it.

### The C shape of a handler

A stencil is compiled from a C function with the following calling convention (schematic):

```c
VM_CC uintptr_t handler(Val *fp, Val r0, ..., Val r7, Val t0, Val t1, Val t2,
                        double f0, ..., double f7)
{
    /* Read the selected operands, perform the operation and write its result. */
    /* A conditional transfer tail-calls TARGET on the taken path. */
    TAIL NEXT(ARGS);
}
```

- **The VM's registers are the C parameters.** Clang's `preserve_none` passes twelve integer
  arguments and eight doubles. `fp` is the HIR frame base. The arena header holds the run's
  `State *` for helpers and exits, then the current stack limit. The limit, literal pool and
  scratch cells have direct PC-relative relocations; none requires a load of `State *`.
- **All eight XMM lanes (`f0..f7`) are VM state.** An exit saves all eight XMM lanes with the
  eleven word registers. Float stencils (`fadd`, `boxedadd`, `fsqrt`/`fabs`/`ffloor`/`fceil`,
  `flt`, `branchflt`, `fieldf`, `putf`, …) accept XMM, literal, word register, or frame operands
  directly (`-fno-math-errno -msse4.1` for inline `sqrtsd`/`roundsd`), and `context.lua` assigns
  free `f0..f7` boundary homes to proven-`FLOAT` frame slots (`S<k>`) as well as `r0..r7`. Clang
  owns conversion temporaries, not the VM bank.
- **Frame-slot spills and GC safepoints.** Residual temporaries spill into frame slots
  `fp[max_frame + k]` (covered by `ensurefp`), so the global pool holds immutable literals and the
  FFI staging area only. Heap `alloc`/`ralloc` stencils bump-allocate on the fast path and pass
  `(extent << 11) | mask` to the Immix collector on the slow path; scope-stack `salloc`/`sralloc`
  bump-allocate on `S0`/`S1` with no GC safepoint.
- **Cold side-exits.** When a branch inside a fused region has one `straight` side-exit arm and
  one hot continuation arm, `native/backend.lua` pushes the side-exit into the `cold` half of the
  arena so the hot path falls straight through.
- Transfers to `NEXT` and `TARGET` use `musttail` with the same signature. An exit instead
  saves the VM state and returns an exit ID. The run loop resolves that ID, not a native return
  address on the guest stack.

### Threaded dispatch versus copy-and-patch

This table illustrates how a common handler body could support both approaches. The macro
names are schematic.

| Macro          | Threaded interpreter                                   | Copy-and-patch stencil                                  |
|----------------|--------------------------------------------------------|---------------------------------------------------------|
| operands (`A32`, `K64()`, …) | read from the instruction stream at `ip`  | **holes**: external symbols, patched with the operand   |
| `NEXT()`       | advance `ip`, tail-call the dispatcher (indirect jump through the next handler address in the stream) | tail-call the `NEXT` hole: the next stencil |
| `TARGET()`     | set `ip` to the branch target, tail-call the dispatcher | tail-call the `TARGET` hole                            |
| `BAIL()`       | set `ip` to the bail target, tail-call the dispatcher  | tail-call the `BAIL` hole                               |

### What must agree

The Lua semantics and native stencils are separate implementations. They must agree on
representation, arithmetic, object offsets and side effects. Sharing `hir.MEANING` between
the reference and PE does not enforce that agreement in C.

For example, `native/backend.lua` can select an integer comparison when both operands are
proven INT. Numeric equality with a FLOAT requires numeric comparison, not word identity.
The integer addition stencil must produce a FLOAT on overflow even though both inputs are
INT. `test.lua` compares native results against the reference and the arithmetic fixtures.

At build time the extractor can remove a trailing jump to `NEXT` when it can prove fallthrough
is equivalent. At run time a static exit initially jumps to a stub. Once the successor exists,
the backend can patch the jump or place the successor over a trailing jump. These are control
layout choices; neither changes the successor's entry contract.

## The partial evaluator

`PE` is the one partial evaluator over HIR: each node is run by its ordinary handler (the partial binding)
on known or unknown values. Known computation is evaluated; unknown computation is residualized once.
Each evaluation owns its value identities and immutable operation definitions. Branches share
those definitions, but fork their bindings, learned constants, heap, places and location maps.
An operation may have an identity before it has ever been computed. A definition alone does not
justify reusing a result: PE needs a known constant or a surviving physical copy.

- **Known control is followed**: an `if` on a known value runs one arm. An unknown `if` emits
  both specialized arms. Structured loops establish a head layout and emit their body once.
  Incremental VM specialization instead follows known branches from node to node.
- **Memory at a known address is a variable** (§ Memory): stores are recorded, loads forwarded,
  fresh objects followed until they escape.
- **Materialization satisfies a layout.** At a loop head, `continue`, `break`, residual `if` join
  or version exit, each required location must hold its live value. Emit only the missing moves.
  Schedule them in parallel: a move runs once nothing still reads its destination, and a cycle
  goes through a temp.
- **Compute directly into the destination's home.** Use the assigned architectural register,
  evaluation slot or frame cell. If overwriting the home would destroy a needed value,
  first spill it to a free cell bound to that value or, failing that, to a temporary.

### Worked example: learning a constant is not a write

Suppose a version enters with `r0 = INT 1` and frame slot `S0 = INT 7` (`fp[0]`).
The successor creates its own identities; it does not inherit the predecessor's ID numbers.

```text
logical binding      knowledge       physical copy
r0 → v1              v1 = INT 1      r0    holds v1
S0 → v2              v2 = INT 7      fp[0] holds v2
```

Reading `r0` can fold to `1`. That does not imply `fp[0]` or any other slot contains `1`.
Consider these independent continuations from the same entry:

| Continuation | Required residual work |
|---|---|
| Keep the same layout without changing either location | None. Both words are already in place. |
| Assign `S0 := 7` and keep the layout | None. The destination already holds exactly that word. |
| Assign `S0 := 7.0` and keep the layout | Write FLOAT 7.0 to `fp[0]`. Numeric equality is insufficient. |
| Copy `r0` into `S1` and leave with `S1` live | Write INT 1 to `fp[1]` unless separately proven present. Leave `fp[0]` alone. |
| Reuse `r0` for another result, then require the original layout | Restore INT 1 to `r0`. No spill of the old copy is needed. |

After a physical write, record what the destination now holds. A second request for that layout
then emits nothing. Conversely, forgetting a physical copy does not invalidate a proven constant.
This is why `context.enter` attaches constants to incoming identities and `pe.materialize` asks
`pe.holds` about the **destination**, not just whether the source is known.

### Knowledge is values

A tag, a comparison and a shape lookup all produce values. PE records facts about those
values on the current path. A later check can use the proof without executing the original
operation again.

- **An operation is recognized by its operands' values.** `tag(v3)`, `v5 < 2` and `v7 == 1` are
  keys. An operation PE has computed and still has somewhere is not recomputed: the same key gives
  the same value.
- **A condition teaches its arm.** A comparison is INT 1 or 0. For a general condition, truth
  does not imply 1 and falsity does not distinguish integer zero from floating zero. An equality
  `x == k` permits exact substitution when both are INTs, not merely numerically equal.
- **Kinds follow guest arithmetic.** Comparisons and remainder produce INT, division produces
  FLOAT. Integer addition, subtraction and multiplication can overflow to FLOAT. PE derives
  bounded intervals from definitions and proven comparisons on demand; only a proof that the
  result fits signed 32 bits guarantees INT.
- **Knowledge crosses boundaries as trees.** Express a proven result in terms of live target
  cells, named virtual words and constants. For example, if `v5` arrives in `S-3`, a proof
  `v5 < 2` can travel as `(S-3 < 2) = 1`. On entry rebuild the expression using the new identity
  of `S-3`. Do not export evaluation-local IDs. Omit unnameable facts and expressions with
  only constant leaves. Exporting a fact does not emit a store.
- **Kinds travel with operands.** A residual operation records what PE knows of its operands' kinds.
  When a residual is composed elsewhere (fusion), those inputs are taught again, so its proofs hold
  where the original environment is gone. The backend reads them to choose stencils.
- **Joins consider only edges that reach them.** A continuing arm does not inherit facts from a
  terminated sibling. Each `break` contributes to its target's after-state, even across nested
  scopes. A block's fallthrough also contributes; a loop backedge or `continue` goes to the head
  instead. PE reconciles differing live values on incoming edges before their terminators. Equal
  identities need a common readable copy that survives the moves. A disagreeing virtual graph
  must be materialized, not merged by dropping words. Only common proofs survive the join.

### Liveness is a fact of the context

Liveness answers **which values must survive**. The layout answers **where they must be**.
Neither tells us whether an instruction is necessary until we compare the required state with
the state already present.

- `lower.lua` computes liveness over structured statements to schedule expressions and mark
  last reads. `image.liveness` computes live locals at bytecode positions for version boundaries.
- Structured PE consumes `live` at a loop head and `after` at a join when provided. Without
  that information it treats assigned variables conservatively. A `break` uses the destination
  scope's after-state; a `cont` uses its head.
- At a version exit, keep the target frame's live locals and operands, and preserve caller cells
  and return addresses. Do not specialize a callee on arbitrary facts about the caller. A scratch
  temporary is not a target cell.

## Compiling the program

Compilation produces a bytecode image. Loading that image is a separate step.

```text
compile_program(P: HIR) =
    for each function f in P:
        r = PE(expand(f.body), static knowledge)
        code[f] = lower(r)          -- assign slots and schedule stack operations
    return encode(code, function metadata, symbols)
```

The image is the serialized program. Versions, contexts and native code are built at run time.
The image contains:

- a symbol pool, function names, parameter and local counts, and each function's code;
- one opcode byte per instruction, with flag bits for its variant (a variable's last read, a
  destination, a pop only a return reaches) and for the operand kinds known at compile time;
- varint operands (zigzag for signed immediates, 8 bytes for a float);
- **structure as markers**: `if` .. `else` .. `end`, `loop` .. `end`, `block` .. `end`, and `break`
  and `cont` carry a depth. There are no jump offsets and no CFG to recover.

An instruction's `ip` is its position in the image. Return addresses, version keys and the program's
liveness all use it. Loading decodes the image, derives each instruction's successors from the
nesting, and resolves function references to entry positions. `INTERP`'s dispatch then reads the
decoded instruction at a known `ip`, so PE folds it as before: the bytes are never on PE's path.

## Block versioning: getting a version

Versioning runs on HIR: on the blocks of `INTERP`, with the LIR code as known input and the VM state in
the context. A version is `PE` of one block of `INTERP` under its context.

```text
entry(node, c) -> Entry =
    if table[(node, c)] exists: return it
    if a previous context with the same skeleton yields a generalization g:
        if no physical moves are needed: reuse entry(node, g)
        otherwise generate the moves from c to g and exit to entry(node, g)
    record c under its skeleton
    (residual, exits, dm) = compile_version(node, c)
    v = Version { node = node, ctx = c, code = backend(residual), exits = exits, dm = dm }
    table[(node, c)] = stable entry for v in a fresh singleton component
    return table[(node, c)]

compile_version(node, c) =
    walk INTERP from `node` (`fusion.walk`) with the context known:
      - the dispatch reads the LIR code at a known `ip`: it folds to one handler;
      - `fp` is fixed within a frame (only shifted across calls/returns); banked locals name
        `r0..r7`, eval-stack slots name `t0..t2`, and spilled locals name `fp[k]`;
      - known control is followed, through as many VM instructions as it goes, calls and returns
        included when the return address was stored in the block;
    the version ends
      - at an `if` on an unknown value (e.g. a conditional jump on a computed value):
            leave; emit  if c then exit e1 else exit e2  with two static exits to the two arms,
            both use the same outgoing layout, each with the facts learned on its own edge;
      - at the dispatch point, when part of the context became unknown (e.g. `ip` after a return):
            leave; emit a dynamic exit that carries the unknown value;
      - at a promotion of a value not yet known as a fact:
            leave; emit a dynamic exit carrying the missing input; resume at this operation;
      - at the end of the program.
    leave = satisfy the target's live register homes (`regs`), keep unbanked live locals in `fp[k]`,
            and carry or escape fresh objects.
            Materialize only differences, then shift `fp` if needed. Express facts in target names.
    -> (the residual HIR, its exits, dm)
```

### Generalization

A block's **skeleton** includes the entry layout, facts by operation shape, aliases and
virtual roots, not the whole graph behind each root. The input of a dynamic exit is exact:
a return selects the IP, a promotion supplies the missing operand for the resuming operation.
The latter is consumed once. It does not make the source cell permanently green.
Other differences between visits generalize as follows:

- cell constants that differ are forgotten; the incoming words still occupy the target layout;
- varying virtual words use the same register layout as at an ordinary exit. A graph that
  changes structure or no longer fits escapes;
- places whose values differ are forgotten;
- known operations stay known. A generalized word keeps its tag.

A constant that changes from one visit to the next is usually a loop counter, and must be generalized,
or a loop would get a version per iteration. But an interpreter's program counter changes on every
visit too, and is exactly what an interpreter written in the language must be specialized on: then
its loop becomes the guest program, compiled. The context cannot tell the two apart, so the program
says which: `promote dst x` makes `dst` **green** (the word is PyPy's). A green cell's constant is in
the skeleton with its value, so versions that differ in it are never generalized into one, and the cell
stays green whatever it holds next; contexts carry the green cells. The values a green variable takes
must be bounded (program counters are): that is the writer's part. `lisp/interp.lisp` marks its `pc`
(`(promote! pc)`): its loop is then specialized away, the guest program compiled through it.

Forgetting a fact requires no executable code. Only a physical change, such as materializing
a virtual object, needs an **adapter**. It performs those moves and exits to the generalized
entry without executing the guest instruction.

A static exit starts at a stub. The first transfer resolves its target and can compile a missing
version. Once linked, execution can pass directly to that version without returning to Lua.

A dynamic exit is only taken where the live state is exactly VM state (the dispatch point, or a
promotion at the start of a handler): the VM state is the only thing that crosses a version boundary.

## Running: incremental strongly connected components

The vertices are **base versions**, identified by interpreter node and exact context. Only an
exit that actually runs adds an edge. A dynamic exit records a separate edge per observed value.
Changing an entry's executable does not create a vertex.

A trace is a cyclic strongly connected component (SCC): a maximal set of mutually reachable
vertices, including a singleton with a self-edge. Contracting the SCCs gives a DAG. For a new
edge A → B between components, merge precisely the components reachable from B that could
already reach A, if any. An edge within one component changes its internal control, not membership.

LassoJIT observes **one continuous execution per fresh graph**. This makes the general merge
rule particularly simple. The condensation of a walk is a path: leaving a component and later
returning to it makes every intervening component mutually reachable. Keep this path on a stack
with a position per component. A new vertex extends it; returning to an earlier component merges
the entire suffix. This proof would not apply to independent walks sharing a persistent graph.

```text
target = entry(INTERP head, initial context)
stack = [target.component]                       -- fusion enabled
repeat
    (exit, value) = execute target.code
    if halted: return value
    target, fresh = resolve(exit, value)         -- fresh means a new edge, not a new vertex
    if fresh:
        if target.component is absent from stack: push it
        else:
            C = contract suffix starting at target.component
            compile_region(C)                    -- fuse immediately on cycle discovery
    if exit has a patchable site: link site to target
```

Every closed cycle is fused immediately on discovery — there is no heat counter, no pending state
holding exits on stubs, and no magic threshold. PE neither counts arrivals nor inspects the version
graph.

## Fusing a region

Fusion uses the **exact same `INTERP` walker** (`fusion.walk`) as single-block versioning. Instead
of composing already-projected residuals and re-lowering them, each label re-specializes the
original `INTERP` HIR of the SCC's blocks directly in one PE pass:

```text
compile_region(C):
    labels = {m in C | internal incoming edge count(m) ≠ 1}
    if labels is empty (a pure cycle):
        labels = {member of C with minimum relative fp offset}
    for each label l:
        S = enter(l.ctx)
        walk original INTERP HIR from l.node in S:
          - at an exit to another label     -> leave(S, label.ctx); emit jump to label
          - at an exit to an inlined member -> keep walking that member's INTERP HIR in S
          - at a dynamic exit               -> emit equality chain over internal keys;
                                               each hit transfers or inlines; miss takes the
                                               original dynamic exit
          - at an exit leaving C            -> leave(S, exit.ctx); emit exit
        bodies[l] = S.out
    image = backend(bodies, transfers as local continuations)
    install image[l] at each label's stable entry
```

- **One PE pass over original HIR.** Because inlined members continue in the same PE state `S`,
  there are no intermediate boundary materializations, no intermediate frame spills, no residual
  composition, and no re-lowering pass. Facts, places and register homes flow straight across
  inlined edges.
- **Shallowest-frame entry on pure cycles.** When an SCC has `<= 1` label spanning a `call`/`ret`
  (and removing the shallowest member leaves the rest acyclic), picking the member with minimum
  relative `fp` offset enters the fused region in the caller's frame, so the callee's `call` and
  `ret` cancel completely inside the PE pass.
- **Single-label cycle unrolling (2×).** For small single-label loops (`#labels == 1`, `#members <= 16`,
  `fp.offset == 0`), `transfer_to` walks the label one more time in the warm PE state `S` before
  closing the backedge, letting PE forward cross-iteration loads, guards, and stores automatically.
- **Richer state can fold exits.** If `S` along an inlined path knows more than a member's
  standalone context, a previously unknown `if`, `promote` (`folded_promote`) or `dispatch`
  (`folded_dispatch`) folds statically and transfers along the SCC's observed edge (stopping at
  labels); any new downstream exit falls back to the same default exit builder as `compile_version`.
- **Entered from outside.** A label's stable entry gets the region's code. An inlined member keeps
  its own code for entries from outside the region; its exits lead back into the region through
  their links. External edges and unseen outcomes retain their original exits without replaying
  effects.

### Dynamic edges

The dispatch key is a return IP or a promoted integer, such as a table shape. For each observed
key whose destination is in the region, emit an equality test. A hit transfers to a label or
inlines the target's `INTERP` HIR directly. A miss takes the original dynamic exit, preserving its
identity so the run loop can resolve another outcome.

## Summary

```text
program : expand → static PE → lower (register bank + eval stack) → encode LIR
version : specialize INTERP under one entry context → residual HIR → backend
region  : re-specialize INTERP across SCC per label → residual HIR → backend
```
