# The QuartzVM JIT algorithm

Implementation-independent description. Where the code differs from this, the code is wrong.

## The big picture

The technique rests on **two IRs and a VM**:

- **HIR, the high-level IR**: close to the language being interpreted; structured control, the meaning
  of the program. Partial evaluation, versions, traces and fusion all happen on HIR.
- **LIR, the low-level IR**: the code of a registerized VM. It speaks the VM model — its registers, its
  cached state, its calling convention. **Lowering** emits HIR as LIR code; for a stack VM it chooses
  no registers at all.
- **The VM model is written in HIR**: its handlers are HIR programs taking the VM's registers as
  parameters. So the Futamura projection `PE(VM-in-HIR, LIR code)` turns LIR code back into
  HIR: the raw register operations, exposed as HIR. Each maps 1:1 to a backend handler.

```text
        ┌──────────────────────── fusion (version SCCs) ◄───────────────────────┐
        ▼                                                                        │
      HIR ──PE──▶ HIR ──lower──▶ LIR code ──PE(VM-in-HIR, ·)──▶ LIR ops as HIR ──▶ backend
```

**The separation of concerns is what makes it work.** HIR talks the language's concerns (values,
control, types); LIR talks the VM's concerns (where values live, how calls pass them). Neither leaks
into the other: HIR never names a register, and LIR never carries the language's meaning — that comes
back only through the VM written in HIR. (The code currently calls HIR `QIR`.)

This round trip is what block versioning and SCC fusion feed on. Each version's code is LIR ops
**as HIR**: already specialized, fully defunctionalized, with no calls left. When versions loop, fusion
takes exactly that HIR back up to the top, composes it and runs the same PE over it. No call in the input
means fusion is all the inlining there is; registers, spills and call moves decided by the low level are
plain HIR variables again, free to be simplified and projected anew.

## Interpretation and compilation as rewriting: the Futamura inversion

**HIR is the only IR.** There is no AST IR, no target IR, no hand-written pipeline of compiler
passes. Each domain — lexing, parsing, evaluation, placement, registerization — is encoded as
HIR data and implemented by a plain interpreter written in HIR. A compiler is obtained by
specializing those interpreters. That is the Futamura inversion of standard compiler architecture.

```text
standard compiler:
    source ─▶ lexer ─▶ parser ─▶ AST ─▶ IR passes ─▶ target IR ─▶ allocator ─▶ machine
    (many IRs, hand-written translations between them)

Futamura inversion:
    domain A values (encoded as HIR)
        ── interpreter A, written in HIR ──▶
    domain B values (encoded as HIR)
        ── interpreter B, written in HIR ──▶
    ...
        ── PE / LBBV / SCC fusion ──▶
    residual HIR ── backend ──▶ native
```

Every layer has the same shape: **IR in, IR out** through semantic rewrite rules.

```text
interpreter(state, program fragment)
    ── handler rewrite ──▶ next state, next HIR fragment

partial evaluator(state, HIR)
    ── known terms reduce; unknown terms stay residual ──▶ HIR
```

An interpreter is therefore an IR rewriter. Its handlers are HIR programs; handler application
substitutes the next layer's state variables and rewrites one fragment into the next. The concrete
and partial bindings are the same semantics: the concrete binding performs the rewrite on values,
while PE performs it on known/unknown values and emits residual HIR. A known input reduces through
any number of layers; an unknown input is residualized once. Loops and recursion in every layer
produce versions and SCC cycles in the same version graph.

**Registerization is an IR rewrite too.** There is no separate register-allocation pass. A handler
is written with the state variables of the next layer as its parameters:

```text
handler(ip, F, M, r0, ..., r8)
```

That parameter list *is* the placement: its registers are machine registers, and everything else
is memory the VM addresses through its pointers (`M`, the data stack; `F`, the return stack). Locals in a
handler become ordinary HIR variables. Lowering rewrites HIR into the placement domain;
`PE(INTERP, placement code)` specializes the placement interpreter away and rewrites its
stack-machine data back into direct operations (`r0 = r1 + r2`); the backend maps those parameter
positions to the ABI. LIR and Wordcode are data interpreted in HIR, not a second semantic IR.
Placement can be relifted and projected again because it remains HIR, not an irreversible
compiler decision.

**One HIR spans both semantic levels.** The same IR contains high-level structured control, calls,
tables, shapes and hooks, and primitive operations such as load, store, tag, arithmetic and
allocation. PE can reduce a high-level operation when its inputs are known or expose its primitive
operations when residualized; no IR switch is needed. HIR carries meaning; LIR is only placement
and calling convention written as data for an interpreter.

LBBV and SCC fusion are the same rewrite operation at different granularities: specialize a block
under a context, or compose a cycle of residual blocks into one body and specialize it again, with
continuations only where control joins and preserved side exits. The fused region is again HIR and goes through the same tower. There is
one IR, one partial evaluator, and one semantic rewrite relation from source domains to native code.
## Data

```text
VM        : a registerized VM (see below); its code is the LIR
INTERP    : the VM's interpreter, a HIR program whose handlers take the VM's registers as parameters
            and whose dispatch reads the LIR code (a known constant) at `ip`

Cell      = a word of memory at a place: a base plus an offset. The base is the block's F or M, a
            fresh object, or any value PE has (a pointer); the offset is a constant or a value (an
            index). Stack cells are named by offset (`S-1` = M-1, `R-1` = F-1 on the return stack).
Value     = what PE has for a variable or a cell: a constant, an address (base + offset), or an
            unknown value with an identity. Locations hold values; several may hold the same one.
Context   = what is known at the entry of a block:
            `ip`; the depth of the running function's frame on the data stack; the cache: the number
            `t` of top stack cells in registers, always in the same ring (S-1 .. S-t in r(t-1) .. r0);
            what is known of the cells' values: operations on them whose value is a constant
            (`tag(S-3) = int`, `S-3 < 2` is true), which cells hold the same value, the words known
            through the pointers they hold; and the fresh objects they hold, with their words. Kept for
            the running frame's cells only, never a caller's, so that a function's versions do not
            depend on where it is called from and the context stays bounded.
Version   = { node: a HIR block of INTERP, ctx: Context, low: HIR, exits: [Exit] }
Entry     = { version: Version, component: SCC, code: executable }
Exit      = static:  { target: node, ctx: Context, link: Entry | none }
          | dynamic: { target: node, known part of the context, links: value -> Entry }
Edge      = (source Entry, exit, observed value if dynamic, destination Entry)
SCC       = { members: set of Entries, code: shared image with one entry per member }
table     : (node, Context) -> Entry                     -- stable identity, not a code address
stack     : active path of components in the condensation DAG
```

## HIR

HIR is the one IR of the technique: programs are compiled to it, partial evaluation runs on it, versions
and traces are made of it, and the VM's handlers are written in it. Only the VM model you project
through is backend-dependent (next section); HIR is not.

**Any IR with a structured CFG can be the HIR.** The technique needs exactly two properties:

- **Structured control flow** (`if`, `loop`, `block` with `break`/`continue`, returns): the CFG is the
  structure, so there is no CFG recovery, versions are its blocks, and joins and loops are explicit for
  PE.
- **One meaning per operation**, written once against a binding: the concrete binding is the
  interpreter, the partial binding is PE, the same bodies serve both.

**HIR should be as close as possible to the language's own semantics.** The closer it is, the more PE
knows, and the less a translation step can lose or invent. At the limit the language is its own HIR:
a Lisp's forms are already a structured CFG with one meaning per form, so there is no separate IR to
design. What remains in every case is lowering — scheduling the HIR onto the VM's LIR (its stack, its
registers, its calling convention).

QuartzVM's HIR is QIR, described after this section. The proof of concept, lassojit (this
repository), uses a minimal HIR of its own, described next. Its fusion path uses the same lowering and VM
projection before native copy-and-patch.

### lassojit's HIR: minimal, with a library on top

The HIR has to be flexible enough to write a VM's handlers (arithmetic, loads, stores) and the
language's high-level operations in the same terms. Two properties make that work: **structured control
flow**, and **value types that map to the low-level representation**, so a handler written in HIR has
the same shape as the C handler that copy-and-patch stamps out.

So the IR itself is small, and everything high-level is *library code*: HIR written once over the
primitives (`expand.lua`), expanded before anything else sees the program. The reference, PE, lowering
and the VM all run the same expansion, so there is one definition of each operation and nothing to keep
in step.

| Statement | Meaning |
|-----------|---------|
| `const dst c`, `mov dst x` | a literal; a copy |
| `bin p dst a b` | a primitive of `alu.lua` (`add sub mul div mod`, comparisons, …) |
| `tag dst x` | the kind of a value (int, float, array, table) |
| `alloc dst n` | a fresh object of `n` payload words |
| `load dst x off`, `store x off v` | read and write a word of an object; header words (`TAG`, `SHAPE`, `META`, `LEN`) sit at negative offsets |
| `promote dst x off` | a `load` that also makes the loaded word *known* for what follows: PE ends the version with a dynamic exit carrying the word, and the next version starts knowing it |
| `kget dst name i [j]` | a read of a constant shape table (`slots`, `count`, `successor`); folded when the shape is known |
| `fref dst f` | a function as a value |
| `call dst f args`, `calli dst f args`, `tail f args` | a call by name; a call through a variable; a tail call |
| `if`, `loop`, `block`, `break`, `cont`, `ret`, `halt` | structured control; `halt` ends the program with a guest error code |

The library on top:

- **Arrays** `anew alen aget aset`: a type check (else `halt ERR_TYPE`), a bounds check (else
  `halt ERR_BOUNDS`), then plain loads and stores.
- **Tables** `tnew tmeta tsetmeta tget tset`: a table's shape is `promote`d, so a field's slot is a
  constant after one `kget`; adding a field stores the value and moves the table to the successor shape.
- **`+` on a table** calls the `@add` hook of its metatable: promote the metatable's shape, find the
  hook's slot, `load` the function, `calli` it with both operands. Other operands go to the primitive.
- **`%`** checks that both operands are ints (`ERR_TYPE`) and that the divisor is not zero (`ERR_ZERO`).

Numbers are defined by `alu.lua`, not by the host language: an int is a 32-bit signed integer, and
`+ - *` on two ints give the exact result, as a float when it is not an int; a float is an IEEE double;
mixed arithmetic converts the int; `/` always gives a float; `%` is floored and for ints only. The
native words are NaN-boxed: a double is its own bits (NaNs made one), an int and a pointer sit in the
payload of NaNs no double is. Nothing numeric is boxed.

### QuartzVM's HIR (QIR)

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

The JIT relies on **a registerized VM: a VM with some of its state held in registers**. It has two
stacks, as in Forth: **a data stack whose top is cached in registers** holds every value (a
function's frame is its segment of it: its locals, the arguments first, then its operands), and **a
return stack** holds only return addresses; objects are on the heap. All of it is memory, and PE knows
memory (§ Memory). The stack is not an arbitrary choice: it is what makes the technique work.

### Why a stack

The stack turns **register allocation** (hard) into **stack scheduling** (easy).

- On a register VM, lowering must choose a register for every value: graph colouring, spill
  heuristics, copy coalescing. That is a hard problem, and a separate pass that PE cannot see into.
- On a stack VM, lowering chooses no location at all. The only decision left is the **order of
  evaluation**, and for expression trees that is solved optimally: the Ershov number of a node is
  the stack depth its evaluation needs, and evaluating the operand with the larger number first
  (Sethi–Ullman) never needs more.
- `M` is known to PE as an offset from the block's entry, so every push and pop names a known cell,
  and a cell is a variable to PE. Each stack cell has a home register in a **ring** that turns with
  `M`: counted from the block's entry, `S<j>` lives in `r((j + t) mod N)`. A push writes the next
  register and a pop leaves it; neither moves a value. The schedule decides which values live, and
  for how long: that is the allocation. The context says which top cells are cached in registers;
  the runtime `M` only moves at the end of a block.
- An instruction writes its result where it goes. When lowering sends a value to a variable, the
  instruction carries that **destination** and computes into its home; otherwise the result goes on
  the stack.
- Operand order is free. A `swap` is a renaming of registers inside `INTERP`; PE follows it in its
  environment and emits nothing for it.
- A value used more than once, or live across statements, goes into a variable: a local, a cell of
  the frame below the operands; what remains between those variables is a tree again. The ring caches
  the top cells whatever they hold, so the locals nearest the top are in registers and the deepest
  in memory: allocation is the stack's order, and pushing too deep spills.

So a small register bank is enough: the stack schedule decides which values are in registers, and
memory takes the rest.

### Properties of the VM

- The VM provides the **calling convention**.
- **Registerization is not a phase: it is the VM projection.** The VM is expressed over its handlers'
  parameters as registers. Lowering only emits LIR code; projecting the VM on it,
  `PE(VM-in-HIR, LIR code)`, runs the handlers on their register parameters, so what comes out is
  register operations. The registers are allocated because the VM is written that way.
- **The LIR may leave locations implicit.** A stack VM's ISA names no register: operands are on the
  stack, and lowering to it needs no allocation. The VM's cache state (which cells are in which
  registers) is the allocation, and the projection applies it.
- **The handler shape must match the machine.** The VM's registers are its handlers' parameters, so a
  handler takes at most as many register parameters as the machine has registers: then the handler
  calling convention (§ backends) keeps every one of them in a machine register.
- **State beyond the machine's registers is memory.** The registers are the handlers' parameters;
  the rest of the state is addressed from them (`F`, `M`). Inside a version or a trace, a cell is an
  ordinary variable for PE; it is read from memory when nothing has written it, and written back
  only when a boundary needs it there.

**The VM can be fully statically typed.** There are no types in the technique: a type check is an
`if` in a handler, and PE handles `if`s. What an arm learns (`tag(x) == int` is true, `i < n` is true,
the shape of `t` is `S`) is knowledge like any other (§ Knowledge is values); it goes into the context
of the versions it leads to, and later tests on the same value fold. Everything that reaches the low
level has its checks resolved, so the VM model needs no dynamic typing: typed handlers on typed
registers, no tag test inside a handler.

**The cache in the context.** The VM state can be part of a version's context. For a stack VM:
the context says how many top cells of the stack are cached in registers (the cache state). Within a
version, `M` is known as an offset from its entry, so each push and pop names a known cell, and the
ring turns with it. At its end the cache state of the next version is whatever top cells are not in
memory, up to the number of registers, and the exit **turns the ring back**: the cached cells move to
the ring every context uses, S-1 .. S-t in r(t-1) .. r0 (where a call's arguments arrive). A context
never depends on how deep the stack is: recursion reaches the same versions at every depth. The runtime
`M` moves once per version boundary, not once per push.

`PE(INTERP, w)` then gives those placements their meaning and reshuffles them: VM registers become
variables again, and only the placement that still matters survives.

### Memory: registers cache cells

The data stack, the return stack and fresh heap objects are memory, and PE knows memory:

- **A cell at a known address is a variable.** Its address is a base PE knows plus a known offset:
  `F` and `M` at the block's entry, or an object allocated in the block. A store records the value
  in PE's environment and emits nothing; a load returns the recorded value. A cell nothing has
  written in the block is read from memory, as an operand. The same environment, the same
  materialization: there is one rule for variables, stack cells, locals and object fields.
- **A word through any pointer is a place.** A load through a value PE has (a pointer it read, a
  table it was given) at a constant offset, or at an index PE has a value for, names the place
  `base:offset`; the place then holds the loaded value, and the next load of it is that value. A
  store through such a pointer is emitted and recorded at its place.
- **Values have an identity.** A variable or cell holds a constant, an address, or an unknown value
  with an identity; several locations may hold the same value. A move copies the identity and emits
  nothing. A location is overwritten only once no one still needs the value it holds, or once that
  value is somewhere else too.
- **Registers cache cells.** At a boundary, each live cell goes where the target expects it: the
  cells the target's cache names into their registers, the other live cells to memory, then `F` and
  `M` move to where the target counts its cells from. Dead cells (popped stack cells, locals dead at
  the target's `ip`, frames of returned calls) are never written. A cell holding a fresh object ends
  the cache: the object stays fresh, and the cells below it go to memory.
- **A call is a new frame.** The arguments on top of the stack are the callee's first locals; it
  pushes its return address on the return stack. A return leaves the result at the base of the frame
  and pops the address. Within a version or a trace, a known
  call and its return resolve through those cells: the callee is followed and the return address is
  forwarded. Only a return whose call is in another unit reads the address at run time (a dynamic
  exit). Caller and callee share the data stack: arguments and results stay on it.
- **Allocation is a store PE may never make.** An allocation of known size is an object PE follows:
  its words are cells. It is allocated only when it escapes: when something PE does not follow needs
  it (a residual operation, a store into memory PE does not follow). Then it is allocated with the
  words PE knows of it, and every reference to it becomes the real object.
- **Fresh objects cross boundaries.** A live fresh object goes into the target's context: which cells
  hold it, its size, and each word as a constant, the value of a cell, another fresh object, or a
  register. Its words take the registers the cache leaves free, keeping one for a result. An object
  whose words do not fit escapes, together with the objects it refers to and that refer to it.
- **Aliasing.** Stack addresses never escape: nothing can take the address of a local, so a
  store through a pointer PE does not know never touches them. Places through pointers PE did not
  allocate may be the same word. A store through one forgets every place that might be its word: the
  same constant offset through another base, or offsets that are not both constants. The one
  exception is an index known not to be negative: it never reaches a header word, which has a
  negative offset. A shape, a length and a metatable are header words, so a store into an array
  element keeps them.
- **Room.** A unit that reaches or moves past the top of a stack first makes sure the room exists; the
  stacks grow by moving, and every address is relative to `F` or `M`.

### Writing handlers: every feature is a handler

Any language feature — polymorphic operators, tables and their shapes, metatables and hooks, bounds
and kind checks — is provided by writing its handler in HIR. Nothing else is needed: versioning,
traces, guards and fusion apply to it unchanged, so everything the handler does is JIT-compiled.

- **Checks are `if`s on VM state.** A handler checks a value where it lives (a stack register, a local),
  before consuming it. An `if` on an unknown value ends a version, and **only VM state
  crosses a version boundary**: a value a handler needs to test must be VM state when it is tested (e.g.
  a metatable is pushed on the stack, then checked).
- **Promotion.** A handler can promote a run-time value into the context: the version ends with a
  dynamic exit carrying the value, and the next version knows it as a fact — exactly as `ip` becomes
  context after a return. A table access promotes the table's shape; with the shape known, the slot of
  a field is a constant and the access is a fixed load. Dynamic transitions test promoted
  facts like any other.
- **Heap facts and writes.** A fact about a heap object (its shape) is a place: the shape word through
  the object's value. A write that might be that word drops it (§ Memory); the written object itself
  keeps an exact fact when the change is deterministic (shape transitions are).
- **Hooks are calls.** An operator handler that finds a hook (`@add` in the operand's metatable) calls
  it with an ordinary VM call. Hook versions belong to the same graph as their callers and can
  be members of the same strongly connected component.
- **Handlers consume, then produce.** An operation reads its operands where they are, computes its
  result into the instruction's destination (or into its first operand's stack position), and pops
  them. The operands' values end with the operation, so the result may take an operand's register:
  `s = s + i` updates `s`'s register in place.
- **A call's result comes back on the stack.** An `add` whose result goes to a variable may call its
  hook instead. The hook returns its result on the stack, to the instruction after the `add`, which
  pops it into the variable. Only a return reaches that instruction.

## The backends: threaded interpreter and copy-and-patch

What `PE(INTERP, w)` leaves behind is **just HIR**: the operations the VM handlers are written in,
now on the VM's registers (`r2 = r0 + r1`), because PE ran through the handlers that contain that
code. These LIR ops as HIR **translate 1:1 to backend handlers**. There are two backends
that run them, and **copy-and-patch is just the template JIT of the threaded interpreter**: both are
compiled from the **same C handler body** per operation. Only the meaning of a handful of macros
changes.

### The C shape of a handler

Every handler, in every backend, is a C function with the same signature and the same convention:

```c
VM_CC uintptr_t handler(State *S, Val *F, Val *M, Val r0, ..., Val r8,  /* the VM's registers  */
                        double f0, ..., double f7)
{
    $D = $A + $B;                                       /* the body: operates on the parameters */
    if (overflow) TARGET();                             /* side exit                            */
    NEXT();                                             /* continue to the next handler         */
}
```

- **The VM's registers are the C parameters**: the runtime state `S`, the return stack `F`, the top
  of the data stack `M`, and the registers `r0 .. r(n-1)`. `$D`, `$A`, `$B` are substituted per variant
  with a register, a return stack cell (`F`-relative), a data stack cell (`M`-relative) or a global
  cell (`S`-relative), so one template expands into one function per operand combination.
- **The parameter list is what the calling convention keeps in registers.** On x86-64 System V that
  is six integer arguments: `S, F, M, r0 .. r2`. Clang's `preserve_none` passes twelve and saves none,
  so lassojit's handlers take `S, F, M, r0 .. r8`, and the float registers `f0 .. f7` (unboxed doubles
  in `xmm0-7`). Only the register count of the VM and the signature depend on it; since the stack
  schedule decides which values are in registers (§ Why a stack), a small bank costs little.
- **`musttail`**: every transfer (`NEXT`, `TARGET`, `BAIL`) is a guaranteed tail call with the same
  parameter list. Control passes from handler to handler without growing the stack, and the register
  state is simply the argument list carried along.
- Leaving the register world (a runtime call, a C helper) goes through an explicit spill/reload of the
  register parameters; coming back re-establishes them.

### Two instantiations of the same body

| Macro          | Threaded interpreter                                   | Copy-and-patch stencil                                  |
|----------------|--------------------------------------------------------|---------------------------------------------------------|
| operands (`A32`, `K64()`, …) | read from the instruction stream at `ip`  | **holes**: external symbols, patched with the operand   |
| `NEXT()`       | advance `ip`, tail-call the dispatcher (indirect jump through the next handler address in the stream) | tail-call the `NEXT` hole: the next stencil |
| `TARGET()`     | set `ip` to the branch target, tail-call the dispatcher | tail-call the `TARGET` hole                            |
| `BAIL()`       | set `ip` to the bail target, tail-call the dispatcher  | tail-call the `BAIL` hole                               |

- **Threaded interpreter**: direct-threaded over the stream of LIR ops as HIR. Each instruction holds its
  handler address and operands; the dispatcher is a single indirect jump. The interpreter carries `ip`
  as one of its register parameters, so one VM register (`r7`) lives in memory instead.
- The registerized VM's own handlers are built the same way: each VM instruction handler is a
  composition of these handler bodies, with their holes bound to the instruction's operands.
- **Copy-and-patch**: each stencil is the same handler compiled once with holes for operands and
  continuations; its machine code is extracted, copied into place, and the holes patched.
- **Fallthrough**: the common path of every stencil falls through into the next one: no jump and no
  dispatch between operations. The compiler reaches a continuation through a trampoline (`jcc L;
  jmp TARGET; L:`, or a jump to a trailing `jmp NEXT`). The extractor knows instruction boundaries;
  holes still come only from relocations. It points branches to a trampoline straight at its
  continuation, **inverts** `jcc L; jmp K; L:` into `j!cc K`, drops unreachable bytes and re-encodes
  branches, so the stencil ends with `jmp NEXT`, which it **strips**.
- **Facts choose stencils**: the library tests the kinds of every primitive's operands, and PE knows
  them in each arm, so every stencil is monomorphic: int arithmetic (32-bit, a double on overflow),
  float arithmetic on float registers, a branch on a proven int. There is no generic stencil.

So the interpreter and the JIT are the same machine: the JIT is the interpreter with dispatch removed
and operands baked in. Code that runs threaded can be copied and patched, and vice versa.

### One semantic description, three products

Each LIR op is described **once**. From that single description we generate:

```text
                      semantic description of an operation
                   ╱               │                  ╲
        HIR handler          C handler body         C handler body
   (INTERP, for PE)     → threaded interpreter    → copy-and-patch stencil
```

So the HIR interpreter that PE specializes, the threaded interpreter and the copy-and-patch backend
cannot disagree: they are three outputs of the same source.

### Why they must match

**The HIR implementation of the VM handlers must match these C handlers exactly**:

- The handlers `INTERP` is made of, written in HIR, and the C handlers are the same operations with
  the same meaning. What PE leaves behind is expressed in exactly the HIR operations the backends
  have handlers for.
- Both use the VM's registers as parameters, so the placement produced by the projection is the
  placement the machine code uses.
- If the two disagree, PE reasons about one machine and the backends run another.

## The partial evaluator

`PE` is the one partial evaluator over HIR: each node is run by its ordinary handler (the partial binding)
on known or unknown values. Known computation is evaluated; unknown computation is residualized once.
It has no budget and never looks for cycles.

- **Known control is followed**: an `if` on a known value runs one arm; a loop whose control is known
  keeps running.
- **Unknown control is residualized**: an `if` on an unknown value is emitted with both arms partially
  evaluated; a loop with unknown control is emitted once, its body partially evaluated once.
- **Memory at a known address is a variable** (§ Memory): stores are recorded, loads forwarded,
  fresh objects followed until they escape.
- A value known to PE lives only in PE's environment until something needs it in a variable. It is
  **materialized** — written into its own variable, cell or register — only where control merges or
  leaves: at the head of a residual loop, at its `continue`, at a `break`, at the join of a residual
  `if`, at an exit. Materialization is a parallel move. A location that already holds the value is
  left alone. A move runs once nothing still reads its destination, and a cycle goes through a temp.
- **A computed value is born in its destination's home**: a stack cell's register in the ring, the
  register a block caches a cell in, else the cell itself. The operands that end with the operation
  do not hold their locations. Before a location is overwritten, a value only it holds and that is
  still needed moves out first: to the memory of a cell that refers to it (a spill), else to a temp.

### Knowledge is values

PE has no separate type, range or shape analysis. What it knows is values, and every check is an
`if`.

- **An operation is recognized by its operands' values.** `tag(v3)`, `v5 < 2` and `v7 == 1` are
  keys. An operation PE has computed and still has somewhere is not recomputed: the same key gives
  the same value.
- **A condition's value is what an arm learns.** In the then-arm of `if c`, `c` is 1 when it is a
  comparison and nonzero otherwise; in the else-arm it is 0. When `c` is `x == k`, the then-arm also
  learns that `x` is `k`. A later test of the same operation, or of an operation that reduces to it,
  folds. A type check is `tag(x) == int`, a bounds check is `i < n`, a shape check is
  `shape(t) == S`: they are the same mechanism.
- **The partial semantics of a primitive gives its result's kind.** A comparison is an integer;
  `int + int` is an integer; `number ∘ number` is a number. So a test on that kind is known.
- **Knowledge crosses boundaries as trees.** At an exit, each known operation whose value is a
  constant is written over the target's cells (`(lt L0 2) = 1`, `(tag L0) = int`). On entry, the
  same trees over the cells' new values give the same keys their constants. Operations on constants
  alone are dropped: they evaluate.
- **Kinds travel with operands.** A residual operation records what PE knows of its operands' kinds.
  When a residual is composed elsewhere (fusion), those inputs are taught again, so its proofs hold
  where the original environment is gone. The backend reads them to choose stencils.
- At the join of a residual `if`, what both arms know stays known.

### Liveness is a fact of the context

What must be materialized at those points is what is **live** there, and liveness is not computed by a
dataflow pass: it is known from the context.

- The live state at a version's entry is fixed by its context: the cells its cache puts in
  registers, its frame's operands and the locals live at its `ip` (from the program's liveness), the
  callers' cells and return addresses, and the facts. Temporaries never cross a version boundary.
- Every residual `loop` carries `live` (live at its head) and `after` (live after it); every residual
  `if` carries `after` (live after its join). In a version, the `if` that ends it has an exit in both
  arms, so its `after` is empty. Each region edge carries the destination's live state, including
  edges that will become direct jumps within the native image.
- PE materializes only the live slots. Without such knowledge (compile-time PE of source code), every
  assigned variable is taken as live.
- Lowering is the one place that computes liveness over the structure: it needs to know that a value
  is dead after its single read to keep it on the stack, and it marks a variable's last read, so the
  value leaves with the stack cell and its register is free again.

## Compiling the program

At load, the program goes down the tower once:

```text
compile_program(P: HIR) =
    r = PE(P, static knowledge)     -- compile-time PE: the whole program at once
    w = lower(r)                    -- HIR -> LIR code, following the VM's calling convention;
                                    -- no register is chosen here: the projection of the VM does that
    return encode(w)                -- the program image
```

**The image is the only artifact.** Versions, contexts, traces and native code are all derived at run
time from the image and `INTERP`. The image is the LIR as compact bytecode:

- a symbol pool, the function names, then each function's code;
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
    (low, exits) = compile_version(node, c)
    v = Version { node = node, ctx = c, low = low, code = backend(low), exits = exits }
    table[(node, c)] = stable entry for v in a fresh singleton component
    return table[(node, c)]

compile_version(node, c) =
    PE INTERP from `node` with the context known:
      - the dispatch reads the LIR code at a known `ip`: it folds to one handler;
      - `F` and `M` are known offsets from the block's entry: every push, pop and local names a cell;
      - known control is followed, through as many VM instructions as it goes, calls and returns
        included when the return address was stored in the block;
    the version ends
      - at an `if` on an unknown value (e.g. a conditional jump on a computed value):
            leave; emit  if c then exit e1 else exit e2  with two static exits to the two arms,
            each with the current context;
      - at the dispatch point, when part of the context became unknown (e.g. `ip` after a return):
            leave; emit a dynamic exit that carries the unknown value;
      - at a promotion of a value not yet known as a fact:
            leave; emit a dynamic exit that carries the value; the next version has it as a fact;
      - at the end of the program.
    leave = the top stack cells not in memory (up to the number of registers) stay cached, moved
            into the ring every context uses (S-1 .. S-t in r(t-1) .. r0); every other live cell is
            written to memory; live fresh objects are carried or escape; F and M move. What the
            target knows is written over its cells.
    -> (the residual HIR, its exits)
```

### Generalization

Versions of a block are compared by their **skeleton**: the context without the values of its
constants. If a block is reached under a context whose skeleton matches an earlier version's, and
only constants differ, the constants are not a property of the block. They are generalized:

- fresh-object words whose constants differ become registers. When no register is left, their
  object escapes;
- places whose values differ are forgotten;
- known operations stay known. A generalized word keeps its tag.

The block gets one version under the generalized context, and the new arrival gets an **adapter**:
a version that puts its state where the generalized context has it. Knowledge (the values of known
operations, which is where staging is decided) is part of the skeleton and never generalized.

At a CFG boundary, each outgoing `if` arm is lazily resolved: if its successor is already
compiled, the arm is a direct edge; otherwise it is a stub edge that compiles that block when
taken. Fact guards are just those `if`s and have the same compiled edge and compile-stub edge.

A dynamic exit is only taken where the live state is exactly VM state (the dispatch point, or a
promotion at the start of a handler): the VM state is the only thing that crosses a version boundary.

## Running: incremental strongly connected components

The vertices are **base versions**, identified by interpreter node and exact context. Only an
exit that actually runs adds an edge. A dynamic exit records a separate edge per observed value.
Changing an entry's executable does not create a vertex. Versioning is still the peel.

A trace is a cyclic strongly connected component (SCC): a maximal set of mutually reachable
vertices, including a singleton with a self-edge. Contracting the SCCs gives a DAG. For a new
edge A → B between components, merge precisely the components reachable from B that could
already reach A, if any. An edge within one component changes its internal control, not membership.

The PoC observes **one continuous execution per fresh graph**. This makes the general merge
rule particularly simple. The condensation of a walk is a path: leaving a component and later
returning to it makes every intervening component mutually reachable. Keep this path on a stack
with a position per component. A new vertex extends it; returning to an earlier component merges
the entire suffix. This proof would not apply to independent walks sharing a persistent graph.

```text
target = entry(INTERP head, initial context)
stack = [target.component]
repeat
    (exit, value) = execute target.code
    if halted: return value
    target, fresh = resolve(exit, value)         -- link to the exact destination entry
    if fresh:
        if target.component is absent from stack: push it
        else:
            C = contract suffix starting at target.component  -- possibly only the top
            compile_region(C)
```

The source of a side exit can be any member of the running component, not necessarily its
entry point. Preserve the original exit identity. An already observed edge never triggers
compilation. The PE does not discover cycles, count visits or inspect the graph.

## Fusing a region

A region is composed into as few units as control allows, and each unit is partially evaluated once,
as a whole: a cycle of versions becomes one body, the way a trace is one body.

```text
compile_region(C):
    labels = the members where control joins: those with more than one edge into them from C,
             and C's first member (every cycle in C goes through a label)
    for each label l:
        body = l.low, its exits rewritten against C:
                 an exit to a label           -> a transfer to its label
                 an exit to any other member  -> that member's low, inlined, its exits rewritten
                                                 the same way
                 a dynamic exit               -> a chain of equality tests (below), each leaf one
                                                 of the above
                 any other exit               -> kept
        low[l] = PE(body, l.ctx) -> lower -> PE(INTERP, ·)
    image = backend(low, transfers as local continuations)
    install image[l] at each label's stable entry
```

- **One PE over the composed body.** Every version boundary inside it is gone: a value stays in PE's
  environment from one member to the next, a test on a kind or a shape is a branch inside one unit,
  constants stay constants, and nothing is materialized except where control joins or leaves.
- **Each member contributes its original residual HIR once**, never an earlier fused image: a member
  with one edge into it is inlined at that edge, a member where control joins keeps its label. A label
  is a backend continuation, not a new unstructured HIR operation; it is entered with its own context
  (there is no single head context for a multi-entry SCC).
- **Inlined residuals are renamed.** A residual names its cells from its own entry (`S-3` is `M - 3`
  there); inlined after the `bump`s that move `M` and `F` on the way to it, its cells are named from
  the label's entry, and PE follows `M` and `F` through the bumps as everywhere.
- **Entered from outside.** A label's stable entry gets the region's code. An inlined member keeps its
  own code for entries from outside the region (a cycle is entered at its head, a label); its exits
  lead back into the region through their links.
- External edges and unseen outcomes retain their original exits; execution resumes there without
  replaying effects. Compiling a region neither copies unrelated versions nor needs a global version
  dispatcher.

**Placement is decided once**, by the PE that produces register code. A version's exits leave the
target's cache in registers, as its context says; the first PE makes that explicit for the exits that
remain: each one's target state is taken as it arrives and left in memory. The composed residual is
lowered as a program and projected through `INTERP`. Its operand stack lies on the same data stack,
above the stack cells the residual names itself. That last PE places: locals are stack cells, and the
ring keeps the ones nearest the top in registers. Transfers to labels move values to the label's
cache.

### Dynamic edges

For a given exit the known context is fixed. The remaining key is a return IP or promoted
value. Inside a fused region the exit becomes a chain of **exact equality** tests, one per
observed internal key: `if value == k then <transfer to k's member> else <next test>`. On each
test's arm PE knows the value is that key, so the member is entered with it as a fact. A miss
goes to the original dynamic exit. Leaves reference shared version labels, not copies of
target bodies. A dynamic exit sees few values (a few return sites, a few shapes), where a
chain of k tests is as fast as any tree and simpler.

SCCs share bodies across overlapping cycles; an exit's chain shares its targets' bodies. For
a fixed finite observed graph the installed representation grows with vertices and edges,
not visits or recursion depth. This is not a bound on how many contexts a program can create,
nor on cumulative compilation work as the graph grows.

## Summary

```text
program : PE(program, static) -> lower                              -> LIR code
version : PE(INTERP block, ctx)                                     -> LIR ops as HIR -> backend
region  : PE(each label's composed body, its context) -> lower -> PE(INTERP, ·)
                                                                    -> LIR ops as HIR -> backend
```
