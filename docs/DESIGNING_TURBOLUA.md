# Designing and writing TurboLua

**A guide to designing and writing programs in TurboLua (`.tul`) on TealJIT**, ported from Mua's
design philosophy and sharpened by static Teal types, compile-time macros, `defer`/`<close>`,
S0/S1 zero-GC, and partial evaluation (`pe.lua`).

If a spelling looks unfamiliar, [Reading TurboLua](READING_TURBOLUA.md) undoes one example step
by step. For the compact rule list, see [SUGAR.md](SUGAR.md).

---

## 1. The Stance

| Principle | What it asks of you |
|---|---|
| **Values and functions first.** | Reach for a table, a record, and a `define` before inventing a hierarchy. |
| **Name structurally; commit on demand.** | Group names and defaults with vocabularies (`.name`, `..spread`); promote to `class`, `oneof`, or `CStruct` when an identity, invariant, closed set, or C layout appears. |
| **A block beats an option list.** | Bounded work with setup and completion is an activity taking a trailing `do` block. |
| **Grow the vocabulary, not the language.** | Express domains as verbs and hygienic `macro`s; new syntax is a last resort. |
| **Describe, then run.** | Builders produce data; a single engine consumes it. |
| **Static types at zero runtime cost.** | Default strict `.tul` catches bugs at compile time with zero contract checks at runtime; use `--!lua` when exploring dynamically. |
| **Outcomes are values.** | Return a `oneof` and `match` it exhaustively at compile time. |
| **Cleanup is lexical and guaranteed.** | Use `defer` and `local x <close>` inside resource macros so fallthrough, `return`, and `break` (and errors in `--!lua`) never leak. |
| **Names carry the reading.** | Opened contexts and bare-name zero-arg statements (`move_left`) drop noise without hiding intent. |

---

## 2. Structural vocabularies, then nominal types

Start with a vocabulary of names and defaults using `.name` shorthand and `..base` keyed spread.
Explicit entries override spread entries regardless of position; two spreads offering the same key
fail with `spread overlap`:

```lua
--!lua
local Moves = {
  left = function(doc)
    if doc.cursor > 0 then doc.cursor = doc.cursor - 1 end
  end,
  right = function(doc)
    if doc.cursor < doc.length then doc.cursor = doc.cursor + 1 end
  end,
}
local Edits = {
  insert = function(doc, n)
    doc.length = doc.length + n
    doc.cursor = doc.cursor + n
  end,
}
local Editing = { ..Moves, ..Edits }
```

In strict `.tul`, spread over a `class` or statically known table lowers directly to a flat record
literal — zero loops, zero GC, full Teal typechecking:

```lua
class Margins
  left: integer = 4
  right: integer = 4
end

local base = Margins.default ()
local wide = { ..base, right = 12 }
```

Promote a grouping to a nominal type only when a trigger appears:

| Trigger | Promote to |
|---|---|
| Needs identity, methods, or field invariants | `class` (lowers to Teal `record`) |
| Closed set of alternatives where a miss must fail | `oneof` + exhaustive `match` |
| Fixed C ABI layout | `local record ... is CStruct` |
| Resource with release obligation | `class` with `define close` + `local x <close>` |

---

## 3. Outcomes and failures

| Situation | Express as |
|---|---|
| Caller must handle distinct outcomes or payloads | `oneof` matched exhaustively at compile time |
| Broken invariant or misuse | `error(msg)` (or compile-time type error in strict `.tul`) |
| Resource cleanup across normal exit, `return`, `break` | `defer` / `local x <close>` |

```lua
oneof Found
  found: integer
  missing
end

define describe f: Found : integer
  return match f do
    found i = i
    missing = -1
  end
end
```

---

## 4. Activities, instructions, and stacked policies

An **activity** owns setup and completion around a caller-supplied trailing `do` block.
Because TurboLua macros splice inline:

- **Zero closures and zero proxy tables** are allocated.
- **Bare-name zero-arg statements** (`move_left`) invoke `move_left()` inside the opened context.
- **Non-local `return` and `break`** work natively across `defer` and `<close>`.
- **Names not owned by the inner `class`** fall straight through to enclosing activities.

```lua
oneof Outcome
  commit
  abort: integer
end

macro edit doc body
  body doc
end

macro try_edit doc body
  local saved_len = doc.length
  local saved_cur = doc.cursor
  local saved_edits = doc.edits
  local ok = true
  defer if not ok then
    doc.length = saved_len
    doc.cursor = saved_cur
    doc.edits = saved_edits
  end
  body doc
  if doc.length > 10 then
    ok = false
  end
end
```

Stack policies flat with `endall`:

```lua
count_into stats do
clamp_length doc 100 do
edit doc do
  insert 250
endall
```

Open an existing value into the current block with `local ctx..` or `local ctx.. = expr`:

```lua
local doc.. = Doc.new 0 0 0
insert 5
move_left
-- `length` and `cursor` are in scope as `doc.length` / `doc.cursor`
```

---

## 5. Builders and engines ("describe, then run")

Use an activity whose context is a vocabulary of declarations to produce data, then pass that data
to one engine. Keep builders pure and deterministic so tests can inspect descriptions directly:

```lua
--!lua
local keymap = function(body)
  local bindings = {}
  local ctx = {
    bind = function(key, cmd)
      table.insert(bindings, { .key, .cmd })
    end,
  }
  body ctx
  return bindings
end
```

---

## 6. State machines

Model lifecycles with `oneof` states, `oneof` events, and a pure `step` function using exhaustive
`match`. Adding a state or event immediately turns every incomplete `match` into a compile error:

```lua
oneof Conn
  reading: integer
  rejected: integer
  closed
end

oneof Event
  bytes: integer
  bad_line
  hang_up
end

define step c: Conn, e: Event : Conn
  return match c do
    reading n = match e do
      bytes k = Conn.reading (n + k)
      bad_line = Conn.rejected n
      hang_up = Conn.closed ()
    end
    rejected _n = Conn.reading 0
    closed = Conn.closed ()
  end
end
```

---

## 7. TealJIT Performance & Tooling Addendum

TurboLua keeps Mua's design clarity while giving you TealJIT's runtime and tooling directly:

- **S0/S1 zero-GC:** `class`, `oneof`, static `..spread`, `local ctx..`, `macro` activities, and
  `defer`/`<close>` all lower to straight-line typed Teal records that stay on S0/S1 stacks or vanish
  in `pe.lua`.
- **SIMD / AVX2:** flat arrays of `class` records vectorize automatically via `[VEC4 AVX2!]` in
  `fusion.lua`.
- **Zero-drift LSP & Inspect:** `tealjit.lua inspect file.tul` (and Neovim's `tealjit-lsp`) run the
  exact `sugar.lua -> tl.lua -> teal.lua -> escape.lua -> pe.lua` pipeline to show S0/S1/virtual
  inlay hints, macro expansion previews, and PE-inferred concrete types in `--!lua` mode.
- **Zero-drift DAP:** `tealjit.lua dap` steps on original `.tul` lines and formats `class`/`oneof`
  fields directly from `rec_layouts`.

---

## 8. Naming & spelling table

| Role | Convention |
|---|---|
| `class`, `oneof`, `CStruct`, capability vocabulary | `PascalCase` (`Doc`, `Outcome`, `Editing`) |
| functions, locals, fields, variants, data vocabularies | `snake_case` (`try_edit`, `move_left`, `commit`) |
| activity function | verb phrase (`edit`, `try_edit`, `count_into`, `with_guard`) |
| zero-arg statement | bare name (`move_left`, `screen:refresh`) |
| zero-arg expression | unit `()` (`Doc.default ()`, `Conn.closed ()`) |
| multi-arg call | direct whitespace (`f a b`, `Doc.new 0 0 0`) |
| type annotation / return | pure Teal colon (`x: integer`, `define f: integer`) |
| activity spine closer | `endall` |
| record/table shorthand & spread | `{ .x, .y }`, `{ ..base, right = 12 }` |
| lexical opening | `local ctx.. = expr` or `macro` + trailing `do` |
| scoped cleanup | `defer <stmt>` / `local g <close> = ...` |

---

## 9. Anti-patterns

- Repeatedly interpreting config on a hot path instead of building data once and running one engine.
- Flag-heavy activities instead of stacked single-purpose policy macros closed with `endall`.
- Magic sentinel integers instead of `oneof` outcomes.
- Manual cleanup before every `return`/`break` instead of `defer` or `local x <close>`.
- Reaching around an activity context's verbs when a verb is missing.
- Adding parentheses to rescue unclear names instead of renaming or splitting.

## Maxim

> **Name structurally; commit a `class`, `oneof`, or `CStruct` when a trigger demands it. Enter the
> activity: open the context, speak its instructions, close spines with `endall`, and let `defer`
> and `<close>` own cleanup. Describe with builders, run with one engine, and verify with zero-GC
> and the exact compiler pipeline.**
