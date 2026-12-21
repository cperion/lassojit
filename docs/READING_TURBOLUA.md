# Reading TurboLua

A short tour for someone who knows Lua or Teal and meets **TurboLua (`.tul`)** for the first time.
TurboLua inherits its core ideas from Mua — activities, receiver-less instructions, structural
vocabularies, `oneof` outcomes, and flat `endall` spines — and gains **static Teal types,
compile-time macros, `defer`/`<close>`, S0/S1 zero-GC, and zero-drift LSP/DAP** from TealJIT.

Everything is written back to clean, readable Teal (default) or Gradual Lua (`--!lua`) before
anything runs. There is no `|`, no `->`, no currying runtime, and no hidden object system.

## One activity, read slowly

```lua
class Doc
  length: integer = 0
  cursor: integer = 0
  edits: integer = 0

  define insert n: integer
    length = length + n
    cursor = cursor + n
    edits = edits + 1
  end

  define move_left
    if cursor > 0 then cursor = cursor - 1 end
  end
end

macro edit doc body
  body doc
end

define main : integer
  local doc = Doc.new 0 0 0
  edit doc do
    insert 5
    move_left
  end
  return doc.cursor
end
return main
```

This returns `4`.

## Undoing the sugar, one spelling at a time

**1. Bare-name zero-arg calls are statements.** Inside `edit doc do`, `move_left` on its own line
means `move_left()`. In expression position (`local f = move_left`), the name stays the value.

```lua
  edit doc do
    insert 5
    move_left()
  end
```

**2. Whitespace application is direct multi-arg call.** Unlike Mua's curried `f(a)(b)`,
`insert 5` is simply `insert(5)` and `Doc.new 0 0 0` is `Doc.new(0, 0, 0)`. That means 100% direct
interop with Teal, Lua 5.4, stdlib, and C FFI with zero wrapper closures.

```lua
  local doc = Doc.new(0, 0, 0)
  edit(doc, do
    insert(5)
    move_left()
  end)
```

**3. `do` with no params opens its subject.** When `macro edit` expands `body doc`, TurboLua knows
`doc` is a `Doc` (from `class Doc`) and rewrites unshadowed fields to `__m1_env.<field>` and
unshadowed methods to `__m1_env:<method>(...)` — **zero closures, zero proxy tables, zero GC**.
Names `Doc` does not own fall straight through to enclosing scopes.

```lua
  local __m1_env = doc
  __m1_env:insert(5)
  __m1_env:move_left()
```

**4. `class` lowers to a strict Teal `record`.** Bare fields (`length`, `cursor`, `edits`) inside
`define` methods rewrite to `self.length`, `self.cursor`, `self.edits`.

```lua
local record Doc
  length: integer
  cursor: integer
  edits: integer
end
function Doc.new(length: integer, cursor: integer, edits: integer): Doc
  return { length = length, cursor = cursor, edits = edits }
end
function Doc:insert(n: integer)
  self.length = self.length + n
  self.cursor = self.cursor + n
  self.edits = self.edits + 1
end
function Doc:move_left()
  if self.cursor > 0 then self.cursor = self.cursor - 1 end
end
```

**5. Why TurboLua needs less punctuation than Mua.** Because `do` replaces the overloaded trailing
`:`, a colon in TurboLua *only* means what it already means in Teal and Lua: a type annotation
(`x: integer`, `define f: integer`) or a method call (`doc:insert(5)`).

## Stacked activities and `endall`

Policy macros stack vertically with one `endall` closing the whole trailing-`do` spine (never
crossing out of `if`/`for`/`while`/`define`/`match`):

```lua
count_into stats do
clamp_length doc 100 do
edit doc do
  insert 250
endall
```

## Outcomes with `oneof` and exhaustive `match`

```lua
oneof Outcome
  commit
  abort: integer
end

define check len: integer, cap: integer : Outcome
  if len > cap then return Outcome.abort len end
  return Outcome.commit ()
end

define describe o: Outcome : integer
  return match o do
    commit = 1
    abort n = -n
  end
end
```

TurboLua lowers `oneof` to a tagged Teal `record` with zero allocations on S0/S1, and verifies at
**compile time** that every `match` handles every variant with no duplicates and no unknown names.

## Inspecting what TurboLua emits

- `lua sugar.lua app.tul` — prints the exact generated `.tl` (or `.lua` with `--!lua`)
- `lua tealjit.lua inspect app.tul` — prints diagnostics, S0/S1/virtual escape regions, macro
  expansions, and PE-inferred types in `--!lua` mode
- In Neovim: `:TealjitExpand` and `:TealjitInspect` show both right beside your code.

Next: [Designing TurboLua](DESIGNING_TURBOLUA.md) and the concise rule summary in [SUGAR.md](SUGAR.md).
