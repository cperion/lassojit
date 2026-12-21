# TurboLua (`.tul`): Minimal Phrase & Class Layer

A thin, standalone compile-time preprocessor ([`sugar.lua`](../sugar.lua)) that adds Ruby- and ML-grade expressiveness on top of strict Teal (default) and Gradual Lua (`--!lua` pragma or `--lua` CLI flag) with **zero** new punctuation (`no |`, `no ->`, no mandatory `()` or `local` on `define`/`class`/`macro`), emitting clean, readable `.tl` or `.lua` for TealJIT.

- **Default (strict Teal):** full static typechecking, typed `record` classes, S0/S1 zero-GC, flat SoA, `[VEC4 AVX2!]`, and zero-overhead inline `<close>`.
- **`--!lua` (Gradual Lua):** place `--!lua` at the top of a `.tul` file (or pass `--lua` on the CLI) to opt into dynamic `DynTable` classes, opened `_ENV` DSLs, and `pcall`-guarded Lua 5.4 `__close(x, err)`. (`--!strict` / `--!tl` can also be used explicitly.)

---

## The 5 Rules

### 1. Whitespace Multi-Arg Calls

Adjacent atoms on a single line compile to a direct multi-arg call (zero currying overhead; 100% compatible with Teal, Lua 5.4, stdlib, and C FFI):

```lua
print "hello" name age       --> print("hello", name, age)
add 1 2 == 3                 --> add(1, 2) == 3
f a (g b) c                  --> f(a, g(b), c)
greet ()                     --> greet()
```

- Juxtaposition binds tighter than binary operators (`add 1 2 == 3` is `add(1, 2) == 3`).
- Newlines terminate juxtaposition unless inside `(...)` or `{...}`.
- Standard `f(a, b)` remains valid everywhere.
- `()` invokes a 0-argument function; a bare identifier references the function value.
- Tight postfixes (`a[i]`, `a.b`, `a:m()`, `a(x)` without preceding space) bind tighter than whitespace application.

### 2. `define` (Paren-Free Named Functions)

`define` replaces `function name(...)` using pure Teal `:` annotations for parameter and return types:

```lua
-- Untyped (Gradual Lua)
define add a b
  return a + b
end

-- Typed (Strict Teal — pure Teal `:` everywhere)
define length2: number
  return x * x + y * y
end

define add a: integer, b: integer : integer
  return a + b
end

define swap a: integer, b: integer : integer, integer
  return b, a
end
```

- Bare `define` is idiomatic (`define` is scoped by context: method inside `class`, local function in strict `.tul` module/block, lexical `_ENV` entry inside an opened `--!lua` block).
- `local define` is also accepted to force a lexical local inside an opened `_ENV` block.
- Commas between parameters are optional (`a: integer b: integer : integer` and `a: integer, b: integer : integer` both work).
- `function(...) ... end` remains valid for anonymous lambdas.

### 3. Trailing Blocks: `do [params]`

Any call may end with a trailing `do` block — zero `|`, zero `()`, and zero ambiguity with `if`/`for`/`while`:

```lua
-- No params after `do` -> opened _ENV block (or static rewrite by a macro)
each users do
  print name age
end

with player.pos do
  x = x + vx * dt
  y = y + vy * dt
end

-- Bare param names after `do` -> explicit block parameters
each users do u
  print u.name u.age
end

route "/users" do
  get "/list" do req
    return json users
  end

  post "/create" do req
    return create_user req.body
  end
end
```

- **`do` + newline** compiles to `function(_ENV) _ENV = _ENV or __outer_env ... end` for runtime DSLs (or inline AST rewriting with zero closure/proxy allocation when passed to a `macro`).
- **`do a b` + newline** compiles to `function(a, b) ... end` (supports optional Teal `: Type` annotations, e.g. `do u: User`).

### 4. Generalized `local` Block Phrase

Prefixing a block phrase with `local` binds its result to `<name>`:

```lua
local route api "/v1" do
  get "/ping" do req
    return "pong"
  end
end
--> local api = route("/v1", function(_ENV) ... end)
```

### 5. `class` & Compile-Time `macro`

#### `[local] class`

Declares fields (with optional Teal types and defaults) and `define` methods. Bare field names (`x`, `y`) and bare method calls (`move 1 2`) inside instance methods rewrite automatically to `self.x` and `self:move(1, 2)` (respecting local/parameter shadowing):

```lua
class Vec2
  x: number = 0.0
  y: number = 0.0

  define length2: number
    return x * x + y * y
  end

  define move dx: number, dy: number
    x = x + dx
    y = y + dy
  end
end
```

- **Strict `.tul` (default):** lowers to `local record Vec2` + `function Vec2.new(...): Vec2` + `function Vec2:method(...)` — full S0/S1 zero-GC, TBAA, flat SoA, and `[VEC4 AVX2!]`.
- **Gradual `.tul` (`--!lua`):** lowers to `DynTable` prototype `Vec2.__index = Vec2` + `setmetatable(..., Vec2)`.

#### `[local] macro`

Compile-time AST/block-splicing macros eliminate closures, thunks, and `_ENV` proxies in hot loops:

```lua
macro clamp x lo hi
  return math.min (math.max x lo) hi
end

macro each list body
  for _i = 1, #list do
    body list[_i]
  end
end

macro with target body
  body target
end
```

- **Hygiene:** macro-local `local` and `for` variables are alpha-renamed (`__m1__i`).
- **Single evaluation:** non-trivial arguments referenced more than once are hoisted to a temporary local.
- **Block splicing:** `body ()` splices statements inline; `body target` binds explicit `do` params (`local u = target`) or performs static `_ENV` rewriting on bare fields (`__env_1.name`) when the trailing `do` has no params.
- **Expression macros:** a single `return <expr>` body splices directly as an expression.
- **Lexical cleanup scope:** if a macro body contains a direct `defer` or `local x <close>`, its expansion is wrapped in `do ... end` so cleanup runs when the macro scope exits.

---

## Scoped Cleanup: `defer` & `<close>`

Compile-time lowering ensures LIFO cleanup across normal fallthrough, early `return` (preserving single and multiple return values before cleanup runs), and loop `break`:

```lua
-- Single statement or block form
defer free p
defer do
  unlock m
  count = count - 1
end

-- Zero-cost RAII macro combining <close> and trailing do block
macro with_guard id body
  local g <close> = Guard.new id
  body g
end

with_guard 1 do g
  -- closes g automatically on fallthrough, return, or break (and error in --!lua mode)
end
```

- **`local x <const>`** is preserved as-is in emitted `.tl` / `.lua`.
- **`local x <close>` in strict `.tul` (default):** lowers to inline `if x ~= nil then x:close() end` — zero metatables, zero closures, S0/S1 zero-GC, and AVX2-safe.
- **`local x <close>` in Gradual `.tul` (`--!lua`):** wraps the remaining statements of the block in `pcall` and invokes `__close(x, err)` (passing exact `nil` on normal exit, or the error object on unwind), falling back to `x:close()` if no `__close` metamethod is defined, then rethrows any error.

---

## Usage & Integration

- **Standalone inspection:** `lua sugar.lua app.tul` prints generated `.tl` (or `.lua` if the file starts with `--!lua`); pass `--lua` or `--strict` to override.
- **Direct CLI execution:**
  - `lua tealjit.lua check app.tul [--lua]`
  - `lua tealjit.lua build app.tul -o app.lj [--lua]` (precompiled image — neither `sugar.lua` nor `third_party/tl.lua` loads at runtime)
  - `lua tealjit.lua run app.tul [--lua]`
- **Mixed `require`:** `.tul` modules (strict or `--!lua`) participate in TealJIT's mixed `.tl` ↔ `.lua` module graph seamlessly.
- **Editor & tooling:** `lua tealjit.lua inspect app.tul`, `lua tealjit.lua lsp`, `lua tealjit.lua dap`.

---

## Mua-Inspired Ergonomics

See [Reading TurboLua](READING_TURBOLUA.md) and [Designing TurboLua](DESIGNING_TURBOLUA.md) for the full philosophy and worked examples:

- **Bare-name zero-arg call statements:** `move_left` → `move_left()`, `screen.refresh` → `screen.refresh()` (statement-only; expressions keep the function value).
- **Flat activity spines (`endall`):** closes a stack of trailing `do` blocks in one keyword without crossing out of `if`/`for`/`while`/`define`/`match`.
- **`.name` shorthand & `..base` spread:** `{ .x, .y }` and `{ ..base, right = 12 }` (explicit entries override; overlapping spreads are rejected). Statically lowered to flat record literals in strict `.tul`.
- **`oneof` & exhaustive `match`:** tagged unions lowered to Teal `record`s with compile-time checks for missing, duplicate, and unknown variants (zero closures, zero GC).
- **Lexical opening (`local ctx.. = expr` / `local ctx..`):** opens a `class` instance (rewriting fields and methods directly with zero GC), static table keys, or dynamic `--!lua` tables into the rest of the block.
