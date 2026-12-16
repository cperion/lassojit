-- The example programs, written in HIR (see hir.lua). `main` takes the run-time inputs (n, f, k):
-- they are unknown to every PE, so nothing is computed ahead of time.
local util = require "util"
local float = require("alu").float

local F = {}

F.sum = { params = { "n" }, body = {              -- a counted loop
  { "const", "s", 0 }, { "const", "i", 0 },
  { "loop", {
    { "bin", "lt", "c", "i", "n" },
    { "if", "c", { { "bin", "add", "s", "s", "i" }, { "bin", "add", "i", "i", 1 } }, { { "break" } } } } },
  { "ret", "s" } } }

F.count = { params = { "n", "acc" }, body = {      -- a tail-recursive loop
  { "bin", "eq", "c", "n", 0 },
  { "if", "c", { { "ret", "acc" } },
    { { "bin", "sub", "m", "n", 1 }, { "bin", "add", "a2", "acc", "n" }, { "tail", "count", { "m", "a2" } } } } } }

F.fib = { params = { "n" }, body = {               -- recursion
  { "bin", "lt", "c", "n", 2 },
  { "if", "c", { { "ret", "n" } }, {
    { "bin", "sub", "m", "n", 1 }, { "call", "x", "fib", { "m" } },
    { "bin", "sub", "m", "n", 2 }, { "call", "y", "fib", { "m" } },
    { "bin", "add", "z", "x", "y" }, { "ret", "z" } } } } }

F.squares = { params = { "k" }, body = {           -- fill an array, then sum it
  { "anew", "a", "k" }, { "const", "i", 0 },
  { "loop", { { "bin", "lt", "c", "i", "k" },
              { "if", "c", { { "bin", "mul", "q", "i", "i" }, { "aset", "a", "i", "q" }, { "bin", "add", "i", "i", 1 } },
                           { { "break" } } } } },
  { "const", "s", 0 }, { "const", "i", 0 },
  { "loop", { { "alen", "l", "a" }, { "bin", "lt", "c", "i", "l" },
              { "if", "c", { { "aget", "v", "a", "i" }, { "bin", "add", "s", "s", "v" }, { "bin", "add", "i", "i", 1 } },
                           { { "break" } } } } },
  { "ret", "s" } } }

F.mean = { params = { "k" }, body = {              -- s starts as an int and becomes a float
  { "const", "s", 0 }, { "const", "i", 0 },
  { "loop", { { "bin", "lt", "c", "i", "k" },
              { "if", "c", { { "bin", "div", "h", "i", 2 }, { "bin", "add", "s", "s", "h" }, { "bin", "add", "i", "i", 1 } },
                           { { "break" } } } } },
  { "ret", "s" } } }

F.addall = { params = { "x", "k" }, body = {       -- called with an int, then with a float
  { "const", "i", 0 },
  { "loop", { { "bin", "lt", "c", "i", "k" },
              { "if", "c", { { "bin", "add", "x", "x", 1 }, { "bin", "add", "i", "i", 1 } }, { { "break" } } } } },
  { "ret", "x" } } }

F.points = { params = { "k" }, body = {            -- two shapes alternate: {x, y} and {y, x}
  { "const", "s", 0 }, { "const", "i", 0 },
  { "loop", { { "bin", "lt", "c", "i", "k" },
    { "if", "c", {
        { "tnew", "p" }, { "bin", "mod", "o", "i", 2 },
        { "if", "o", { { "tset", "p", "x", "i" }, { "tset", "p", "y", 1 } },
                     { { "tset", "p", "y", 1 }, { "tset", "p", "x", "i" } } },
        { "tget", "px", "p", "x" }, { "tget", "py", "p", "y" },
        { "bin", "add", "s", "s", "px" }, { "bin", "add", "s", "s", "py" }, { "bin", "add", "i", "i", 1 } },
      { { "break" } } } } },
  { "ret", "s" } } }

F.dots = { params = { "k" }, body = {              -- floats stored in fresh tables, then read back
  { "const", "s", float(0.0) }, { "const", "i", 0 },
  { "loop", { { "bin", "lt", "c", "i", "k" },
    { "if", "c", {
        { "bin", "div", "h", "i", 2 }, { "tnew", "p" }, { "tset", "p", "x", "h" }, { "tset", "p", "y", float(0.5) },
        { "tget", "px", "p", "x" }, { "tget", "py", "p", "y" }, { "bin", "mul", "q", "px", "py" },
        { "bin", "add", "s", "s", "q" }, { "bin", "add", "i", "i", 1 } },
      { { "break" } } } } },
  { "ret", "s" } } }

F.vadd = { params = { "a", "b" }, body = {         -- the @add hook: a new vector, same metatable
  { "tnew", "r" }, { "tget", "ax", "a", "x" }, { "tget", "bx", "b", "x" }, { "bin", "add", "sx", "ax", "bx" },
  { "tset", "r", "x", "sx" }, { "tmeta", "m", "a" }, { "tsetmeta", "r", "m" }, { "ret", "r" } } }

F.vecsum = { params = { "k" }, body = {            -- acc = acc + v, through the metatable hook
  { "tnew", "mt" }, { "fref", "f", "vadd" }, { "tset", "mt", "@add", "f" },
  { "tnew", "acc" }, { "tset", "acc", "x", 0 }, { "tsetmeta", "acc", "mt" },
  { "tnew", "v" }, { "tset", "v", "x", 1 }, { "tsetmeta", "v", "mt" },
  { "const", "i", 0 },
  { "loop", { { "bin", "lt", "c", "i", "k" },
              { "if", "c", { { "bin", "add", "acc", "acc", "v" }, { "bin", "add", "i", "i", 1 } }, { { "break" } } } } },
  { "tget", "r", "acc", "x" }, { "ret", "r" } } }

-- main body: x = call1; x = x + call2; ...; return x
local function sum_of(calls)
  local b = {}
  for i, c in ipairs(calls) do
    if c.pre then b = util.cat(b, c.pre) end
    b[#b + 1] = { "call", i == 1 and "x" or "h", c[1], c[2] }
    if i > 1 then b[#b + 1] = { "bin", "add", "x", "x", "h" } end
  end
  b[#b + 1] = { "ret", "x" }
  return b
end

local programs = {
  order = { "main", "sum", "count", "fib", "squares", "mean", "addall", "points", "dots", "vadd", "vecsum" },
  input = { 100000, 22, 1000 },                  -- (n, f, k)
  mains = {},                                    -- name -> main body, in `runs` order
  runs = {},
}
local function main(name, calls)
  programs.runs[#programs.runs + 1] = name
  programs.mains[name] = sum_of(calls)
end
main("sum", { { "sum", { "n" } } })
main("fib", { { "fib", { "f" } } })
main("count", { { "count", { "n", 0 } } })
main("squares", { { "squares", { "k" } } })
main("mean", { { "mean", { "n" } } })
main("addall", { { "addall", { "n", "n" } } })
main("addall.5", { { "addall", { "y", "n" }, pre = { { "bin", "add", "y", "n", float(0.5) } } } })
main("points", { { "points", { "n" } } })
main("dots", { { "dots", { "n" } } })
main("vecsum", { { "vecsum", { "n" } } })
main("mean+sum", { { "mean", { "n" } }, { "sum", { "n" } } })
main("all", {
  { "sum", { "n" } }, { "count", { "n", 0 } }, { "fib", { "f" } }, { "squares", { "k" } }, { "mean", { "n" } },
  { "addall", { "n", "n" } }, { "addall", { "y", "n" }, pre = { { "bin", "add", "y", "n", float(0.5) } } },
  { "points", { "n" } }, { "vecsum", { "n" } } })

-- The program whose main is `name`.
function programs.program(name)
  local p = {}
  for f, def in pairs(F) do p[f] = def end
  p.main = { params = { "n", "f", "k" }, body = programs.mains[name] }
  return p
end

return programs
