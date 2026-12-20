-- Lua 5.4 to lassolisp: a text transformation. Compiles a Lua file with luac, reads the chunk
-- (lua54/load.lua) and writes a lassolisp program that builds its protos as data and runs them on
-- lua54/vm.lisp. The Lua file returns a function of one number, which the program's main calls.
--
--   luajit lua54/translate.lua <file.lua> [out.lisp]       then: luajit lassojit.lua lisp out.lisp N
local root = arg[0]:match("^(.*/)lua54/") or "./"
package.path = root .. "?.lua;" .. package.path
local load = require "lua54.load"

local src = assert(arg[1], "translate.lua <file.lua> [out.lisp]")
local tmp = os.tmpname()
assert(os.execute(("luac -o %q %q"):format(tmp, src)) == 0, "luac failed")
local f = assert(io.open(tmp, "rb"))
local main = load.load(f:read("*a"))
f:close()
os.remove(tmp)

local out, strings, nstrings, nprotos = {}, {}, 0, 0
local function emit(s) out[#out + 1] = s end

local function number(x)
  if type(x) == "table" then return tostring(x.int) end
  assert(x == x and x ~= math.huge and x ~= -math.huge, "a constant lassolisp cannot write: " .. tostring(x))
  local s = ("%.17g"):format(x)
  if not s:find("[.e]") then s = s .. ".0" end    -- a float stays a float
  return s
end
local function constant(x)
  if x == load.NIL then return "(aref L 0)" elseif x == load.FALSE then return "(aref L 1)"
  elseif x == load.TRUE then return "(aref L 2)" end
  if type(x) == "table" and x.str then
    if not strings[x.str] then strings[x.str] = nstrings; nstrings = nstrings + 1 end
    return ("(aref S %d)"):format(strings[x.str])
  end
  return number(x)
end

-- (define (proto-N L S) ...): a proto, its children built by their own definitions.
local function proto(p)
  nprotos = nprotos + 1
  local name = "proto-" .. nprotos
  local children = {}
  for i, q in ipairs(p.protos) do children[i] = proto(q) end
  local body = {}
  local function add(s) body[#body + 1] = "    " .. s end
  add(("(let ((code (array %d)) (K (array %d)) (ps (array %d)) (up (array %d)) (q (array 7)))")
    :format(5 * #p.code, math.max(#p.k, 1), math.max(#p.protos, 1), math.max(2 * #p.upvalues, 1)))
  for i, ins in ipairs(p.code) do
    local w = {}
    for j = 1, 5 do w[j] = ("(aset! code %d %d)"):format(5 * (i - 1) + j - 1, ins[j]) end
    add("  " .. table.concat(w, " ") .. "  ; " .. load.OPS[ins[1] + 1]:match("^%S+"))
  end
  for i, x in ipairs(p.k) do add(("  (aset! K %d %s)"):format(i - 1, constant(x))) end
  for i, c in ipairs(children) do add(("  (aset! ps %d (%s L S))"):format(i - 1, c)) end
  for i, u in ipairs(p.upvalues) do
    add(("  (aset! up %d %d) (aset! up %d %d)"):format(2 * (i - 1), u.instack, 2 * (i - 1) + 1, u.idx))
  end
  add(("  (aset! q 0 code) (aset! q 1 K) (aset! q 2 ps) (aset! q 3 %d) (aset! q 4 %d) (aset! q 5 up) (aset! q 6 %d)")
    :format(p.params, p.maxstack, #p.upvalues))
  add("  q)")
  emit(("(define (%s L S)\n%s)\n"):format(name, table.concat(body, "\n")))
  return name
end

local top = proto(main)
local lines = { ("; %s, translated by lua54/translate.lua"):format(src), '(include "lua54/vm.lisp")', "" }
local s = {}
for text, id in pairs(strings) do s[#s + 1] = ("  (aset! S %d (lua-string %d))   ; %q"):format(id, id, text):gsub("\n", "\\n") end
table.sort(s)
lines[#lines + 1] = ("(define (strings)\n  (let ((S (array %d)))\n%s\n    S))\n"):format(math.max(nstrings, 1), table.concat(s, "\n"))
for _, d in ipairs(out) do lines[#lines + 1] = d end
lines[#lines + 1] = ("(define (main n)\n  (let ((L (lua-state)) (S (strings)))\n    (lua-run L (%s L S) n)))"):format(top)

local text = table.concat(lines, "\n") .. "\n"
if arg[2] then
  local o = assert(io.open(arg[2], "w"))
  o:write(text)
  o:close()
else io.write(text) end
