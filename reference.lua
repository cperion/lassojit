-- The reference semantics: the concrete binding of the HIR's operations, and a plain interpreter over
-- programs. Every JIT result is checked against it.
local hir = require "hir"
local alu = require "alu"

local TAG, SHAPE, META, LEN = hir.TAG, hir.SHAPE, hir.META, hir.LEN
local SHAPES = hir.SHAPES

local reference = {}

-- Call function `name` of `prog` with `args` and return its result. A function reference is the
-- function's name.
function reference.call(prog, name, args)
  while true do                                  -- a tail call loops here
    local f = prog[name]
    local env = {}
    for i, p in ipairs(f.params) do env[p] = args[i] end
    local h = {
      lit = function(k) return k end,
      read = function(x) if alu.is(x) then return x end return env[x] or 0 end,
      write = function(s, v) env[s] = v end,
      tag = hir.tag,
      load = function(t, i) return t[i] end,
      store = function(t, i, v) t[i] = v end,
      alloc = function(n) local a = {}; for j = 0, n - 1 do a[j] = 0 end; return a end,
      anew = function(n) local a = { [TAG] = hir.ARRAY, [LEN] = n }; for j = 0, n - 1 do a[j] = 0 end; return a end,
      alen = function(a) return a[LEN] end,
      aget = function(a, i) return a[i] end,
      aset = function(a, i, v) a[i] = v end,
      tnew = function() return { [TAG] = hir.TABLE, [SHAPE] = 0, [META] = 0 } end,
      tmeta = function(t) return t[META] end,
      tsetmeta = function(t, m) t[META] = m end,
      tget = function(t, field)
        local i = SHAPES.slots[t[SHAPE]][hir.symbol(field)]
        return i >= 0 and t[i] or 0
      end,
      tset = function(t, field, v)
        local sh, k = t[SHAPE], hir.symbol(field)
        local i = SHAPES.slots[sh][k]
        if i < 0 then i, t[SHAPE] = SHAPES.count[sh], SHAPES.successor[sh][k] end
        t[i] = v
      end,
      fref = function(fname) return fname end,
    }
    -- `+` on a table calls its metatable's @add hook with both operands
    h.prim = function(p, a, b)
      if p == "add" and hir.tag(a) == hir.TABLE then
        return reference.call(prog, h.tget(a[META], "@add"), { a, b })
      end
      return hir.PRIM[p](a, b)
    end

    -- Run a list. Returns how it ended: "break"/"cont" with a depth, "ret" with a value, or "tail".
    local function exec(list)
      for _, st in ipairs(list) do
        local op = st[1]
        if hir.MEANING[op] then hir.MEANING[op](h, st)
        elseif op == "if" then
          local how, v = exec(alu.truth(h.read(st[2])) and st[3] or st[4])
          if how then return how, v end
        elseif op == "loop" then
          while true do
            local how, v = exec(st[2])
            if how == "break" then if v > 0 then return how, v - 1 end break
            elseif how == "cont" then if v > 0 then return how, v - 1 end
            elseif how then return how, v end
          end
        elseif op == "break" or op == "cont" then return op, st[2] or 0
        elseif op == "ret" then return "ret", h.read(st[2])
        elseif op == "call" then
          local a = {}
          for i, x in ipairs(st[4]) do a[i] = h.read(x) end
          env[st[2]] = reference.call(prog, st[3], a)
        elseif op == "tail" then
          local a = {}
          for i, x in ipairs(st[3]) do a[i] = h.read(x) end
          return "tail", { st[2], a }
        else error("reference: " .. op) end
      end
    end
    local how, v = exec(f.body)
    if how == "tail" then name, args = v[1], v[2] else return v end
  end
end

return reference
