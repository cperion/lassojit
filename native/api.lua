-- The runtime for the backend, over the C Lua module (native/lua_rt.c + rt.c):
-- `api(c)` -> { new, gc_config, gc_stats, slot, enter, has_stencil, emit, patch_rel32, patch_jmp,
-- nregs, symbol, ccall, cload, cstore, cstr, raw_alloc, raw_addr }.
-- Numbers cross as alu numbers (an INT is a Lua integer, a FLOAT an `alu.float`); addresses as
-- Lua integers (exact 64-bit).
local alu = require "alu"

return function(c)
  local native = {
    nregs       = c.nregs,
    gc_config   = c.gc_config,
    gc_stats    = c.gc_stats,
    has_stencil = c.has_stencil,
    emit        = c.emit,
    patch_rel32 = c.patch_rel32,
    patch_jmp   = c.patch_jmp,
    symbol      = c.symbol,
    ccall       = c.ccall,
    cload       = c.cload,
    cstore      = c.cstore,
    cstr        = c.cstr,
    raw_alloc   = c.raw_alloc,
    raw_addr    = c.raw_addr,
  }

  local function encode_args(args)
    local encoded = {}
    for i, a in ipairs(args) do
      if alu.kind(a) == "int" then encoded[i] = math.tointeger(a)
      else
        assert(alu.kind(a) == "float", "not a number")
        encoded[i] = a.float
      end
    end
    return encoded
  end

  -- The run and its code arena are freed with the Lua userdata.
  function native.new(fields, args, code)
    return c.new(fields, code, encode_args(args))
  end
  function native.args(s, args)
    c.args(s, encode_args(args))
  end

  -- A literal or scratch cell: its byte offset from the code arena base.
  function native.slot(s, n)
    if n == nil then return c.slot_int(s, 0) end
    if alu.kind(n) == "int" then return c.slot_int(s, math.tointeger(n)) end
    assert(alu.kind(n) == "float", "not a number")
    return c.slot_float(s, n.float)
  end

  -- Run from `at` in the arena to the next exit: its id and its value.
  function native.enter(s, at)
    local id, kind, val = c.enter(s, at)
    if kind == 1 then return id, val end
    return id, alu.float(val)
  end

  return native
end
