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
    pcall_push  = c.pcall_push,
    pcall_pop   = c.pcall_pop,
    pcall_throw = c.pcall_throw,
  }

  local function encode_args(args)
    local encoded, n = {}, #args
    for i = 1, n do
      local a = args[i]
      local k = alu.kind(a)
      if k == "int" then encoded[i] = math.tointeger(a)
      elseif k == "float" then encoded[i] = a.float
      elseif k == "bool" then encoded[i] = a.bool
      elseif k == "nil" then encoded[i] = nil
      else error("unsupported argument value") end
    end
    return encoded, n
  end

  -- The run and its code arena are freed with the Lua userdata.
  function native.new(fields, args, code)
    local enc, n = encode_args(args)
    return c.new(fields, code, enc, n)
  end
  function native.args(s, args)
    local enc, n = encode_args(args)
    c.args(s, enc, n)
  end

  -- A literal or scratch cell: its byte offset from the code arena base.
  function native.slot(s, n)
    if n == nil then return c.slot_int(s, 0) end
    local k = alu.kind(n)
    if k == "int" then return c.slot_int(s, math.tointeger(n))
    elseif k == "float" then return c.slot_float(s, n.float)
    elseif k == "nil" then return c.slot_nil(s)
    elseif k == "bool" then return c.slot_bool(s, n.bool) end
    error("unsupported literal value")
  end

  -- Run from `at` in the arena to the next exit: its id and its value.
  function native.enter(s, at)
    local id, kind, val = c.enter(s, at)
    if kind == 0 then return id, nil end
    if kind == 1 then return id, val end
    if kind == 3 then return id, alu.NIL end
    if kind == 4 then return id, alu.bool(val) end
    return id, alu.float(val)
  end

  return native
end
