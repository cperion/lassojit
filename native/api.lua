-- The runtime for the backend: `api(lib, stencils)` -> { new, slot, write, enter, stencils, nregs, symbol,
-- ccall, cload, cstore, cstr }. `lib` is the C
-- module (luart.c over rt.c); results come back as alu numbers.
local alu = require "alu"

return function(lib, stencils)
  local native = { stencils = stencils, new = lib.new, slot = lib.slot, write = lib.write, nregs = lib.nregs,
                   symbol = lib.symbol, ccall = lib.ccall, cload = lib.cload, cstore = lib.cstore, cstr = lib.cstr }
  -- run from `offset` in the code arena to the next exit: returns its id and its value
  function native.enter(run, offset)
    local id, kind, value = lib.enter(run, offset)
    return id, kind == 2 and alu.float(value) or value
  end
  return native
end
