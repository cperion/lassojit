-- The runtime for the backend: `api(lib, stencils)` -> { new, slot, link, entry, stencils }. `lib` is the C module
-- (luart.c over rt.c); results come back as alu numbers.
local alu = require "alu"

return function(lib, stencils)
  local native = { stencils = stencils, new = lib.new, slot = lib.slot, link = lib.link }
  -- a function running from `offset` in the image to the next exit: returns its id and its value
  function native.entry(image, offset)
    local run = lib.entry(image, offset)
    return function()
      local id, kind, value = run()
      return id, kind == 2 and alu.float(value) or value
    end
  end
  return native
end
