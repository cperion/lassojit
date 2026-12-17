-- The names of the VM's memory, which are not part of the language: PE's memory model (docs/JIT.md
-- § Memory). A statement of HIR names variables; the VM, lowering, PE and fusion also name cells.
local memory = {}

---------------------------------------------------------------------------------------------------------
-- A cell is a word at a base plus an offset, named:
--   S<j>          data stack cell j: M + j, M as it was at the unit's entry (S-1 is the top). Arguments,
--                 locals and operands all live on the data stack.
--   R<k>          return stack cell k: F + k, F as it was at the unit's entry. It only holds return
--                 addresses.
local CELL = { F = "R", M = "S" }
memory.BASE = { R = "F", S = "M0" }                 -- the pointer a cell counts from

function memory.name(base, off) return CELL[base] .. off end
function memory.of(name)                       -- "S" or "R", and the offset; nil for anything else
  if type(name) ~= "string" then return nil end
  local b, o = name:match("^([RS])(%-?%d+)$")
  if b then return b, tonumber(o) end
end

-- A local of the LIR: slot k of the running function's frame, "L<k>". The VM places it on the data
-- stack, below the operands (vm.lua).
function memory.slot(name)
  local k = type(name) == "string" and name:match("^L(%d+)$")
  return k and tonumber(k) or nil
end

return memory
