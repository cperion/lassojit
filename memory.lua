-- The names of the VM's memory, which are not part of the language: PE's memory model (docs/JIT.md
-- § Memory). A statement of HIR names variables; the VM, lowering, PE and fusion also name cells.
local memory = {}

---------------------------------------------------------------------------------------------------------
-- A cell is a word in the frame at `fp` plus an offset, named:
--   S<j>          frame cell j: fp + j, fp as it was at the unit's entry.
--                 fp[0..locals-1] are the current frame's local slots; fp[-1] is the return IP;
--                 negative offsets below -1 belong to callers' frames.
local CELL = { fp = "S" }
memory.BASE = { S = "fp0" }

function memory.name(base, off) return CELL[base] .. off end
function memory.of(name)
  if type(name) ~= "string" then return nil end
  local b, o = name:match("^(S)(%-?%d+)$")
  if b then return b, tonumber(o) end
end

-- A local of the LIR: slot k of the running function's frame, "L<k>". The VM places it on the data
-- stack, below the operands (vm.lua).
function memory.slot(name)
  local k = type(name) == "string" and name:match("^L(%d+)$")
  return k and tonumber(k) or nil
end

return memory
