-- The names of the VM's memory, which are not part of the language: PE's memory model (docs/JIT.md
-- § Memory). A statement of HIR names variables; the VM, lowering, PE and fusion also name cells.
local memory = {}

---------------------------------------------------------------------------------------------------------
-- A cell is a word at a base plus an offset, named:
--   S<j>          data stack cell j: M + j, M as it was at the unit's entry (S-1 is the top). Arguments,
--                 locals and operands all live on the data stack.
--   R<k>          return stack cell k: F + k, F as it was at the unit's entry. It only holds return
--                 addresses.
--   O<n>:<k>      word k of fresh object n, an allocation PE follows
--   *<id>:<off>   a place: word `off` of the object that value <id> points to; `off` is a number, or
--                 @<id> for an index PE has a value for. Two such places may be the same word.
local CELL = { F = "R", M = "S" }
memory.BASE = { R = "F", S = "M0" }                 -- the pointer a cell counts from

function memory.name(base, off) return (CELL[base] or base .. ":") .. off end
function memory.of(name)                       -- "S" or "R", and the offset; nil for anything else
  if type(name) ~= "string" then return nil end
  local b, o = name:match("^([RS])(%-?%d+)$")
  if b then return b, tonumber(o) end
end
function memory.is(name)                       -- a stack or fresh object cell
  return memory.of(name) ~= nil or (type(name) == "string" and name:match("^O%d+:") ~= nil)
end
function memory.place(id, off) return "*" .. id .. ":" .. off end
function memory.place_of(name)                      -- the base value and offset of a place
  if type(name) ~= "string" then return nil end
  local b, o = name:match("^%*(.-):(.+)$")
  if b then return tonumber(b) or b, tonumber(o) or o end
end
function memory.index_of(off)                       -- the value id in an offset "@<id>"
  return type(off) == "string" and (tonumber(off:sub(2)) or off:sub(2)) or nil
end

-- A local of the LIR: slot k of the running function's frame, "L<k>". The VM places it on the data
-- stack, below the operands (vm.lua).
function memory.slot(name)
  local k = type(name) == "string" and name:match("^L(%d+)$")
  return k and tonumber(k) or nil
end

return memory
