-- The names of the VM's memory, which are not part of the language: PE's memory model (docs/JIT.md
-- § Memory). A statement of HIR names variables; the VM, lowering, PE and fusion also name cells.
local memory = {}

---------------------------------------------------------------------------------------------------------
-- A cell is a word at a base plus an offset, named:
--   L<k>          frame cell k: F + k, F as it was at the unit's entry
--   S<j>          data stack cell j: M + j, M as it was at the unit's entry (S-1 is the top)
--   O<n>:<k>      word k of fresh object n, an allocation PE follows
--   *<id>:<off>   a place: word `off` of the object that value <id> points to; `off` is a number, or
--                 @<id> for an index PE has a value for. Two such places may be the same word.
local CELL = { F = "L", M = "S" }
memory.BASE = { L = "F", S = "M0" }                 -- the pointer a frame or stack cell counts from

function memory.name(base, off) return (CELL[base] or base .. ":") .. off end
function memory.of(name)                       -- "L" or "S", and the offset; nil for anything else
  if type(name) ~= "string" then return nil end
  local b, o = name:match("^([LS])(%-?%d+)$")
  if b then return b, tonumber(o) end
end
function memory.is(name)                       -- a frame, stack or fresh object cell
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


return memory
