local function program(n)
  local p = { {2,n},{1,3},{2,0},{1,0},{2,0},{1,1},{2,1},{1,2},{0,0},{5,3},{6,19},{0,0},{4,0},{3,1},{1,1},{0,0},{3,2},{1,0},{7,8},{0,1},{8,0} }
  local code = {}
  for i, ins in ipairs(p) do code[2*(i-1)] = ins[1]; code[2*(i-1)+1] = ins[2] end
  return code
end
local ops = {}
local function next(code, reg, pc, acc) return ops[code[2 * pc]](code, reg, pc, acc) end
ops[0] = function(code, reg, pc, acc) return next(code, reg, pc + 1, reg[code[2 * pc + 1]]) end
ops[1] = function(code, reg, pc, acc) reg[code[2 * pc + 1]] = acc; return next(code, reg, pc + 1, acc) end
ops[2] = function(code, reg, pc, acc) return next(code, reg, pc + 1, code[2 * pc + 1]) end
ops[3] = function(code, reg, pc, acc) return next(code, reg, pc + 1, acc + reg[code[2 * pc + 1]]) end
ops[4] = function(code, reg, pc, acc) return next(code, reg, pc + 1, acc * reg[code[2 * pc + 1]]) end
ops[5] = function(code, reg, pc, acc) return next(code, reg, pc + 1, acc < reg[code[2 * pc + 1]] and 1 or 0) end
ops[6] = function(code, reg, pc, acc)
  if acc == 0 then return next(code, reg, code[2 * pc + 1], acc) end
  return next(code, reg, pc + 1, acc)
end
ops[7] = function(code, reg, pc, acc) return next(code, reg, code[2 * pc + 1], acc) end
ops[8] = function(code, reg, pc, acc) return acc end
return function(n) return next(program(n), { [0] = 0, 0, 0, 0 }, 0, 0) end
