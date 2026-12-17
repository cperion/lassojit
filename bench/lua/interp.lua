local function program(n)
  local p = { {2,n},{1,3},{2,0},{1,0},{2,0},{1,1},{2,1},{1,2},{0,0},{5,3},{6,19},{0,0},{4,0},{3,1},{1,1},{0,0},{3,2},{1,0},{7,8},{0,1},{8,0} }
  local code = {}
  for i, ins in ipairs(p) do code[2*(i-1)] = ins[1]; code[2*(i-1)+1] = ins[2] end
  return code
end
local function run(code)
  local reg, pc, acc, result = { [0] = 0, 0, 0, 0 }, 0, 0, -1
  while result < 0 do
    local op, arg = code[2 * pc], code[2 * pc + 1]
    pc = pc + 1
    if op == 0 then acc = reg[arg] elseif op == 1 then reg[arg] = acc elseif op == 2 then acc = arg
    elseif op == 3 then acc = acc + reg[arg] elseif op == 4 then acc = acc * reg[arg]
    elseif op == 5 then acc = (acc < reg[arg]) and 1 or 0 elseif op == 6 then if acc == 0 then pc = arg end
    elseif op == 7 then pc = arg else result = acc end
  end
  return result
end
return function(n) return run(program(n)) end
