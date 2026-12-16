-- Returns the stencils' C source. Each variant is a complete SysV tail-call function. Frame offsets
-- and continuations are undefined symbols, resolved only when copying a stencil.
local out = {}
local function emit(s) out[#out + 1] = s end
emit [=[
#include "abi.h"
extern Handler NEXT, TARGET;
extern char A[], B[], D[], ID[];
#define CELL(base, hole) (*(Val *)((char *)(base) + (uintptr_t)(hole)))
// Prefer laying out TARGET first, leaving NEXT at the end for extraction.
#define TARGET_FIRST(cond) __builtin_expect(!!(cond), 1)
#if __GNUC__ >= 15
#define TAIL [[gnu::musttail]] return
#else
#define TAIL return
#endif
]=]

-- An operand is a frame cell (m), a data stack cell (s), a global cell (g) or a register.
local function generate(op, signature, body)
  local operand = {}
  local function variants(i, suffix)
    if i > #signature then
      local code = body(table.unpack(operand))
      emit(("uintptr_t st_%s%s(PARAMS) { %s }"):format(op, suffix, code))
      return
    end
    local hole = signature:sub(i, i)
    for _, loc in ipairs { "m", "s", "g", "0", "1", "2" } do
      operand[i] = loc == "m" and ("CELL(F," .. hole .. ")") or loc == "s" and ("CELL(M," .. hole .. ")")
                   or loc == "g" and ("CELL(S," .. hole .. ")") or ("r" .. loc)
      variants(i + 1, suffix .. loc)
    end
  end
  variants(1, "")
end
local function step(name, sig, body)
  generate(name, sig, function(...) return body(...) .. " TAIL NEXT(ARGS);" end)
end
step("mov", "DA", function(d,a) return d.."="..a..";" end)
step("tag", "DA", function(d,a) return d.."=tag("..a..");" end)
step("alloc", "DA", function(d,a) return d.."=S->alloc(S,"..a..");" end)
step("load", "DAB", function(d,a,b) return d.."=S->load(S,"..a..","..b..");" end)
step("store", "DAB", function(d,a,b) return "S->store(S,"..d..","..a..","..b..");" end)

-- Arithmetic stays in the stencil when it is on two integers (+ - * wrap at 63 bits, so they never
-- fail), or on numbers whose result is an integer or a flonum. An integer converts to a double when it
-- meets a float. `/` always gives a float; `%` is floored and needs two integers and a divisor that is
-- not zero. NaN, infinities, -0.0, very small and very large results, boxed operands and every error take
-- the helper, which implements the same arithmetic: the slow continuation has the original arguments. In
-- particular, do not commit the destination before the last test: it may alias either operand.
local cmp = { lt="<", le="<=", eq="==", ne="!=" }
local float = { add="+", sub="-", mul="*", div="/" }
for _, p in ipairs { "add", "sub", "mul", "div", "mod", "lt", "le", "eq", "ne" } do
  step("slow"..p, "DAB", function(d,a,b)
    return ("%s=S->arith(S,%s,%s,%s);"):format(d,p:upper(),a,b)
  end)
  step(p, "DAB", function(d,a,b)
    local head = ("Val u=%s, v=%s, w; double p=0, q=0;"):format(a,b)
    local slow = " { TAIL TARGET(ARGS); } "
    local numbers = "if (TARGET_FIRST(!number_of(u,&p) || !number_of(v,&q)))" .. slow
    if cmp[p] then
      return head .. ("if (!((u|v)&1)) w=(int64_t)u%s(int64_t)v; else { "):format(cmp[p])
        .. numbers .. ("w=p%sq; } "):format(cmp[p]) .. d .. "=2*w;"
    end
    if p == "mod" then
      return ("Val u=%s, v=%s;"):format(a,b) .. "if (TARGET_FIRST((u|v)&1 || v==0))" .. slow
        .. "int64_t x=(int64_t)u>>1, y=(int64_t)v>>1, m=0; if (y != -1) { m=x%y; if (m != 0 && (m^y) < 0) m+=y; } "
        .. d .. "=(Val)m<<1;"
    end
    local flo = numbers .. ("if (TARGET_FIRST(!flonum_of(p%sq,&w)))"):format(float[p]) .. slow
    local int = p == "add" and "u+v" or p == "sub" and "u-v" or p == "mul" and "u*(Val)((int64_t)v>>1)" or nil
    if not int then return head .. flo .. d .. "=w;" end
    return head .. ("if (!((u|v)&1)) w=%s; else { "):format(int) .. flo .. "} " .. d .. "=w;"
  end)
end

-- A branch on an integer has no slow path: only zero is false.
generate("branchi", "A", function(a)
  return "if (__builtin_expect("..a.." == 0, 0)) { TAIL TARGET(ARGS); } TAIL NEXT(ARGS);"
end)

-- F and M move by a known number of bytes; a stack that must reach further first grows.
for _, r in ipairs { "F", "M" } do
  step("bump"..r, "", function() return r.."=(Val *)((char *)"..r.."+(intptr_t)ID);" end)
  local grow = r == "F" and "frames" or "grow"
  step("ensure"..r, "", function()
    return "if ((char *)"..r.."+(intptr_t)ID > (char *)S->"..(r == "F" and "rend" or "mend")..") "
        ..r.."=S->"..grow.."(S,"..r..",(size_t)(intptr_t)ID);"
  end)
end
generate("jump", "", function() return "TAIL TARGET(ARGS);" end)
generate("branch", "A", function(a)
  return "if (TARGET_FIRST(!truth("..a.."))) { TAIL TARGET(ARGS); } TAIL NEXT(ARGS);"
end)
-- The same branches the other way round, to TARGET when the condition holds: an `if` laid out with
-- its else arm first (backend.flip).
generate("branchit", "A", function(a)
  return "if (__builtin_expect("..a.." != 0, 0)) { TAIL TARGET(ARGS); } TAIL NEXT(ARGS);"
end)
generate("brancht", "A", function(a)
  return "if (TARGET_FIRST(truth("..a.."))) { TAIL TARGET(ARGS); } TAIL NEXT(ARGS);"
end)
generate("exit", "A", function(a)
  return "S->out="..a.."; S->F=F; S->M=M; S->r[0]=r0; S->r[1]=r1; S->r[2]=r2; return (uintptr_t)ID;"
end)

return table.concat(out, "\n") .. "\n"
