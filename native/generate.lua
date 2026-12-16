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

-- Arithmetic stays in the stencil when it is on two integers (no overflow), on two flonums, or on an
-- integer and a flonum, and its result is an integer or a flonum. NaN, infinities, -0.0, very small and
-- very large results, boxed operands, modulo and everything else take the helper, which implements the
-- same Lua arithmetic: the slow continuation has the original arguments. In particular, do not commit
-- the destination before the last test: it may alias either operand.
local cmp = { lt="<", le="<=", eq="==", ne="!=" }
local float = { add="+", sub="-", mul="*", div="/" }
for _, p in ipairs { "add", "sub", "mul", "div", "mod", "lt", "le", "eq", "ne" } do
  local split = p ~= "mod"
  step(split and "slow"..p or p, "DAB", function(d,a,b)
    return ("%s=S->arith(S,%s,%s,%s);"):format(d,p:upper(),a,b)
  end)
  if split then
    step(p, "DAB", function(d,a,b)
      local head = ("Val u=%s, v=%s, w; double p=0, q=0;"):format(a,b)
      local slow = " { TAIL TARGET(ARGS); } "
      if cmp[p] then                             -- an integer against a flonum must convert exactly
        return head .. ("if (!((u|v)&1)) w=(int64_t)u%s(int64_t)v; "):format(cmp[p])
          .. "else { if (TARGET_FIRST(!compare_pair(u,v,&p,&q)))" .. slow
          .. ("w=p%sq; } "):format(cmp[p]) .. d .. "=2*w;"
      end
      local flo = ("if (TARGET_FIRST(!number_of(u,&p) || !number_of(v,&q) || !flonum_of(p%sq,&w)))"):format(float[p])
        .. slow
      if p == "div" then return head .. flo .. d .. "=w;" end
      local x = p == "mul" and "(int64_t)u/2" or "(int64_t)u"
      return head .. ("if (!((u|v)&1)) { int64_t z; if (TARGET_FIRST(__builtin_%s_overflow(%s,(int64_t)v,&z)))"):format(p,x)
        .. slow .. "w=(Val)z; } else { " .. flo .. "} " .. d .. "=w;"
    end)
  end
end

-- A branch on an integer has no slow path: only zero is false. (Arithmetic keeps
-- its tag test even on integers: an integer that overflowed 63 bits is boxed.)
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
generate("exit", "A", function(a)
  return "S->out="..a.."; S->F=F; S->M=M; S->r[0]=r0; S->r[1]=r1; S->r[2]=r2; return (uintptr_t)ID;"
end)

return table.concat(out, "\n") .. "\n"
