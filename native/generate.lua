-- Returns the stencils' C source as `header, functions`: a file is the header and any of the functions,
-- so the build can split them across compilers. Each function is a complete preserve_none tail-call
-- function (abi.h). Frame offsets and continuations are undefined symbols, resolved only when copying a
-- stencil.
local NREGS, NFREGS = 9, 8                        -- abi.h, vm.lua
local out = {}
local function emit(s) out[#out + 1] = s end
local header = [=[
#include "abi.h"
extern Handler NEXT, TARGET;
extern char A[], B[], D[], ID[];
#define CELL(base, hole) (*(Val *)((char *)(base) + (uintptr_t)(hole)))
// Prefer laying out TARGET first, leaving NEXT at the end for extraction.
#define TARGET_FIRST(cond) __builtin_expect(!!(cond), 1)
#define TAIL __attribute__((musttail)) return
]=]

-- A word operand is a frame cell (m), a data stack cell (s), a global cell (g) or a register r0 .. r8;
-- a float operand (kind "f") is a float register f0 .. f7, which holds an unboxed double.
local LOCATIONS = { "m", "s", "g" }
for j = 0, NREGS - 1 do LOCATIONS[#LOCATIONS + 1] = tostring(j) end
local FLOATS = {}
for j = 0, NFREGS - 1 do FLOATS[#FLOATS + 1] = tostring(j) end
-- `kinds`: for each operand of the signature, "w" (a word, the default) or "f" (a float register).
local function generate(op, signature, body, kinds)
  local operand = {}
  local function variants(i, suffix)
    if i > #signature then
      local code = body(table.unpack(operand))
      emit(("VM_CC uintptr_t st_%s%s(PARAMS) { %s }"):format(op, suffix, code))
      return
    end
    local hole = signature:sub(i, i)
    if kinds and kinds:sub(i, i) == "f" then
      for _, loc in ipairs(FLOATS) do
        operand[i] = "f" .. loc
        variants(i + 1, suffix .. loc)
      end
      return
    end
    for _, loc in ipairs(LOCATIONS) do
      operand[i] = loc == "m" and ("CELL(F," .. hole .. ")") or loc == "s" and ("CELL(M," .. hole .. ")")
                   or loc == "g" and ("CELL(S," .. hole .. ")") or ("r" .. loc)
      variants(i + 1, suffix .. loc)
    end
  end
  variants(1, "")
end
local function step(name, sig, body, kinds)
  generate(name, sig, function(...) return body(...) .. " TAIL NEXT(ARGS);" end, kinds)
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

-- Unboxed floats (backend.lua): arithmetic on float registers, comparisons into a word, and the two
-- conversions. `unbox` is for a proven number (an integer converts to its nearest double); `box` gives
-- the flonum, or the helper's box for a double outside the flonum range.
for p, o in pairs(float) do
  step("f"..p, "DAB", function(d,a,b) return ("%s=%s%s%s;"):format(d,a,o,b) end, "fff")
end
for p, o in pairs(cmp) do
  step("f"..p, "DAB", function(d,a,b) return ("%s=(%s%s%s)?2:0;"):format(d,a,o,b) end, "wff")
end
step("unbox", "DA", function(d,a) return ("{ double v=0; number_of(%s,&v); %s=v; }"):format(a,d) end, "fw")
step("box", "DA", function(d,a)
  return ("{ Val w; if (!flonum_of(%s,&w)) w=S->box(S,%s); %s=w; }"):format(a,a,d)
end, "wf")

-- The FFI (backend.lua), one stencil of each kind per C type (hir.CTYPES; ptr, cstr and bool are i64,
-- i64 and u8). An int crosses as its 63 bits converted to the C type, a number as a double converted to
-- it; what comes back is converted to an int, or boxed as a float.
--   <t>arg D A   the argument A, as a <t>, into its staging cell D (6 integers, then 8 doubles)
--   <t>cc D      the call of the C function whose address (an int) is in the global cell at offset B,
--                its arguments in the staging area at offset A; its result, a <t>, in D (voidcc: 0)
--   <t>ld D A    D = the <t> at pointer A (an int) plus ID bytes
--   <t>st A B    the <t> at pointer A plus ID bytes = B
local CTYPES = { { "i8", "int8_t" }, { "u8", "uint8_t" }, { "i16", "int16_t" }, { "u16", "uint16_t" },
  { "i32", "int32_t" }, { "u32", "uint32_t" }, { "i64", "int64_t" }, { "u64", "uint64_t" },
  { "f32", "float" }, { "f64", "double" } }
local CALL = "int64_t *gi=(int64_t *)&CELL(S,A); double *gd=(double *)&CELL(S,A)+6; "
  .. "void *fn=(void *)(uintptr_t)(CELL(S,B)>>1); "
local ADDR = "char *p=(char *)(uintptr_t)((int64_t)%s>>1)+(intptr_t)ID; "
local function boxed(d) return ("Val w; if (!flonum_of(r,&w)) w=S->box(S,r); %s=w;"):format(d) end
for _, ct in ipairs(CTYPES) do
  local t, c = ct[1], ct[2]
  if t:sub(1, 1) == "f" then
    local from = "double x=0; number_of(%s,&x); " .. c .. " y=(" .. c .. ")x; "
    step(t.."arg", "DA", function(d,a) return ("{ "..from.."Val w=0; memcpy(&w,&y,sizeof y); %s=w; }"):format(a,d) end)
    local f = t == "f32" and "CFunF" or "CFunD"
    step(t.."cc", "D", function(d) return CALL .. "{ double r=((" .. f .. " *)fn)(CARGS(gi,gd)); " .. boxed(d) .. " }" end)
    step(t.."ld", "DA", function(d,a)
      return ("{ "..ADDR..c.." y; memcpy(&y,p,sizeof y); double r=y; "..boxed(d).." }"):format(a)
    end)
    step(t.."st", "AB", function(a,b) return ("{ "..ADDR..from.."memcpy(p,&y,sizeof y); }"):format(a,b) end)
  else
    step(t.."arg", "DA", function(d,a) return ("%s=(Val)(int64_t)("..c..")((int64_t)%s>>1);"):format(d,a) end)
    step(t.."cc", "D", function(d)
      return CALL .. ("%s=(Val)(int64_t)("..c..")((CFunI *)fn)(CARGS(gi,gd))<<1;"):format(d)
    end)
    step(t.."ld", "DA", function(d,a)
      return ("{ "..ADDR..c.." y; memcpy(&y,p,sizeof y); %s=(Val)(int64_t)y<<1; }"):format(a,d)
    end)
    step(t.."st", "AB", function(a,b)
      return ("{ "..ADDR..c.." y=("..c..")((int64_t)%s>>1); memcpy(p,&y,sizeof y); }"):format(a,b)
    end)
  end
end
step("voidcc", "D", function(d) return CALL .. ("((CFunI *)fn)(CARGS(gi,gd)); %s=0;"):format(d) end)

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
  local save = {}
  for j = 0, NREGS - 1 do save[#save + 1] = ("S->r[%d]=r%d;"):format(j, j) end
  return "S->out="..a.."; S->F=F; S->M=M; "..table.concat(save, " ").." return (uintptr_t)ID;"
end)

return header, out
