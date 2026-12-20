-- Returns the stencils' C source as `header, functions`: a file is the header and any of the functions,
-- so the build can split them across compilers. Each function is a complete preserve_none tail-call
-- function (abi.h). Frame offsets and continuations are undefined symbols, resolved only when copying a
-- stencil.
local NREGS, NFREGS = 8, 8
local temps = { a = "t0", b = "t1", c = "t2" }
local out = {}
local function emit(s) out[#out + 1] = s end
local header = [=[
#include "abi.h"
extern Handler NEXT, TARGET;
extern State *RUNSTATE;
#define S RUNSTATE
extern Val *LIMIT;
extern Val GA[], GB[], GD[];
extern char A[], B[], D[], ID[];
#define CELL(base, hole) (*(Val *)((char *)(base) + (uintptr_t)(hole)))
// Prefer laying out TARGET first, leaving NEXT at the end for extraction.
#define TARGET_FIRST(cond) __builtin_expect(!!(cond), 1)
#define TAIL __attribute__((musttail)) return
]=]

local LOCATIONS = { "s", "g", "a", "b", "c" }
for j = 0, NREGS - 1 do LOCATIONS[#LOCATIONS + 1] = tostring(j) end
local FLOATS = {}
for j = 0, NFREGS - 1 do FLOATS[#FLOATS + 1] = tostring(j) end
-- w: word, f: XMM, d: proven numeric input (XMM, FLOAT bits, or INT).
local function generate(op, signature, body, kinds)
  local operand = {}
  local function variants(i, suffix)
    if i > #signature then
      local code = body(table.unpack(operand))
      if not code then return end
      emit(("VM_CC uintptr_t st_%s%s(PARAMS) { %s }"):format(op, suffix, code))
      return
    end
    local hole = signature:sub(i, i)
    local kind = kinds and kinds:sub(i, i)
    if kind == "f" or kind == "d" then
      for _, loc in ipairs(FLOATS) do
        operand[i] = "f" .. loc
        variants(i + 1, suffix .. (kind == "d" and "x" or "") .. loc)
      end
      if kind == "f" then return end
    end
    for _, loc in ipairs(LOCATIONS) do
      local value = loc == "s" and ("CELL(fp," .. hole .. ")")
                    or loc == "g" and ("G" .. hole .. "[0]") or temps[loc] or ("r" .. loc)
      if kind == "d" then
        -- Two INT operands use word arithmetic, except for division.
        if i == 1 or (i == 2 and #signature == 3) or suffix:sub(-2, -2) ~= "i" or op:sub(-3) == "div" then
          operand[i] = "(double)int_value(" .. value .. ")"
          variants(i + 1, suffix .. "i" .. loc)
        end
        value = "double_value(" .. value .. ")"
      end
      operand[i] = value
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
-- Immix bump-pointer fast path (objects <= 128 B); slow path saves live word registers and
-- passes safepoint metadata packed in ID = (extent << 11) | mask (docs/MEMORY.md §2.2).
step("alloc", "DA", function(d,a)
  return "{ Val _len="..a.."; int32_t _n=int_value(_len);"
    .. " size_t _c=_n ? (size_t)_n : S->fields;"
    .. " size_t _bytes=sizeof(Box)+(HEADER_WORDS+_c)*sizeof(Val);"
    .. " char *_p=S->cur;"
    .. " if (__builtin_expect(is_int(_len) && _n>=0 && _bytes<=128 && (uintptr_t)S->limit-(uintptr_t)_p>=_bytes, 1)) {"
    .. " S->cur=_p+_bytes; Box *_b=(Box *)_p;"
    .. " _b->size=(uint32_t)_c; _b->mark=0; _b->flags=0; _b->pad=0;"
    .. " Val _z=mkint(0); __asm__ volatile(\"\" : \"+r\"(_z));"
    .. " for (size_t _i=0; _i<HEADER_WORDS+_c; ++_i) _b->words[_i]=_z;"
    .. " "..d.."=pointer(_b);"
    .. " } else {"
    .. " S->r[0]=r0; S->r[1]=r1; S->r[2]=r2; S->r[3]=r3; S->r[4]=r4; S->r[5]=r5; S->r[6]=r6; S->r[7]=r7;"
    .. " S->t[0]=t0; S->t[1]=t1; S->t[2]=t2;"
    .. " uint32_t _id=(uint32_t)(uintptr_t)ID;"
    .. " "..d.."=S->alloc_slow(S,fp,_len,_id>>11,_id&0x7ffu);"
    .. " } }"
end)
step("ralloc", "DA", function(d,a)
  return "{ Val _len="..a.."; int32_t _n=int_value(_len);"
    .. " size_t _raw=((size_t)_n+7u)&~(size_t)7u;"
    .. " size_t _bytes=sizeof(Box)+HEADER_WORDS*sizeof(Val)+_raw;"
    .. " char *_p=S->cur;"
    .. " if (__builtin_expect(is_int(_len) && _n>=0 && _bytes<=128 && (uintptr_t)S->limit-(uintptr_t)_p>=_bytes, 1)) {"
    .. " S->cur=_p+_bytes; Box *_b=(Box *)_p;"
    .. " _b->size=(uint32_t)_n; _b->mark=0; _b->flags=BOX_RAW; _b->pad=0;"
    .. " Val *_pay=payload(_b); _pay[-1]=mkint(RAW); _pay[-2]=mkint(0); _pay[-3]=mkint(0); _pay[-4]=_len;"
    .. " uint64_t _z=0; __asm__ volatile(\"\" : \"+r\"(_z));"
    .. " for (size_t _i=0; _i<_raw/8; ++_i) _pay[_i]=_z;"
    .. " "..d.."=pointer(_b);"
    .. " } else {"
    .. " S->r[0]=r0; S->r[1]=r1; S->r[2]=r2; S->r[3]=r3; S->r[4]=r4; S->r[5]=r5; S->r[6]=r6; S->r[7]=r7;"
    .. " S->t[0]=t0; S->t[1]=t1; S->t[2]=t2;"
    .. " uint32_t _id=(uint32_t)(uintptr_t)ID;"
    .. " "..d.."=S->ralloc_slow(S,fp,_len,_id>>11,_id&0x7ffu);"
    .. " } }"
end)
step("addr", "DA", function(d,a)
  return d.."=mknumber((int64_t)(uintptr_t)raw_base("..a.."));"
end)
-- Scope-stack (S0, S1) bump-pointer allocation and mark/reset stencils (docs/MEMORY.md §3).
for sidx = 0, 1 do
  local flag = sidx == 0 and "BOX_S0" or "BOX_S1"
  local sc = ("S->scope[%d]"):format(sidx)
  step("salloc"..sidx, "DA", function(d,a)
    return "{ Val _len="..a.."; int32_t _n=int_value(_len);"
      .. " size_t _c=_n ? (size_t)_n : S->fields;"
      .. " size_t _bytes=sizeof(Box)+(HEADER_WORDS+_c)*sizeof(Val);"
      .. " char *_p="..sc..".cur;"
      .. " if (__builtin_expect(is_int(_len) && _n>=0 && _bytes<=128 && (uintptr_t)"..sc..".limit-(uintptr_t)_p>=_bytes, 1)) {"
      .. " "..sc..".cur=_p+_bytes; Box *_b=(Box *)_p;"
      .. " _b->size=(uint32_t)_c; _b->mark=0; _b->flags="..flag.."; _b->pad=0;"
      .. " Val _z=mkint(0); __asm__ volatile(\"\" : \"+r\"(_z));"
      .. " for (size_t _i=0; _i<HEADER_WORDS+_c; ++_i) _b->words[_i]=_z;"
      .. " "..d.."=pointer(_b);"
      .. " } else { "..d.."=S->salloc_slow(S,"..sidx..",_len); } }"
  end)
  step("sralloc"..sidx, "DA", function(d,a)
    return "{ Val _len="..a.."; int32_t _n=int_value(_len);"
      .. " size_t _raw=((size_t)_n+7u)&~(size_t)7u;"
      .. " size_t _bytes=sizeof(Box)+HEADER_WORDS*sizeof(Val)+_raw;"
      .. " char *_p="..sc..".cur;"
      .. " if (__builtin_expect(is_int(_len) && _n>=0 && _bytes<=128 && (uintptr_t)"..sc..".limit-(uintptr_t)_p>=_bytes, 1)) {"
      .. " "..sc..".cur=_p+_bytes; Box *_b=(Box *)_p;"
      .. " _b->size=(uint32_t)_n; _b->mark=0; _b->flags="..flag.."|BOX_RAW; _b->pad=0;"
      .. " Val *_pay=payload(_b); _pay[-1]=mkint(RAW); _pay[-2]=mkint(0); _pay[-3]=mkint(0); _pay[-4]=_len;"
      .. " uint64_t _z=0; __asm__ volatile(\"\" : \"+r\"(_z));"
      .. " for (size_t _i=0; _i<_raw/8; ++_i) _pay[_i]=_z;"
      .. " "..d.."=pointer(_b);"
      .. " } else { "..d.."=S->sralloc_slow(S,"..sidx..",_len); } }"
  end)
  step("smark"..sidx, "D", function(d)
    return d.."=mknumber((int64_t)("..sc..".base_offset+(size_t)("..sc..".cur-"..sc..".slab_start)));"
  end)
  step("sreset"..sidx, "A", function(a)
    return "{ size_t _m=(size_t)integer_of("..a..");"
      .. " if (__builtin_expect(!S->audit && _m>="..sc..".base_offset && "..sc..".slab!=NULL, 1)) {"
      .. " "..sc..".cur="..sc..".slab_start+(_m-"..sc..".base_offset);"
      .. " } else { S->scope_reset(S,"..sidx..",_m); } }"
  end)
end
step("load", "DAB", function(d,a,b) return d.."=payload(box("..a.."))[int_value("..b..")];" end)
step("store", "DAB", function(d,a,b) return "payload(box("..d.."))[int_value("..a..")]="..b..";" end)
-- Fixed fields, including header words, use a patched byte displacement.
local function field(o) return "CELL(payload(box("..o..")),ID)" end
step("field", "DA", function(d,a) return d.."="..field(a)..";" end)
step("fieldf", "DA", function(d,a) return d.."=double_value("..field(a)..");" end, "fw")
step("put", "AB", function(a,b) return field(a).."="..b..";" end)
step("putf", "AB", function(a,b) return field(a).."=mkdouble("..b..");" end, "wf")

-- Arithmetic on two ints, which the library proved them (expand.lua). A result that is not an INT is
-- the exact one as a double (+ -; * is the nearest): `__builtin_*_overflow` says when. % is floored,
-- its divisor not zero (checked too). A comparison gives 1 or 0. ieq and ine compare any two words:
-- by identity, an operand that is not a number.
local cmp = { lt="<", le="<=", eq="==", ne="!=" }
local float = { add="+", sub="-", mul="*", div="/" }
local HEAD = "int32_t x=int_value(%s), y=int_value(%s); "
-- A comparison consumed only by control goes directly from flags to a
-- continuation. Both senses are needed when the linker flips a tail.
local function transfer(cond, sense)
  if sense == "" then cond = "!("..cond..")" end
  return "if (TARGET_FIRST("..cond..")) { TAIL TARGET(ARGS); } TAIL NEXT(ARGS);"
end
for _, sense in ipairs { "", "t" } do
  generate("branchint"..sense, "A", function(a) return transfer("is_int("..a..")", sense) end)
  generate("branchfloat"..sense, "A", function(a) return transfer("is_double("..a..")", sense) end)
  generate("branchtable"..sense, "A", function(a) return transfer("is_ptr("..a..") && payload(box("..a.."))[-1]==mkint(TABLE)", sense) end)
  generate("branchnonneg"..sense, "A", function(a) return transfer("int_value("..a..")>=0", sense) end)
end
for p, o in pairs(cmp) do
  for _, sense in ipairs { "", "t" } do
    generate("branchi"..p..sense, "AB", function(a,b)
      if a == b then return end -- constant comparison: no conditional edge
      local identity = p == "eq" or p == "ne"
      local cond = identity and a..o..b or "int_value("..a..")"..o.."int_value("..b..")"
      return transfer(cond, sense)
    end)
    generate("branchf"..p..sense, "AB", function(a,b)
      if p == "lt" and a == b then return end
      return transfer(a..o..b, sense)
    end, "dd")
  end
end
for p, o in pairs(cmp) do
  if p == "eq" or p == "ne" then
    step("i"..p, "DAB", function(d,a,b)
      if a == b then return d.."=mkint("..(p == "eq" and "1" or "0")..");" end
      return ("%s=mkint(%s%s%s);"):format(d,a,o,b)
    end)
  else
    step("i"..p, "DAB", function(d,a,b) return (HEAD.."%s=mkint(x%sy);"):format(a,b,d,o) end)
  end
end
for p, o in pairs { add = "+", sub = "-", mul = "*" } do
  step("i"..p, "DAB", function(d,a,b)
    return (HEAD.."int32_t r; %s=__builtin_%s_overflow(x,y,&r) ? mkdouble((double)x%s(double)y) : mkint(r);"):format(a,b,d,p,o)
  end)
end
-- A proven in-range INT result needs no overflow edge.
step("offset", "DA", function(d,a)
  return d.."=mkint((int32_t)((uint32_t)"..a.."+(uint32_t)(uintptr_t)ID));"
end)
step("imod", "DAB", function(d,a,b)
  return (HEAD.."int32_t r=0; if (y != -1) { r=x%%y; if (r != 0 && (r^y) < 0) r+=y; } %s=mkint(r);"):format(a,b,d)
end)

-- Each arithmetic stencil accepts XMM, literal, word register or frame
-- operands directly. Clang owns conversion temporaries, not the VM bank.
for p, o in pairs(float) do
  step("f"..p, "DAB", function(d,a,b) return ("%s=%s%s%s;"):format(d,a,o,b) end, "fdd")
  step("boxed"..p, "DAB", function(d,a,b) return ("%s=mkdouble(%s%s%s);"):format(d,a,o,b) end, "wdd")
end
for p, fn in pairs { sqrt = "__builtin_sqrt", abs = "fast_fabs", floor = "__builtin_floor", ceil = "__builtin_ceil" } do
  step("f"..p, "DA", function(d,a) return ("%s=%s(%s);"):format(d,fn,a) end, "fd")
  step("boxed"..p, "DA", function(d,a) return ("%s=mkdouble(%s(%s));"):format(d,fn,a) end, "wd")
end
for p, o in pairs(cmp) do
  step("f"..p, "DAB", function(d,a,b) return ("%s=mkint(%s%s%s);"):format(d,a,o,b) end, "wdd")
end
-- a word PE proved a FLOAT: its bits are the double
step("unboxd", "DA", function(d,a) return ("%s=double_value(%s);"):format(d,a) end, "fw")
step("fmov", "DA", function(d,a) return ("%s=%s;"):format(d,a) end, "ff")
step("box", "DA", function(d,a) return ("%s=mkdouble(%s);"):format(d,a) end, "wf")
-- Dynamic pointer + INT byte offset for unfused raw loads/stores.
step("addp", "DA", function(d,a)
  return ("{ double _x=0; number_of(%s,&_x); %s=mkdouble(_x+(double)int_value(%s)); }"):format(d,d,a)
end)

-- The FFI (backend.lua), one stencil of each kind per C type (hir.CTYPES; ptr, cstr and bool are i64,
-- i64 and u8). A number crosses converted to the C type (a double truncated to an integer type); what
-- comes back is an INT if it is one, else a FLOAT.
--   <t>arg D A   the argument A, as a <t>, into its staging cell D (6 integers, then 8 doubles)
--   <t>cc D      the call of the C function whose address (an int) is in the global cell at offset B,
--                its arguments in the staging area at offset A; its result, a <t>, in D (voidcc: 0)
--   <t>ld D A    D = the <t> at pointer A (an int) plus ID bytes
--   <t>st A B    the <t> at pointer A plus ID bytes = B
local CTYPES = { { "i8", "int8_t" }, { "u8", "uint8_t" }, { "i16", "int16_t" }, { "u16", "uint16_t" },
  { "i32", "int32_t" }, { "u32", "uint32_t" }, { "i64", "int64_t" }, { "u64", "uint64_t" },
  { "f32", "float" }, { "f64", "double" } }
local CALL = "int64_t *gi=(int64_t *)GA; double *gd=(double *)(GA+6); "
  .. "void *fn=(void *)(uintptr_t)integer_of(GB[0]); "
local ADDR = "char *p=raw_base(%s)+(intptr_t)ID; "
local function boxed(d) return ("%s=mkdouble(r);"):format(d) end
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
    if t == "f64" then
      step("f64ldx", "DA", function(d,a) return ("{ "..ADDR.."double y; memcpy(&y,p,sizeof y); %s=y; }"):format(a,d) end, "fw")
      step("f64stx", "AB", function(a,b) return ("{ "..ADDR.."double y=%s; memcpy(p,&y,sizeof y); }"):format(a,b) end, "wf")
    end
  else
    step(t.."arg", "DA", function(d,a) return ("%s=(Val)(int64_t)("..c..")integer_of(%s);"):format(d,a) end)
    step(t.."cc", "D", function(d)
      return CALL .. ("%s=mknumber((int64_t)("..c..")((CFunI *)fn)(CARGS(gi,gd)));"):format(d)
    end)
    step(t.."ld", "DA", function(d,a)
      return ("{ "..ADDR..c.." y; memcpy(&y,p,sizeof y); %s=mknumber((int64_t)y); }"):format(a,d)
    end)
    step(t.."st", "AB", function(a,b)
      return ("{ "..ADDR..c.." y=("..c..")integer_of(%s); memcpy(p,&y,sizeof y); }"):format(a,b)
    end)
  end
end
-- Fast scaled element-indexed stencils for proven RAW buffers (typed grows: u8, i32, f64).
step("u8ld1", "DAB", function(d,a,b) return d.."=mkint(((uint8_t *)payload(box("..a..")))[int_value("..b..")]);" end)
step("u8st1", "DAB", function(d,a,b) return "((uint8_t *)payload(box("..d..")))[int_value("..a..")]=(uint8_t)int_value("..b..");" end)
step("i32ld4", "DAB", function(d,a,b) return d.."=mkint(((int32_t *)payload(box("..a..")))[int_value("..b..")]);" end)
step("i32st4", "DAB", function(d,a,b) return "((int32_t *)payload(box("..d..")))[int_value("..a..")]=int_value("..b..");" end)
step("f64ld8", "DAB", function(d,a,b) return d.."=mkdouble(((double *)payload(box("..a..")))[int_value("..b..")]);" end)
step("f64st8", "DAB", function(d,a,b) return "((double *)payload(box("..d..")))[int_value("..a..")]=double_value("..b..");" end)
step("f64ld8x", "DAB", function(d,a,b) return d.."=((double *)payload(box("..a..")))[int_value("..b..")];" end, "fww")
step("f64st8x", "DAB", function(d,a,b) return "((double *)payload(box("..d..")))[int_value("..a..")]="..b..";" end, "wwf")
step("voidcc", "D", function(d) return CALL .. ("((CFunI *)fn)(CARGS(gi,gd)); %s=mkint(0);"):format(d) end)

-- A branch on an INT: only zero is false.
generate("branchi", "A", function(a)
  return "if (__builtin_expect(int_value("..a..") == 0, 0)) { TAIL TARGET(ARGS); } TAIL NEXT(ARGS);"
end)

-- LIMIT is adjacent to the code, so the fast path doesn't load State.
step("bumpfp", "", function() return "fp=(Val *)((char *)fp+(intptr_t)ID);" end)
step("ensurefp", "", function()
  return "if ((uintptr_t)fp+(uintptr_t)ID > (uintptr_t)LIMIT) fp=S->grow(S,fp,(size_t)ID);"
end)
generate("jump", "", function() return "TAIL TARGET(ARGS);" end)
generate("branch", "A", function(a)
  return "if (TARGET_FIRST(!truth("..a.."))) { TAIL TARGET(ARGS); } TAIL NEXT(ARGS);"
end)
-- The same branches the other way round, to TARGET when the condition holds: an `if` laid out with
-- its else arm first (backend.flip).
generate("branchit", "A", function(a)
  return "if (__builtin_expect(int_value("..a..") != 0, 0)) { TAIL TARGET(ARGS); } TAIL NEXT(ARGS);"
end)
generate("brancht", "A", function(a)
  return "if (TARGET_FIRST(truth("..a.."))) { TAIL TARGET(ARGS); } TAIL NEXT(ARGS);"
end)
generate("exit", "A", function(a)
  local save = {}
  for j = 0, NREGS - 1 do save[#save + 1] = ("S->r[%d]=r%d;"):format(j, j) end
  for j = 0, 2 do save[#save + 1] = ("S->t[%d]=t%d;"):format(j, j) end
  for j = 0, NFREGS - 1 do save[#save + 1] = ("S->f[%d]=f%d;"):format(j, j) end
  return "S->out="..a.."; S->fp=fp; "..table.concat(save, " ").." return (uintptr_t)ID;"
end)

return header, out
