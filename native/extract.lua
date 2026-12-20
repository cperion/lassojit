-- Append the stencils of one object to the indexed binary store. Return the number
-- of stencils and how many lost their trailing jump to NEXT. The second
-- argument is the object's `objdump -d -w -z` listing, if it was made already. Reads the compiler's
-- ELF64 function sections directly. No instruction scanning for magic constants: operand locations and
-- control edges are ELF relocations.
local path, listing_path, entries = ...
local file = assert(io.open(path, "rb"))
local obj = file:read("*a"); file:close()
-- Native x86-64 ELF, with zero-based byte offsets into obj.
local function u16(i) return (string.unpack("<I2", obj, i + 1)) end
local function u32(i) return (string.unpack("<I4", obj, i + 1)) end
local function i64(i) return (string.unpack("<i8", obj, i + 1)) end
local function rel32(n) return string.pack("<i4", n) end
assert(obj:sub(1,6) == "\127ELF\2\1" and u16(18) == 62, "expected x86-64 ELF")
local shoff = i64(40)
local stride, count, strings = u16(58), u16(60), u16(62)
local sections = {}
for i = 0, count-1 do
  local p = shoff+stride*i
  sections[i] = { name=u32(p), kind=u32(p+4), off=i64(p+24), size=i64(p+32),
                  link=u32(p+40), info=u32(p+44), stride=i64(p+56), holes={} }
end
local function str(idx, offset) return (string.unpack("z", obj, sections[idx].off + offset + 1)) end
for _, rel in pairs(sections) do
  if rel.kind == 4 then -- SHT_RELA
    local target, symbols = sections[rel.info], sections[rel.link]
    for i = rel.off, rel.off+rel.size-1, rel.stride do
      local pos, kind, sym, add = i64(i), u32(i+8), u32(i+12), i64(i+16)
      local name = str(symbols.link, u32(symbols.off+symbols.stride*sym))
      table.insert(target.holes, { pos, name, add, kind })
    end
  end
end

-- Layout. Instruction boundaries and branch targets come from objdump; holes
-- still come only from relocations. GCC reaches a continuation through a
-- trampoline (`jcc L; jmp TARGET; L:`, or a jump to a trailing `jmp NEXT`).
-- Branches to a trampoline go straight to its continuation, `jcc L; jmp K; L:`
-- becomes `j!cc K`, unreachable bytes go, and every branch is re-encoded rel32.
-- The common path then falls through and `jmp NEXT` ends the stencil.
local listing = {}
do
  local p = listing_path and assert(io.open(listing_path, "rb"))
            or assert(io.popen((os.getenv("OBJDUMP") or "objdump") .. " -d -w -z '" .. path .. "'"))
  local cur
  for line in p:lines() do
    local sec = line:match("^Disassembly of section %.text%.st_(%w+):")
    if sec then cur = {}; listing[sec] = cur
    elseif cur then
      local off, hex, asm = line:match("^%s*(%x+):\t([%x ]+)\t(.*)$")
      if off then
        local n = 0
        for _ in hex:gmatch("%x%x") do n = n + 1 end
        cur[#cur+1] = { off = tonumber(off,16), len = n, mnem = asm:match("^(%S+)"),
                        target = tonumber(asm:match("^j%a+%s+(%x+) <") or "", 16) }
      end
    end
  end
  assert(p:close())
end

local function relayout(name, bytes, holes)
  local ins, at = assert(listing[name], name), {}
  for k, x in ipairs(ins) do at[x.off] = k; x.holes = {} end
  for _, h in ipairs(holes) do
    local owner
    for _, x in ipairs(ins) do if h[1] >= x.off and h[1] < x.off+x.len then owner = x end end
    table.insert(assert(owner, name).holes, h)
  end
  for _, x in ipairs(ins) do
    if x.mnem:match("^j") then
      local b1, b2, cc = bytes:byte(x.off+1), bytes:byte(x.off+2)
      if b1 >= 0x70 and b1 <= 0x7f then cc = b1-0x70
      elseif b1 == 0x0f and b2 >= 0x80 and b2 <= 0x8f then cc = b2-0x80
      else assert(b1 == 0xe9 or b1 == 0xeb, name..": not a direct jump: "..x.mnem) end
      local ext
      for _, h in ipairs(x.holes) do if h[2] == "NEXT" or h[2] == "TARGET" then ext = h[2] end end
      x.br = { cc = cc, ext = ext, to = not ext and assert(ins[at[x.target]], name..": jump into an instruction") }
      if ext then x.holes = {} end
    end
  end
  local function final(x) return x.mnem == "ret" or (x.br and not x.br.cc) end
  -- through trampolines
  for _, x in ipairs(ins) do
    local b = x.br
    while b and b.to and b.to.br and not b.to.br.cc and b.to ~= x do
      b.ext, b.to = b.to.br.ext, b.to.br.to
    end
  end
  -- the reachable instructions, in their order
  local function reachable()
    local live, work = {}, { 1 }
    while #work > 0 do
      local k = table.remove(work)
      if ins[k] and not live[k] then
        live[k] = true
        local x = ins[k]
        if not final(x) then work[#work+1] = k+1 end
        if x.br and x.br.to then work[#work+1] = at[x.br.to.off] end
      end
    end
    local seq = {}
    for k, x in ipairs(ins) do if live[k] then seq[#seq+1] = x end end
    return seq
  end
  local seq = reachable()
  -- jcc L; jmp K; L:  ->  j!cc K
  local changed = true
  while changed do
    changed = false
    for q = 1, #seq-2 do
      local x, y, z = seq[q], seq[q+1], seq[q+2]
      if x.br and x.br.cc and x.br.to == z and y.br and not y.br.cc and y.br.ext then
        x.br = { cc = x.br.cc ~ 1, ext = y.br.ext }
        y.dead = true; changed = true; break
      end
    end
    if changed then
      local keep = {}
      for _, x in ipairs(seq) do if not x.dead then keep[#keep+1] = x end end
      seq = keep
    end
  end
  -- a jump to the next instruction is no jump
  local keep = {}
  for q, x in ipairs(seq) do
    if not (x.br and not x.br.cc and x.br.to and x.br.to == seq[q+1]) then keep[#keep+1] = x end
  end
  seq = keep
  -- Clang can end a conditional tail call with jcc NEXT; jmp TARGET.
  -- Invert it so NEXT is the trailing jump removed during extraction.
  local x, y = seq[#seq - 1], seq[#seq]
  if x and x.br and x.br.cc and x.br.ext == "NEXT" and y.br and not y.br.cc and y.br.ext == "TARGET" then
    x.br.cc, x.br.ext, y.br.ext = x.br.cc ~ 1, "TARGET", "NEXT"
  end
  local pc = 0
  for _, x in ipairs(seq) do
    x.new = pc
    pc = pc + (x.br and (x.br.cc and 6 or 5) or x.len)
  end
  local out, newholes = {}, {}
  for _, x in ipairs(seq) do
    if x.br then
      local size = x.br.cc and 6 or 5
      out[#out+1] = x.br.cc and string.char(0x0f, 0x80+x.br.cc) or "\xe9"
      if x.br.ext then
        out[#out+1] = "\0\0\0\0"
        newholes[#newholes+1] = { x.new+size-4, x.br.ext, -4, 4 }
      else
        assert(x.br.to.new, name..": jump to a removed instruction")
        out[#out+1] = rel32(x.br.to.new - (x.new+size))
      end
    else
      out[#out+1] = bytes:sub(x.off+1, x.off+x.len)
      for _, h in ipairs(x.holes) do newholes[#newholes+1] = { h[1]-x.off+x.new, h[2], h[3], h[4] } end
    end
  end
  return table.concat(out), newholes
end

local KEY_ID = {
  RUNSTATE = 0, LIMIT = 1, GD = 2, GA = 3, GB = 4,
  D = 5, A = 6, B = 7, ID = 8, NEXT = 9, TARGET = 10,
}

local total, stripped = 0, 0
for i = 1, count-1 do
  local s = sections[i]
  local name = str(strings,s.name):match("^%.text%.st_(%w+)$")
  if name then
    local bytes, holes = relayout(name, obj:sub(s.off+1,s.off+s.size), s.holes)
    s.holes = holes
    local seen, keep = {}, {}
    table.sort(s.holes, function(a,b) return a[1]<b[1] end)
    for _, h in ipairs(s.holes) do
      local pos, key, add, kind = table.unpack(h)
      local where = ("%s +%d: %s relocation %d"):format(name,pos,key,kind)
      assert(pos+4 <= #bytes, where)
      seen[key] = true
      if key == "NEXT" or key == "TARGET" then
        local jcc = bytes:byte(pos-1) == 0x0f and bytes:byte(pos) >= 0x80 and bytes:byte(pos) <= 0x8f
        assert((kind == 2 or kind == 4) and add == -4 and (bytes:byte(pos) == 0xe9 or jcc), "not a rel32 transfer: "..where)
        if key == "NEXT" and pos+4 == #bytes then
          bytes = bytes:sub(1,pos-1); stripped = stripped + 1
        else keep[#keep+1] = h end
      else
        assert((key == "RUNSTATE" or key == "LIMIT" or key:match("^G[DAB]$")) and kind == 2 or
               (key == "ID" or key:match("^[DAB]$")) and (kind == 10 or kind == 11), where)
        keep[#keep+1] = h
      end
    end
    assert(seen.NEXT or name == "jump" or name:match("^exit"), "missing tail transfer: "..name)
    assert(not (name == "jump" or name:match("^branch")) or seen.TARGET, name)
    assert(#bytes < 65536 and #keep < 256, name .. ": stencil too large")
    local parts = { string.pack("<s2s2B", name, bytes, #keep) }
    for _, h in ipairs(keep) do
      local kid = assert(KEY_ID[h[2]], name .. ": unknown relocation key " .. h[2])
      parts[#parts + 1] = string.pack("<I2Bi4", h[1], kid, h[3])
    end
    entries[name] = table.concat(parts)
    total = total + 1
  end
end
return total, stripped
