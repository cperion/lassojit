-- The reference semantics: the concrete binding of the HIR's operations, and a plain interpreter over
-- programs. Every JIT result is checked against it.
local hir = require "hir"
local alu = require "alu"

local expand = require "expand"
local SHAPES = hir.SHAPES

local expanded = setmetatable({}, { __mode = "k" })   -- body -> its HIR over the primitives

local reference = {}

-- C (hir.CTYPES), through the native runtime: a value as the runtime takes it for C type t, and back.
local function native() return require "native.runtime" end
-- a number as C's integer types take it, a double truncated (abi.h integer_of)
local function integer(x)
  if alu.kind(x) == "int" then return x end
  local d = x.float
  return alu.integer(d < 0 and math.ceil(d) or math.floor(d)) or 0
end
local function c_in(t, x) return hir.ctype(t).class == "f" and alu.double(x) or integer(x) end
local function c_out(t, r)
  if t == "void" then return 0 end
  return hir.ctype(t).class == "f" and alu.float(r) or alu.int(r)
end

-- Call function `name` of `prog` with `args` and return its result. A function reference is the
-- function's name.
function reference.call(prog, name, args, dbg)
  local frame
  if dbg then dbg.frames = dbg.frames or {} end
  local function pop_frame()
    if dbg and frame then dbg.frames[#dbg.frames] = nil; frame = nil end
  end
  local function run_loop()
  while true do                                  -- a tail call loops here
    local f = prog[name]
    local env = {}
    for i, p in ipairs(f.params) do env[p] = args[i] end
    if dbg then
      frame = {
        fn = name,
        name = (f.debug and f.debug.name) or name,
        file = (f.debug and f.debug.file) or "<hir>",
        line = (f.debug and f.debug.line) or 1,
        env = env,
        debug = f.debug,
        last_line = nil,
      }
      dbg.frames[#dbg.frames + 1] = frame
    end
    local h = {
      lit = function(k) return k end,
      read = function(x) if alu.is(x) then return x end return env[x] or 0 end,
      write = function(s, v) env[s] = v end,
      tag = hir.tag,
      load = function(t, i) return t[i] end,
      store = function(t, i, v) t[i] = v end,
      alloc = function(n) local a = {}; for j = 0, n - 1 do a[j] = 0 end; return a end,
      promote = function(t, i) if i == nil then return t end return t[i] end,
      green = function() end,
      kget = function(name, i, j) local row = SHAPES[name][i]; if j then return row[j] end return row end,
      fref = function(fname) return fname end,
      ffi = function(name, sig, args)
        local types, result = hir.signature(sig)
        local values = {}
        for j, x in ipairs(args) do values[j] = c_in(types[j], x) end
        return c_out(result, native().ccall(assert(native().symbol(name), "no C function " .. name), types, result, values))
      end,
      ralloc = function(n)
        assert(alu.kind(n) == "int" and n >= 0, "negative or non-integer raw allocation")
        return { [hir.TAG] = hir.RAW, [hir.LEN] = n, _raw = native().raw_alloc(n) }
      end,
      rload = function(t, base, off)
        local p = type(base) == "table" and base._raw and native().raw_addr(base._raw) or integer(base)
        return c_out(t, native().cload(t, p + off))
      end,
      rstore = function(t, base, off, v)
        local p = type(base) == "table" and base._raw and native().raw_addr(base._raw) or integer(base)
        native().cstore(t, p + off, c_in(t, v))
      end,
      addr = function(x)
        local p = type(x) == "table" and x._raw and native().raw_addr(x._raw) or integer(x)
        return alu.int(p)
      end,
      smark = function() return 0 end,
      sreset = function() end,
      cstr = function(text) return alu.int(native().cstr(text)) end,
    }
    h.prim = function(p, a, b) return hir.PRIM[p](a, b) end
    h.un = function(p, a) return hir.UN[p](a) end

    -- Run a list. Returns how it ended: "break"/"cont" with a depth, "ret" with a value, or "tail".
    local function exec(list)
      for _, st in ipairs(list) do
        if dbg and st.loc and st.loc ~= frame.last_line then
          frame.line = st.loc
          frame.last_line = st.loc
          dbg.on_line(frame, st.loc, #dbg.frames)
        end
        local op = st[1]
        if hir.MEANING[op] then hir.MEANING[op](h, st)
        elseif op == "if" then
          local how, v = exec(alu.truth(h.read(st[2])) and st[3] or st[4])
          if how then return how, v end
        elseif op == "block" then
          local how, v = exec(st[2])
          if how == "break" then if v > 0 then return how, v - 1 end
          elseif how then return how, v end
        elseif op == "loop" then
          while true do
            local how, v = exec(st[2])
            if how == "break" then if v > 0 then return how, v - 1 end break
            elseif how == "cont" then if v > 0 then return how, v - 1 end
            elseif how then return how, v end
          end
        elseif op == "break" or op == "cont" then return op, st[2] or 0
        elseif op == "ret" then return "ret", h.read(st[2])
        elseif op == "mret" then
          local vs = {}
          for i, x in ipairs(st[2]) do vs[i] = h.read(x) end
          return "mret", vs
        elseif op == "halt" then return "halt", h.read(st[2])
        elseif op == "throw" then error({ __tl_throw = h.read(st[2]) }, 0)
        elseif op == "call" or op == "calli" then
          local a = {}
          for i, x in ipairs(st[4]) do a[i] = h.read(x) end
          local callee = op == "call" and st[3] or h.read(st[3])
          local r, halted = reference.call(prog, callee, a, dbg)
          if halted then return "halt", r end
          env[st[2]] = r
        elseif op == "mcall" or op == "mcalli" then
          local a = {}
          for i, x in ipairs(st[5]) do a[i] = h.read(x) end
          local callee = op == "mcall" and st[4] or h.read(st[4])
          if st.pcall then
            local ok, r, halted, multi = pcall(reference.call, prog, callee, a, dbg)
            if ok then
              if halted then return "halt", r end
              local vals = multi or { r }
              if st[2] then env[st[2]] = alu.int(#vals + 1) end
              if st[3][1] then env[st[3][1]] = alu.TRUE end
              for j = 2, #st[3] do env[st[3][j]] = vals[j - 1] ~= nil and vals[j - 1] or alu.NIL end
            elseif type(r) == "table" and r.__tl_throw ~= nil then
              if st[2] then env[st[2]] = alu.int(2) end
              if st[3][1] then env[st[3][1]] = alu.FALSE end
              if st[3][2] then env[st[3][2]] = r.__tl_throw end
              for j = 3, #st[3] do env[st[3][j]] = alu.NIL end
            else
              error(r, 0)
            end
          else
            local r, halted, multi = reference.call(prog, callee, a, dbg)
            if halted then return "halt", r end
            local vals = multi or { r }
            if st[2] then env[st[2]] = alu.int(#vals) end
            for j, d in ipairs(st[3]) do env[d] = vals[j] or alu.int(0) end
          end
        elseif op == "tail" then
          local a = {}
          for i, x in ipairs(st[3]) do a[i] = h.read(x) end
          return "tail", { st[2], a }
        elseif op == "taili" then
          local a = {}
          for i, x in ipairs(st[3]) do a[i] = h.read(x) end
          return "tail", { h.read(st[2]), a }
        else error("reference: " .. op) end
      end
    end
    expanded[f.body] = expanded[f.body] or (f.expanded and f.body or expand.list(f.body))
    local how, v = exec(expanded[f.body])
    if how == "tail" then
      pop_frame()
      name, args = v[1], v[2]
    elseif how == "mret" then
      pop_frame()
      return v[1] or alu.int(0), false, v
    else
      pop_frame()
      return v, how == "halt"
    end
  end
  end
  if not dbg then return run_loop() end
  local ok, r, halted, multi = pcall(run_loop)
  pop_frame()
  if not ok then error(r, 0) end
  return r, halted, multi
end

return reference
