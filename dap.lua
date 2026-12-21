-- Zero-drift Debug Adapter Protocol (DAP) debugger for TealJIT.
--
-- Runs the program's exact HIR via `reference.call` inside a Lua coroutine with line hooks
-- mapped straight back to `.tul` / `.tl` / `.lua` lines, formatting strict Teal records from
-- their `rec_layouts` slot maps.
--
--   lua tealjit.lua dap
local alu = require "alu"
local hir = require "hir"
local teal = require "teal"
local reference = require "reference"
local lsp = require "lsp"
local json = lsp.json

local dap = {}

local function basename(p) return (p or ""):match("([^/\\]+)$") or p end

local function raw_to_lua(v, rec_layouts)
  if alu.is(v) then
    local k = alu.kind(v)
    if k == "nil" then return nil
    elseif k == "bool" then return v.bool
    elseif k == "float" then return v.float
    else return v end
  end
  if type(v) == "table" then
    local sh = v[hir.SHAPE]
    local layout = rec_layouts and sh and rec_layouts[sh]
    if layout and layout.fields then
      return setmetatable({}, {
        __index = function(_, key)
          local sl = layout.slots and layout.slots[key]
          if sl ~= nil then return raw_to_lua(v[sl], rec_layouts) end
          return nil
        end,
      })
    end
  end
  return v
end

local function format_value(v, rec_layouts, seen)
  if v == nil then return "nil", "nil", nil end
  if alu.is(v) then
    local k = alu.kind(v)
    if k == "nil" then return "nil", "nil", nil
    elseif k == "bool" then return v.bool and "true" or "false", "boolean", nil
    elseif k == "float" then return alu.show(v), "number", nil
    else return tostring(v), "integer", nil end
  end
  if type(v) == "table" then
    seen = seen or {}
    if seen[v] then return "<cycle>", "table", nil end
    seen[v] = true
    local sh = v[hir.SHAPE]
    local layout = rec_layouts and sh and rec_layouts[sh]
    if layout then
      local parts, kids = {}, {}
      if layout.is_tuple then
        for i = 1, (layout.count or 0) do
          local fv = v[i - 1]
          local fs = format_value(fv, rec_layouts, seen)
          parts[#parts + 1] = fs
          kids[#kids + 1] = { name = "[" .. i .. "]", raw = fv }
        end
        seen[v] = nil
        return "(" .. table.concat(parts, ", ") .. ")", "tuple", kids
      end
      for _, fname in ipairs(layout.fields or {}) do
        local sl = layout.slots[fname]
        local fv = v[sl]
        local fs = format_value(fv, rec_layouts, seen)
        parts[#parts + 1] = fname .. " = " .. fs
        kids[#kids + 1] = { name = fname, raw = fv }
      end
      seen[v] = nil
      return "{ " .. table.concat(parts, ", ") .. " }", layout.name or "record", kids
    end
    if v[hir.TAG] == hir.GROW then
      local n = v[hir.LEN] or 0
      local buf = v[hir.GROW_BUF]
      if type(buf) == "table" and (v[hir.KIND] == hir.G_VAL or v[hir.KIND] == nil) then
        local parts, kids = {}, {}
        for i = 0, math.min(n - 1, 15) do
          local fv = buf[i]
          parts[#parts + 1] = format_value(fv, rec_layouts, seen)
          kids[#kids + 1] = { name = "[" .. (i + 1) .. "]", raw = fv }
        end
        if n > 16 then parts[#parts + 1] = "..." end
        seen[v] = nil
        return "[" .. table.concat(parts, ", ") .. "]", "array", kids
      end
      seen[v] = nil
      return ("<grow len=%d>"):format(n), "grow", nil
    end
    seen[v] = nil
    return "<table>", "table", nil
  end
  return tostring(v), type(v), nil
end

function dap.new_session(src, filename, args, opts)
  opts = opts or {}
  local prog, order, info = teal.program(src, filename, {
    debug = true,
    search_dirs = opts.search_dirs,
    lua = opts.lua,
  })
  local rec_layouts = info and info.rec_layouts or {}
  local breakpoints = {}
  local mode = opts.stop_on_entry and "entry" or "continue"
  local step_depth = 0
  local ref_next = 1
  local ref_kids = {}
  local terminated = false
  local last_result = nil

  local sess = {
    filename = info and info.filename or filename,
    prog = prog,
    order = order,
    info = info,
  }

  local dbg = { frames = {} }
  function dbg.on_line(frame, line, depth)
    local should_stop, reason = false, nil
    if mode == "entry" then
      should_stop, reason = true, "entry"
    elseif mode == "stepIn" then
      should_stop, reason = true, "step"
    elseif mode == "next" and depth <= step_depth then
      should_stop, reason = true, "step"
    elseif mode == "stepOut" and depth < step_depth then
      should_stop, reason = true, "step"
    else
      local fset = breakpoints[frame.file] or breakpoints[basename(frame.file)] or breakpoints["*"]
      if fset and fset[line] then
        should_stop, reason = true, "breakpoint"
      end
    end
    if should_stop then
      coroutine.yield({ event = "stopped", reason = reason, file = frame.file, line = line, depth = depth })
    end
  end

  local co = coroutine.create(function()
    local r = reference.call(prog, "main", args or {}, dbg)
    return r
  end)

  local function drive()
    if terminated then return { event = "terminated", result = last_result } end
    ref_next = 1
    ref_kids = {}
    local ok, val = coroutine.resume(co)
    if not ok then
      terminated = true
      return { event = "terminated", error = tostring(val) }
    end
    if coroutine.status(co) == "dead" then
      terminated = true
      last_result = val
      return { event = "terminated", result = val }
    end
    return val
  end

  function sess:set_breakpoints(file, lines)
    local s = {}
    for _, l in ipairs(lines or {}) do s[l] = true end
    local key = file or "*"
    breakpoints[key] = s
    if file then breakpoints[basename(file)] = s end
    return lines or {}
  end

  function sess:start()
    return drive()
  end

  function sess:continue()
    mode = "continue"
    return drive()
  end

  function sess:step_in()
    mode = "stepIn"
    return drive()
  end

  function sess:step_over()
    mode = "next"
    step_depth = #dbg.frames
    return drive()
  end

  function sess:step_out()
    mode = "stepOut"
    step_depth = #dbg.frames
    return drive()
  end

  function sess:stack_trace()
    local out = {}
    for i = #dbg.frames, 1, -1 do
      local f = dbg.frames[i]
      out[#out + 1] = { id = i, name = f.name, file = f.file, line = f.line }
    end
    return out
  end

  function sess:locals(frame_id)
    local f = dbg.frames[frame_id or #dbg.frames]
    if not f then return {} end
    local out, seen = {}, {}
    local vmap = f.debug and f.debug.vars or {}
    local entries = {}
    for hvar, vmeta in pairs(vmap) do
      if vmeta.name and vmeta.name:sub(1, 1) ~= "_" and f.env[hvar] ~= nil then
        entries[#entries + 1] = { hvar = hvar, name = vmeta.name, type_str = vmeta.type_str }
      end
    end
    table.sort(entries, function(a, b) return a.name < b.name end)
    for _, e in ipairs(entries) do
      if not seen[e.name] then
        seen[e.name] = true
        local raw = f.env[e.hvar]
        local str, ty, kids = format_value(raw, rec_layouts)
        local ref = 0
        if kids and #kids > 0 then
          ref = ref_next; ref_next = ref_next + 1
          ref_kids[ref] = kids
        end
        out[#out + 1] = { name = e.name, value = str, type = e.type_str or ty, raw = raw, ref = ref }
      end
    end
    return out
  end

  function sess:children(ref)
    local kids = ref_kids[ref] or {}
    local out = {}
    for _, k in ipairs(kids) do
      local str, ty, sub = format_value(k.raw, rec_layouts)
      local r = 0
      if sub and #sub > 0 then
        r = ref_next; ref_next = ref_next + 1
        ref_kids[r] = sub
      end
      out[#out + 1] = { name = k.name, value = str, type = ty, raw = k.raw, ref = r }
    end
    return out
  end

  function sess:evaluate(expr_str, frame_id)
    local env_tbl = {}
    for _, loc in ipairs(self:locals(frame_id)) do
      env_tbl[loc.name] = raw_to_lua(loc.raw, rec_layouts)
    end
    local fn, lerr = load("return " .. expr_str, "=dap_eval", "t", env_tbl)
    if not fn then return nil, lerr end
    local ok, res = pcall(fn)
    if not ok then return nil, tostring(res) end
    return res, nil
  end

  return sess
end

--------------------------------------------------------------------------------
-- DAP JSON-RPC Server
--------------------------------------------------------------------------------
function dap.new_server(opts)
  opts = opts or {}
  local seq = 0
  local session = nil
  local pending_bps = {}
  local srv = {}

  local function next_seq() seq = seq + 1; return seq end
  local function reply(req, body, success, message)
    return {
      seq = next_seq(),
      type = "response",
      request_seq = req.seq,
      command = req.command,
      success = success ~= false,
      message = message,
      body = body,
    }
  end
  local function event(name, body)
    return { seq = next_seq(), type = "event", event = name, body = body or {} }
  end
  local function emit_drive_events(out, res)
    if not res then return end
    if res.event == "stopped" then
      out[#out + 1] = event("stopped", { reason = res.reason, threadId = 1 })
    elseif res.event == "terminated" then
      if res.result ~= nil then
        out[#out + 1] = event("output", { category = "stdout", output = alu.show(res.result) .. "\n" })
      elseif res.error then
        out[#out + 1] = event("output", { category = "stderr", output = tostring(res.error) .. "\n" })
      end
      out[#out + 1] = event("terminated", {})
    end
  end

  function srv:handle(req)
    local cmd, a = req.command, req.arguments or {}
    local out = {}
    if cmd == "initialize" then
      out[#out + 1] = reply(req, {
        supportsConfigurationDoneRequest = true,
        supportsEvaluateForHovers = true,
      })
      out[#out + 1] = event("initialized", {})
    elseif cmd == "launch" then
      local src, fname = a.source, a.program or "<dap>.tul"
      if not src and a.program then
        local f = io.open(a.program, "rb")
        if not f then
          out[#out + 1] = reply(req, nil, false, "cannot open " .. a.program)
          return out
        end
        src = f:read("*a"); f:close()
      end
      local args = {}
      for _, av in ipairs(a.args or {}) do
        if type(av) == "number" then args[#args + 1] = (math.type(av) == "float") and alu.float(av) or av
        elseif type(av) == "boolean" then args[#args + 1] = alu.bool(av)
        else args[#args + 1] = av end
      end
      local ok, s = pcall(dap.new_session, src, fname, args, {
        stop_on_entry = a.stopOnEntry,
        search_dirs = a.searchDirs or opts.search_dirs,
        lua = a.lua,
      })
      if not ok then
        out[#out + 1] = reply(req, nil, false, tostring(s))
        return out
      end
      session = s
      for file, lines in pairs(pending_bps) do session:set_breakpoints(file, lines) end
      out[#out + 1] = reply(req, {})
    elseif cmd == "setBreakpoints" then
      local file = a.source and a.source.path or "*"
      local lines = {}
      for _, bp in ipairs(a.breakpoints or {}) do lines[#lines + 1] = bp.line end
      pending_bps[file] = lines
      if session then session:set_breakpoints(file, lines) end
      local verified = json.array()
      for _, l in ipairs(lines) do verified[#verified + 1] = { verified = true, line = l } end
      out[#out + 1] = reply(req, { breakpoints = verified })
    elseif cmd == "configurationDone" then
      out[#out + 1] = reply(req, {})
      if session then emit_drive_events(out, session:start()) end
    elseif cmd == "threads" then
      out[#out + 1] = reply(req, { threads = json.array({ { id = 1, name = "main" } }) })
    elseif cmd == "stackTrace" then
      local frames = json.array()
      if session then
        for _, f in ipairs(session:stack_trace()) do
          frames[#frames + 1] = {
            id = f.id, name = f.name, line = f.line, column = 1,
            source = { name = basename(f.file), path = f.file },
          }
        end
      end
      out[#out + 1] = reply(req, { stackFrames = frames, totalFrames = #frames })
    elseif cmd == "scopes" then
      local fid = a.frameId or 1
      out[#out + 1] = reply(req, {
        scopes = json.array({
          { name = "Locals", variablesReference = fid * 1000, expensive = false },
        }),
      })
    elseif cmd == "variables" then
      local ref = a.variablesReference or 0
      local vars = json.array()
      if session then
        local list = (ref >= 1000) and session:locals(math.floor(ref / 1000)) or session:children(ref)
        for _, v in ipairs(list) do
          vars[#vars + 1] = {
            name = v.name, value = v.value, type = v.type,
            variablesReference = v.ref or 0,
          }
        end
      end
      out[#out + 1] = reply(req, { variables = vars })
    elseif cmd == "evaluate" then
      if not session then
        out[#out + 1] = reply(req, nil, false, "no session")
      else
        local val, err = session:evaluate(a.expression or "", a.frameId)
        if err then
          out[#out + 1] = reply(req, nil, false, err)
        else
          local s = (val == nil) and "nil" or (alu.is(val) and alu.show(val) or tostring(val))
          out[#out + 1] = reply(req, { result = s, type = type(val), variablesReference = 0 })
        end
      end
    elseif cmd == "continue" then
      out[#out + 1] = reply(req, { allThreadsContinued = true })
      if session then emit_drive_events(out, session:continue()) end
    elseif cmd == "next" then
      out[#out + 1] = reply(req, {})
      if session then emit_drive_events(out, session:step_over()) end
    elseif cmd == "stepIn" then
      out[#out + 1] = reply(req, {})
      if session then emit_drive_events(out, session:step_in()) end
    elseif cmd == "stepOut" then
      out[#out + 1] = reply(req, {})
      if session then emit_drive_events(out, session:step_out()) end
    elseif cmd == "disconnect" then
      out[#out + 1] = reply(req, {})
      out[#out + 1] = event("terminated", {})
    else
      out[#out + 1] = reply(req, {})
    end
    return out
  end

  return srv
end

function dap.run_stdio(opts)
  local srv = dap.new_server(opts)
  while true do
    local msg = lsp.read_frame(io.stdin)
    if not msg then break end
    for _, resp in ipairs(srv:handle(msg)) do
      lsp.write_frame(io.stdout, resp)
    end
    if msg.command == "disconnect" then break end
  end
end

return dap
