-- Standalone zero-drift Language Server Protocol (LSP) server for TealJIT.
-- Reuses `inspect.lua` (exact same sugar/tl/teal/escape/pe pipeline as the JIT).
--
--   lua tealjit.lua lsp
local inspect = require "inspect"

local lsp = {}

--------------------------------------------------------------------------------
-- Minimal pure-Lua 5.4 JSON codec (shared with `dap.lua`)
--------------------------------------------------------------------------------
local json = {}
local NULL = setmetatable({}, { __tostring = function() return "null" end })
local ARR_MT = { __name = "json.array" }
json.null = NULL
function json.array(t) return setmetatable(t or {}, ARR_MT) end

local ESC = { ['"'] = '\\"', ['\\'] = '\\\\', ['\b'] = '\\b', ['\f'] = '\\f', ['\n'] = '\\n', ['\r'] = '\\r', ['\t'] = '\\t' }
local function encode_str(s)
  return '"' .. s:gsub('[%c"\\]', function(c)
    return ESC[c] or string.format("\\u%04x", c:byte())
  end) .. '"'
end

function json.encode(v)
  local tv = type(v)
  if v == nil or v == NULL then return "null"
  elseif tv == "boolean" then return v and "true" or "false"
  elseif tv == "number" then
    if v ~= v or v == math.huge or v == -math.huge then return "null" end
    return math.type(v) == "integer" and tostring(v) or string.format("%.14g", v)
  elseif tv == "string" then return encode_str(v)
  elseif tv == "table" then
    local mt = getmetatable(v)
    local is_arr = (mt == ARR_MT)
    if not is_arr and next(v) ~= nil then
      local n = 0
      for k in pairs(v) do
        if type(k) ~= "number" or math.type(k) ~= "integer" or k < 1 then n = -1; break end
        n = n + 1
      end
      if n == #v then is_arr = true end
    end
    if is_arr then
      local parts = {}
      for i = 1, #v do parts[i] = json.encode(v[i]) end
      return "[" .. table.concat(parts, ",") .. "]"
    end
    local parts = {}
    for k, val in pairs(v) do
      if type(k) == "string" and val ~= nil then
        parts[#parts + 1] = encode_str(k) .. ":" .. json.encode(val)
      end
    end
    return "{" .. table.concat(parts, ",") .. "}"
  end
  return "null"
end

function json.decode(str)
  local pos, n = 1, #str
  local function skip_ws()
    local _, e = str:find("^[ \t\r\n]+", pos)
    if e then pos = e + 1 end
  end
  local parse_val
  local function parse_str()
    pos = pos + 1
    local out = {}
    while pos <= n do
      local c = str:sub(pos, pos)
      if c == '"' then pos = pos + 1; return table.concat(out)
      elseif c == "\\" then
        pos = pos + 1
        local e = str:sub(pos, pos)
        if e == "n" then out[#out + 1] = "\n"
        elseif e == "r" then out[#out + 1] = "\r"
        elseif e == "t" then out[#out + 1] = "\t"
        elseif e == "b" then out[#out + 1] = "\b"
        elseif e == "f" then out[#out + 1] = "\f"
        elseif e == "u" then
          local cp = tonumber(str:sub(pos + 1, pos + 4), 16) or 32
          out[#out + 1] = utf8.char(cp)
          pos = pos + 4
        else out[#out + 1] = e end
        pos = pos + 1
      else
        local s, e = str:find('[^"\\]+', pos)
        out[#out + 1] = str:sub(s, e)
        pos = e + 1
      end
    end
    error("json: unterminated string", 0)
  end
  parse_val = function()
    skip_ws()
    local c = str:sub(pos, pos)
    if c == '"' then return parse_str()
    elseif c == "{" then
      pos = pos + 1; skip_ws()
      local o = {}
      if str:sub(pos, pos) == "}" then pos = pos + 1; return o end
      while pos <= n do
        skip_ws()
        local k = parse_str()
        skip_ws()
        if str:sub(pos, pos) == ":" then pos = pos + 1 end
        local v = parse_val()
        if v == NULL then o[k] = nil else o[k] = v end
        skip_ws()
        local sep = str:sub(pos, pos)
        pos = pos + 1
        if sep == "}" then return o end
        if sep ~= "," then error("json: expected ',' or '}'", 0) end
      end
      error("json: unterminated object", 0)
    elseif c == "[" then
      pos = pos + 1; skip_ws()
      local a = json.array()
      if str:sub(pos, pos) == "]" then pos = pos + 1; return a end
      while pos <= n do
        local v = parse_val()
        a[#a + 1] = (v == NULL) and nil or v
        skip_ws()
        local sep = str:sub(pos, pos)
        pos = pos + 1
        if sep == "]" then return a end
        if sep ~= "," then error("json: expected ',' or ']'", 0) end
      end
      error("json: unterminated array", 0)
    elseif str:sub(pos, pos + 3) == "true" then pos = pos + 4; return true
    elseif str:sub(pos, pos + 4) == "false" then pos = pos + 5; return false
    elseif str:sub(pos, pos + 3) == "null" then pos = pos + 4; return NULL
    else
      local s, e = str:find("^-?%d+%.?%d*[eE]?[+-]?%d*", pos)
      if not s then error("json: unexpected char at " .. pos, 0) end
      pos = e + 1
      return tonumber(str:sub(s, e))
    end
  end
  local r = parse_val()
  return r == NULL and nil or r
end

lsp.json = json

--------------------------------------------------------------------------------
-- URI helpers & LSP server
--------------------------------------------------------------------------------
local function uri_to_path(uri)
  if not uri then return "<buffer>.tul" end
  local p = uri:gsub("^file://", "")
  return (p:gsub("%%(%x%x)", function(h) return string.char(tonumber(h, 16)) end))
end

local function path_to_uri(path)
  if not path then return "file:///" end
  if path:match("^file://") then return path end
  return "file://" .. path
end

local COMP_KIND = { ["function"] = 3, method = 2, field = 5, variable = 6, record = 23 }
local SYM_KIND = { ["function"] = 12, method = 6, field = 8, variable = 13, record = 23 }

function lsp.new_server(opts)
  opts = opts or {}
  local docs = {}     -- uri -> { path, text, analysis }
  local srv = { shutdown_requested = false }

  local function analyze_doc(uri, text)
    local path = uri_to_path(uri)
    local a = inspect.analyze(text, path, opts)
    local lines = {}
    for line in ((text or "") .. "\n"):gmatch("([^\n]*)\n") do
      lines[#lines + 1] = line
    end
    docs[uri] = { path = path, text = text, lines = lines, analysis = a }
    local diags = json.array()
    for _, d in ipairs(a.diagnostics or {}) do
      local ln = math.max(0, (d.line or 1) - 1)
      local cl = math.max(0, (d.col or 1) - 1)
      diags[#diags + 1] = {
        range = { start = { line = ln, character = cl }, ["end"] = { line = ln, character = cl + 1 } },
        severity = (d.severity == "warning") and 2 or 1,
        source = "tealjit",
        message = d.msg or "error",
      }
    end
    return { jsonrpc = "2.0", method = "textDocument/publishDiagnostics",
             params = { uri = uri, diagnostics = diags } }
  end

  local function reply(id, result)
    return { jsonrpc = "2.0", id = id, result = result == nil and json.null or result }
  end

  function srv:handle(msg)
    local m, id, p = msg.method, msg.id, msg.params or {}
    local out = {}
    if m == "initialize" then
      out[#out + 1] = reply(id, {
        capabilities = {
          textDocumentSync = 1,
          hoverProvider = true,
          definitionProvider = true,
          completionProvider = { triggerCharacters = json.array({ ".", ":" }) },
          documentSymbolProvider = true,
          inlayHintProvider = true,
        },
        serverInfo = { name = "tealjit-lsp", version = "0.1" },
      })
    elseif m == "initialized" or m == "exit" then
      -- no response
    elseif m == "shutdown" then
      self.shutdown_requested = true
      out[#out + 1] = reply(id, json.null)
    elseif m == "textDocument/didOpen" then
      local td = p.textDocument or {}
      out[#out + 1] = analyze_doc(td.uri, td.text or "")
    elseif m == "textDocument/didChange" then
      local td = p.textDocument or {}
      local ch = p.contentChanges and p.contentChanges[#p.contentChanges]
      if ch and ch.text then
        out[#out + 1] = analyze_doc(td.uri, ch.text)
      end
    elseif m == "textDocument/didSave" then
      local td = p.textDocument or {}
      local d = docs[td.uri]
      if p.text then out[#out + 1] = analyze_doc(td.uri, p.text)
      elseif d then out[#out + 1] = analyze_doc(td.uri, d.text) end
    elseif m == "textDocument/didClose" then
      local td = p.textDocument or {}
      docs[td.uri] = nil
      out[#out + 1] = { jsonrpc = "2.0", method = "textDocument/publishDiagnostics",
                        params = { uri = td.uri, diagnostics = json.array() } }
    elseif m == "textDocument/hover" then
      local d = docs[p.textDocument and p.textDocument.uri]
      local pos = p.position or { line = 0, character = 0 }
      local md = d and d.analysis:hover(pos.line + 1, pos.character + 1)
      if md then
        out[#out + 1] = reply(id, { contents = { kind = "markdown", value = md } })
      else
        out[#out + 1] = reply(id, json.null)
      end
    elseif m == "textDocument/definition" then
      local d = docs[p.textDocument and p.textDocument.uri]
      local pos = p.position or { line = 0, character = 0 }
      local def = d and d.analysis:definition(pos.line + 1, pos.character + 1)
      if def then
        local ln = math.max(0, (def.line or 1) - 1)
        local cl = math.max(0, (def.col or 1) - 1)
        out[#out + 1] = reply(id, {
          uri = path_to_uri(def.file),
          range = { start = { line = ln, character = cl }, ["end"] = { line = ln, character = cl + 1 } },
        })
      else
        out[#out + 1] = reply(id, json.null)
      end
    elseif m == "textDocument/completion" then
      local d = docs[p.textDocument and p.textDocument.uri]
      local pos = p.position or { line = 0, character = 0 }
      local list = json.array()
      if d then
        for _, it in ipairs(d.analysis:completions(pos.line + 1, pos.character + 1)) do
          list[#list + 1] = {
            label = it.label,
            kind = COMP_KIND[it.kind] or 6,
            detail = it.detail or it.kind,
          }
        end
      end
      out[#out + 1] = reply(id, list)
    elseif m == "textDocument/documentSymbol" then
      local d = docs[p.textDocument and p.textDocument.uri]
      local list = json.array()
      if d then
        for _, s in ipairs(d.analysis:document_symbols()) do
          local ln = math.max(0, (s.line or 1) - 1)
          local cl = math.max(0, (s.col or 1) - 1)
          local r = { start = { line = ln, character = cl }, ["end"] = { line = ln, character = cl + #s.name } }
          list[#list + 1] = {
            name = s.owner and (s.owner .. "." .. s.name) or s.name,
            kind = SYM_KIND[s.kind] or 13,
            range = r,
            selectionRange = r,
          }
        end
      end
      out[#out + 1] = reply(id, list)
    elseif m == "textDocument/inlayHint" then
      local d = docs[p.textDocument and p.textDocument.uri]
      local rng = p.range
      local list = json.array()
      if d then
        for _, h in ipairs(d.analysis:inlay_hints()) do
          local ln = math.max(0, (h.line or 1) - 1)
          if not rng or (ln >= rng.start.line and ln <= rng["end"].line) then
            local col = #(d.lines and d.lines[h.line] or "")
            list[#list + 1] = {
              position = { line = ln, character = col },
              label = "  -- " .. h.label,
              kind = (h.kind == "type") and 1 or 2,
            }
          end
        end
      end
      out[#out + 1] = reply(id, list)
    elseif id ~= nil then
      out[#out + 1] = reply(id, json.null)
    end
    return out
  end

  return srv
end

function lsp.read_frame(fh)
  local len
  while true do
    local line = fh:read("*l")
    if not line then return nil end
    line = line:gsub("\r$", "")
    if line == "" then break end
    local n = line:match("^[Cc]ontent%-[Ll]ength:%s*(%d+)")
    if n then len = tonumber(n) end
  end
  if not len then return nil end
  local body = fh:read(len)
  if not body or #body < len then return nil end
  return json.decode(body)
end

function lsp.write_frame(fh, obj)
  local body = json.encode(obj)
  fh:write("Content-Length: " .. #body .. "\r\n\r\n" .. body)
  fh:flush()
end

function lsp.run_stdio(opts)
  local srv = lsp.new_server(opts)
  while true do
    local msg = lsp.read_frame(io.stdin)
    if not msg then break end
    for _, resp in ipairs(srv:handle(msg)) do
      lsp.write_frame(io.stdout, resp)
    end
    if msg.method == "exit" then break end
  end
end

return lsp
