-- Zephyr ASDL in Lua (adapted from Terra's asdl.lua), with a built-in List class.
-- Supports sum types, product types, hash-consing (`unique`), method propagation on sum types,
-- runtime type checking, and automatic __tostring formatting.

local List = {}
List.__index = List
setmetatable(List, {
  __call = function(self, init)
    return setmetatable(init or {}, self)
  end
})
function List:isclassof(v) return getmetatable(v) == List end
function List:insert(v) self[#self + 1] = v; return self end
function List:concat(sep) return table.concat(self, sep) end
function List:map(fn)
  local r = List()
  for i = 1, #self do r[i] = fn(self[i], i) end
  return r
end

local Context = {}
function Context:__index(idx)
  local d = self.definitions[idx] or self.namespaces[idx]
  if d ~= nil then return d end
  return getmetatable(self)[idx]
end

local tokens = "=|?*,(){}."
local keywords = { attributes = true, unique = true, module = true }
for i = 1, #tokens do
  local t = tokens:sub(i, i)
  keywords[t] = true
end

local function parseAll(text)
  local pos, cur, value = 1, nil, nil
  local function err(what)
    error(string.format("expected %s but found '%s' here:\n%s", what, value,
          text:sub(1, pos) .. "<--##    " .. text:sub(pos + 1, -1)))
  end
  local function skip(pattern)
    local matched = text:match(pattern, pos)
    pos = pos + #matched
    if pos <= #text then return false end
    cur, value = "EOF", "EOF"
    return true
  end
  local function next_tok()
    if skip("^%s*") then return end
    local c = text:sub(pos, pos)
    if c == "#" then
      if skip("^[^\n]*\n") then return end
      return next_tok()
    end
    if keywords[c] then
      cur, value, pos = c, c, pos + 1
      return
    end
    local ident = text:match("^[%a_][%a_%d]*", pos)
    if not ident then
      value = text:sub(pos, pos)
      err("valid token")
    end
    cur, value = keywords[ident] and ident or "Ident", ident
    pos = pos + #ident
  end
  local function nextif(kind)
    if cur ~= kind then return false end
    next_tok()
    return true
  end
  local function expect(kind)
    if kind ~= cur then err(kind) end
    local v = value
    next_tok()
    return v
  end

  local namespace = ""
  local function parseDefinedName() return namespace .. expect("Ident") end

  local function parseField()
    local f = {}
    f.type = expect("Ident")
    while nextif(".") do f.type = f.type .. "." .. expect("Ident") end
    f.namespace = namespace
    if nextif("?") then f.optional = true
    elseif nextif("*") then f.list = true end
    f.name = expect("Ident")
    return f
  end
  local function parseFields()
    local fields = List()
    expect("(")
    if cur ~= ")" then
      repeat fields:insert(parseField()) until not nextif(",")
    end
    expect(")")
    return fields
  end
  local function parseProduct()
    local p = { kind = "product", fields = parseFields() }
    p.unique = nextif("unique")
    return p
  end
  local function parseConstructor()
    local c = { name = parseDefinedName() }
    if cur == "(" then c.fields = parseFields() end
    c.unique = nextif("unique")
    return c
  end
  local function parseSum()
    local sum = { kind = "sum", constructors = List() }
    repeat sum.constructors:insert(parseConstructor()) until not nextif("|")
    if nextif("attributes") then
      local attributes = parseFields()
      for _, ctor in ipairs(sum.constructors) do
        ctor.fields = ctor.fields or List()
        for _, a in ipairs(attributes) do ctor.fields:insert(a) end
      end
    end
    return sum
  end
  local function parseType()
    return cur == "(" and parseProduct() or parseSum()
  end

  local definitions = List()
  local parseDefinitions
  local function parseModule()
    expect("module")
    local name = expect("Ident")
    expect("{")
    local old = namespace
    namespace = namespace .. name .. "."
    parseDefinitions()
    expect("}")
    namespace = old
  end
  local function parseDefinition()
    local d = { name = parseDefinedName() }
    expect("=")
    d.type = parseType()
    d.namespace = namespace
    definitions:insert(d)
  end
  function parseDefinitions()
    while cur ~= "EOF" and cur ~= "}" do
      if cur == "module" then parseModule() else parseDefinition() end
    end
  end
  next_tok()
  parseDefinitions()
  expect("EOF")
  return definitions
end

local function checkbuiltin(t) return function(v) return type(v) == t end end
local function checkoptional(checkt) return function(v) return v == nil or checkt(v) end end
local function checklist(checkt)
  return function(vs)
    if not List:isclassof(vs) then return false end
    for i, e in ipairs(vs) do if not checkt(e) then return false, i end end
    return true
  end
end

local valuekey, nilkey = {}, {}
local weak_k = { __mode = "k" }
local weak_v = { __mode = "v" }
local function checkuniquelist(checkt, listcache)
  return function(vs)
    if not List:isclassof(vs) then return false end
    local node = listcache
    for i, e in ipairs(vs) do
      if not checkt(e) then return false, i end
      local nxt = node[e]
      if not nxt then nxt = {}; node[e] = nxt end
      node = nxt
    end
    local r = node[valuekey]
    if not r then r = vs; node[valuekey] = r end
    return true, r
  end
end

local defaultchecks = {}
for t in string.gmatch("nil number string boolean table thread userdata cdata function", "(%S+)") do
  defaultchecks[t] = checkbuiltin(t)
end
defaultchecks["any"] = function() return true end

local function NewContext()
  return setmetatable({
    checks = setmetatable({}, { __index = defaultchecks }),
    members = {}, list = {}, uniquelist = {}, listcache = {},
    optional = {}, definitions = {}, namespaces = {}
  }, Context)
end

function Context:GetCheckForField(unique, field)
  local check = assert(self.checks[field.type], string.format("type not defined: %s", field.type))
  local function get(tbl, ctor)
    if not tbl[field.type] then tbl[field.type] = ctor(check, self.listcache) end
    return tbl[field.type]
  end
  if field.list and not unique then return get(self.list, checklist)
  elseif field.list and unique then return get(self.uniquelist, checkuniquelist)
  elseif field.optional then return get(self.optional, checkoptional) end
  return check
end

local function basename(name) return name:match("([^.]*)$") end

function Context:_SetDefinition(name, value)
  local ctx = self.namespaces
  for part in name:gmatch("([^.]*)%.") do
    ctx[part] = ctx[part] or {}
    ctx = ctx[part]
  end
  local base = basename(name)
  ctx[base], self.definitions[name] = value, value
end

function Context:DeclareClass(name)
  assert(not self.definitions[name], "class name already defined")
  local m = {}
  self:_SetDefinition(name, { members = m })
  self.checks[name] = function(v) return m[getmetatable(v) or false] or false end
end

local function reporterr(i, name, tn, v, ii)
  local fmt = "bad argument #%d to '%s' expected '%s' but found '%s'"
  if ii then v, fmt = v[ii], fmt .. " at list index %d" end
  local msg = string.format(fmt, i, name, tn, type(v), ii)
  local mt = getmetatable(v)
  if mt then msg = string.format("%s (metatable = %s)", msg, tostring(mt)) end
  error(msg, 3)
end

function Context:DefineClass(name, unique, fields)
  local mt = {}
  local class = self.definitions[name]
  if fields then
    for _, f in ipairs(fields) do
      if f.namespace then
        local fullname = f.namespace .. f.type
        if self.definitions[fullname] then f.type = fullname end
        f.namespace = nil
      end
    end
    class.__fields = fields
    local names, checks, tns = List(), List(), List()
    for _, f in ipairs(fields) do
      names:insert(f.name)
      tns:insert(f.list and f.type .. "*" or f.type)
      checks:insert(self:GetCheckForField(unique, f))
    end
    if unique then
      local n = #names
      local cache = setmetatable({}, n == 1 and weak_v or weak_k)
      self.cache = cache
      local tmp = {}
      function mt:__call(...)
        if n == 0 then
          if not cache[valuekey] then
            local obj = setmetatable({}, self)
            if obj.init then obj:init() end
            cache[valuekey] = obj
          end
          return cache[valuekey]
        end
        local node = cache
        for i = 1, n do
          local v = select(i, ...)
          local c, l = checks[i](v)
          if not c then reporterr(i, name, tns[i], v, l) end
          v = l or v
          tmp[i] = v
          local k = v == nil and nilkey or v
          if i < n then
            local nxt = node[k]
            if not nxt then
              nxt = setmetatable({}, i == n - 1 and weak_v or weak_k)
              node[k] = nxt
            end
            node = nxt
          else
            local nxt = node[k]
            if not nxt then
              local obj = {}
              for j = 1, n do obj[names[j]] = tmp[j]; tmp[j] = nil end
              nxt = setmetatable(obj, self)
              if nxt.init then nxt:init() end
              node[k] = nxt
            else
              for j = 1, n do tmp[j] = nil end
            end
            return nxt
          end
        end
      end
    else
      function mt:__call(...)
        local obj = {}
        for i = 1, #names do
          local v = select(i, ...)
          local c, ii = checks[i](v)
          if not c then reporterr(i, name, tns[i], v, ii) end
          obj[names[i]] = v
        end
        local r = setmetatable(obj, self)
        if r.init then r:init() end
        return r
      end
    end
    function class:__tostring()
      local members = List()
      for _, f in ipairs(fields) do
        local v = self[f.name]
        local r
        if f.list then
          local elems = List()
          for _, e in ipairs(v) do elems:insert(tostring(e)) end
          r = "{" .. elems:concat(",") .. "}"
        else
          r = tostring(v)
        end
        if not (f.optional and v == nil) then
          members:insert(string.format("%s = %s", f.name, r))
        end
      end
      return string.format("%s(%s)", name, members:concat(","))
    end
  else
    function class:__tostring() return name end
  end
  function mt:__tostring() return string.format("Class(%s)", name) end
  function mt:__newindex(k, v)
    for c in pairs(self.members) do rawset(c, k, v) end
  end
  local check = assert(self.checks[name])
  function class:isclassof(obj) return check(obj) end
  class.__index = class
  class.members[class] = true
  setmetatable(class, mt)
  return class
end

function Context:Extern(name, istype)
  self.checks[name] = istype
end

function Context:Define(text)
  local defs = parseAll(text)
  for _, d in ipairs(defs) do
    self:DeclareClass(d.name)
    if d.type.kind == "sum" then
      for _, c in ipairs(d.type.constructors) do self:DeclareClass(c.name) end
    end
  end
  for _, d in ipairs(defs) do
    if d.type.kind == "sum" then
      local parent = self:DefineClass(d.name, false, nil)
      for _, c in ipairs(d.type.constructors) do
        local child = self:DefineClass(c.name, c.unique, c.fields)
        parent.members[child] = true
        child.kind = basename(c.name)
        if not c.fields then self:_SetDefinition(c.name, setmetatable({}, child)) end
      end
    else
      self:DefineClass(d.name, d.type.unique, d.type.fields)
    end
  end
end

return { NewContext = NewContext, List = List }
