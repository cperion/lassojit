-- Small table helpers used by every module.
local util = {}

-- A shallow copy.
function util.copy(t)
  local c = {}
  for k, v in pairs(t) do c[k] = v end
  return c
end

-- The concatenation of lists.
function util.cat(...)
  local r = {}
  for _, l in ipairs { ... } do for _, x in ipairs(l) do r[#r + 1] = x end end
  return r
end

-- The keys of a set, sorted: a deterministic order for iterating it.
function util.sorted_keys(set)
  local l = {}
  for k in pairs(set) do l[#l + 1] = k end
  table.sort(l)
  return l
end

-- The elements of `list` that are in `live` (all of them when `live` is nil).
function util.only(list, live)
  if not live then return list end
  local keep = {}
  for _, s in ipairs(live) do keep[s] = true end
  local r = {}
  for _, s in ipairs(list) do if keep[s] then r[#r + 1] = s end end
  return r
end

-- The number of keys of a table.
function util.count(set)
  local n = 0
  for _ in pairs(set) do n = n + 1 end
  return n
end

return util
