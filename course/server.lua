#!/usr/bin/env luajit
-- Zero-dependency HTTP/1.1 static & API server for the LassoJIT Interactive Course.
-- Uses LuaJIT FFI over Linux POSIX sockets (no external Lua rocks required).
--
-- Usage:
--   luajit course/server.lua [port] [host]
-- Default: http://127.0.0.1:8080

local ok_ffi, ffi = pcall(require, "ffi")
if not ok_ffi then
  io.stderr:write("Error: course/server.lua requires LuaJIT (for FFI POSIX sockets).\n")
  io.stderr:write("Run with:  luajit course/server.lua [port]\n")
  os.exit(1)
end

local bit = require("bit")

ffi.cdef[[
  typedef uint16_t sa_family_t;
  typedef uint16_t in_port_t;
  typedef uint32_t in_addr_t;
  typedef uint32_t socklen_t;
  typedef long ssize_t;

  struct in_addr {
    in_addr_t s_addr;
  };

  struct sockaddr {
    sa_family_t sa_family;
    char sa_data[14];
  };

  struct sockaddr_in {
    sa_family_t sin_family;
    in_port_t sin_port;
    struct in_addr sin_addr;
    unsigned char sin_zero[8];
  };

  int socket(int domain, int type, int protocol);
  int setsockopt(int sockfd, int level, int optname, const void *optval, socklen_t optlen);
  int bind(int sockfd, const struct sockaddr *addr, socklen_t addrlen);
  int listen(int sockfd, int backlog);
  int accept(int sockfd, struct sockaddr *addr, socklen_t *addrlen);
  ssize_t read(int fd, void *buf, size_t count);
  ssize_t write(int fd, const void *buf, size_t count);
  int close(int fd);
  uint16_t htons(uint16_t hostshort);
  in_addr_t inet_addr(const char *cp);
  char *strerror(int errnum);
  void (*signal(int signum, void (*handler)(int)))(int);
]]

local AF_INET     = 2
local SOCK_STREAM = 1
local SOL_SOCKET  = 1
local SO_REUSEADDR = 2
local SIGPIPE     = 13
local SIG_IGN     = ffi.cast("void (*)(int)", 1)

-- Ignore SIGPIPE so a client closing early does not terminate the server
ffi.C.signal(SIGPIPE, SIG_IGN)

local PORT = tonumber(arg[1]) or 8080
local HOST = arg[2] or "127.0.0.1"

-- Resolve course/web directory relative to this script
local script_path = debug.getinfo(1, "S").source:sub(2)
local script_dir = script_path:match("^(.*)[/\\][^/\\]+$") or "."
local WEB_ROOT = script_dir .. "/web"
local REPO_ROOT = script_dir .. "/.."

local MIME = {
  html = "text/html; charset=utf-8",
  htm  = "text/html; charset=utf-8",
  css  = "text/css; charset=utf-8",
  js   = "application/javascript; charset=utf-8",
  json = "application/json; charset=utf-8",
  svg  = "image/svg+xml",
  png  = "image/png",
  jpg  = "image/jpeg",
  ico  = "image/x-icon",
  md   = "text/markdown; charset=utf-8",
  lua  = "text/plain; charset=utf-8",
  txt  = "text/plain; charset=utf-8",
}

local function mime_for(path)
  local ext = path:match("%.([%w]+)$")
  if ext then return MIME[ext:lower()] or "application/octet-stream" end
  return "application/octet-stream"
end

local function read_all(path)
  local f = io.open(path, "rb")
  if not f then return nil end
  local data = f:read("*a")
  f:close()
  return data
end

local function write_all(fd, str)
  local ptr = ffi.cast("const char *", str)
  local left = #str
  local off = 0
  while left > 0 do
    local n = tonumber(ffi.C.write(fd, ptr + off, left))
    if n <= 0 then return false end
    off = off + n
    left = left - n
  end
  return true
end

local function send_response(fd, status, content_type, body, extra_headers)
  body = body or ""
  local headers = {
    "HTTP/1.1 " .. status,
    "Content-Type: " .. content_type,
    "Content-Length: " .. tostring(#body),
    "Connection: close",
    "Cache-Control: no-cache",
  }
  if extra_headers then
    for _, h in ipairs(extra_headers) do
      headers[#headers + 1] = h
    end
  end
  local raw = table.concat(headers, "\r\n") .. "\r\n\r\n" .. body
  write_all(fd, raw)
end

local function url_decode(s)
  return s:gsub("%%(%x%x)", function(hex)
    return string.char(tonumber(hex, 16))
  end)
end

-- Sanitize request path to prevent directory traversal
local function safe_rel_path(raw_path)
  local path = raw_path:match("^([^?]*)") or "/"
  path = url_decode(path)
  if path == "/" or path == "" then return "index.html" end
  if path:sub(1, 1) == "/" then path = path:sub(2) end
  if path:find("%.%.") or path:find("\\") or path:find("%z") then
    return nil
  end
  return path
end

local function json_escape(s)
  return s:gsub("\\", "\\\\"):gsub('"', '\\"'):gsub("\n", "\\n"):gsub("\r", "\\r"):gsub("\t", "\\t")
end

-- Whitelisted source files that the course's source-peek API can inspect
local SOURCE_FILES = {
  ["hir.lua"] = true, ["expand.lua"] = true, ["escape.lua"] = true,
  ["alu.lua"] = true, ["memory.lua"] = true, ["reference.lua"] = true,
  ["vm.lua"] = true, ["pe.lua"] = true, ["lower.lua"] = true,
  ["image.lua"] = true, ["context.lua"] = true, ["lbbv.lua"] = true,
  ["fusion.lua"] = true, ["regalloc.lua"] = true, ["lassojit.lua"] = true,
  ["native/abi.h"] = true, ["native/backend.lua"] = true, ["native/generate.lua"] = true,
  ["native/extract.lua"] = true, ["native/rt.c"] = true,
}

local function handle_api(fd, raw_path)
  if raw_path == "/api/health" then
    send_response(fd, "200 OK", MIME.json, '{"status":"ok","engine":"LassoJIT Course Server (LuaJIT FFI)"}')
    return true
  end

  local src_file = raw_path:match("^/api/source/(.+)$")
  if src_file then
    src_file = url_decode(src_file:match("^([^?]*)") or "")
    if not SOURCE_FILES[src_file] then
      send_response(fd, "404 Not Found", MIME.json, '{"error":"file not whitelisted"}')
      return true
    end
    local content = read_all(REPO_ROOT .. "/" .. src_file)
    if not content then
      send_response(fd, "404 Not Found", MIME.json, '{"error":"file not found"}')
      return true
    end
    local lines = 0
    for _ in content:gmatch("\n") do lines = lines + 1 end
    local preview = content:sub(1, 12000)
    local payload = string.format(
      '{"file":"%s","bytes":%d,"lines":%d,"truncated":%s,"content":"%s"}',
      json_escape(src_file), #content, lines, tostring(#content > 12000), json_escape(preview)
    )
    send_response(fd, "200 OK", MIME.json, payload)
    return true
  end

  return false
end

local function handle_client(cfd)
  local buf = ffi.new("char[8192]")
  local n = tonumber(ffi.C.read(cfd, buf, 8191))
  if n <= 0 then return end
  local req = ffi.string(buf, n)
  local method, raw_path = req:match("^(%u+)%s+(%S+)%s+HTTP/")
  if not method or not raw_path then
    send_response(cfd, "400 Bad Request", MIME.txt, "Bad Request")
    return
  end
  if method ~= "GET" and method ~= "HEAD" then
    send_response(cfd, "405 Method Not Allowed", MIME.txt, "Method Not Allowed")
    return
  end

  if raw_path:sub(1, 5) == "/api/" then
    if handle_api(cfd, raw_path) then return end
  end

  local rel = safe_rel_path(raw_path)
  if not rel then
    send_response(cfd, "403 Forbidden", MIME.txt, "Forbidden")
    return
  end

  local full = WEB_ROOT .. "/" .. rel
  local body = read_all(full)
  if not body then
    -- Fallback to index.html for client-side chapter routes
    if not rel:find("%.") then
      body = read_all(WEB_ROOT .. "/index.html")
      if body then
        send_response(cfd, "200 OK", MIME.html, method == "HEAD" and "" or body)
        return
      end
    end
    send_response(cfd, "404 Not Found", MIME.txt, "404 Not Found: " .. rel)
    return
  end

  send_response(cfd, "200 OK", mime_for(full), method == "HEAD" and "" or body)
end

-- Create TCP listening socket
local sfd = ffi.C.socket(AF_INET, SOCK_STREAM, 0)
if sfd < 0 then
  io.stderr:write("socket() failed: " .. ffi.string(ffi.C.strerror(ffi.errno())) .. "\n")
  os.exit(1)
end

local opt = ffi.new("int[1]", 1)
ffi.C.setsockopt(sfd, SOL_SOCKET, SO_REUSEADDR, opt, ffi.sizeof(opt))

local addr = ffi.new("struct sockaddr_in")
addr.sin_family = AF_INET
addr.sin_port = ffi.C.htons(PORT)
addr.sin_addr.s_addr = ffi.C.inet_addr(HOST)

if ffi.C.bind(sfd, ffi.cast("const struct sockaddr *", addr), ffi.sizeof(addr)) < 0 then
  io.stderr:write(string.format("bind(%s:%d) failed: %s\n", HOST, PORT, ffi.string(ffi.C.strerror(ffi.errno()))))
  ffi.C.close(sfd)
  os.exit(1)
end

if ffi.C.listen(sfd, 64) < 0 then
  io.stderr:write("listen() failed: " .. ffi.string(ffi.C.strerror(ffi.errno())) .. "\n")
  ffi.C.close(sfd)
  os.exit(1)
end

print(string.format("LassoJIT Interactive Course Server listening on http://%s:%d", HOST, PORT))
print(string.format("Serving static files from %s", WEB_ROOT))
print("Press Ctrl+C to stop.")
io.stdout:flush()

while true do
  local cfd = ffi.C.accept(sfd, nil, nil)
  if cfd >= 0 then
    local ok, err = pcall(handle_client, cfd)
    if not ok then
      io.stderr:write("Request error: " .. tostring(err) .. "\n")
    end
    ffi.C.close(cfd)
  end
end
