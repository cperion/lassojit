# Builds the native backend into build/ (native/build.lua, which `luajit lassojit.lua` also runs on first
# use), and writes lassojit as one Lua file and as an executable (bundle.lua).
LUA ?= luajit
OUT = build
SOURCES = $(wildcard *.lua) $(wildcard native/*)

all: $(OUT)/stamp $(OUT)/lassojit.lua $(OUT)/lassojit

$(OUT)/stamp: $(wildcard native/*)
	$(LUA) lassojit.lua build

$(OUT)/lassojit.lua: $(SOURCES) | $(OUT)/stamp
	$(LUA) bundle.lua $@

$(OUT)/lassojit: $(SOURCES) | $(OUT)/stamp
	$(LUA) bundle.lua --exe $@

.DELETE_ON_ERROR:
.PHONY: all
