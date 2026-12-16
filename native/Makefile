# From the repository root: make -j -C poc/native
# Builds the native backend into build/lassojit/ (native/build.lua, which `lua poc/lassojit.lua` also
# runs on first use), and writes lassojit as one Lua file and as an executable (bundle.lua).
LUA ?= lua
OUT = ../../build/lassojit
SOURCES = ../bundle.lua $(wildcard ../*.lua) $(wildcard *.lua) native.c main.c abi.h

all: $(OUT)/stamp $(OUT)/lassojit.lua $(OUT)/lassojit

$(OUT)/stamp: build.lua files.lua generate.lua extract.lua native.c main.c abi.h
	$(LUA) ../lassojit.lua build

$(OUT)/lassojit.lua: $(SOURCES) | $(OUT)/stamp
	$(LUA) ../bundle.lua $@

$(OUT)/lassojit: $(SOURCES) | $(OUT)/stamp
	$(LUA) ../bundle.lua --exe $@

.DELETE_ON_ERROR:
.PHONY: all
