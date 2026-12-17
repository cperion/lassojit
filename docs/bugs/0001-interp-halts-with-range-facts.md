# Bug 0001: `lisp/interp.lisp` halts with a type error when PE proves an int result from ranges

| | |
|---|---|
| Status | fixed in `native/rt.c` |
| Severity | wrong result (compiled code disagrees with the reference interpreter) |
| Found | 2026-12-17, while adding range facts to PE |
| Base | commit `0fb10f7`, plus the uncommitted working tree of that day (NaN-boxing, composed fusion, range facts) |
| Environment | Linux 7.2.8 x86-64, Lua 5.4.8, clang 22.1.8 |

## Summary

`lisp/interp.lisp` (a bytecode interpreter written in lassolisp) returns `-1`, the guest type error
(`hir.ERR_TYPE`), instead of `2470` for input 20. The reference interpreter returns `2470`. It fails
with fusion on and off.

It starts failing when PE's new range rule (`fits` in `pe.lua`) decides that one addition gives an
int. That decision is correct (an int plus the constant 0), so the rule looks like the trigger, not
the cause: knowing that result's kind changes which versions are compiled, and some version then
works on a wrong word.

## How to reproduce

From the repository root:

```sh
lua lassojit.lua lisp lisp/interp.lisp 20
```

Expected: both lines `2470 ok`.

Actual:

```text
interp  ...  fusion off  -1 WRONG, expected 2470  ...
             fusion on   -1 WRONG, expected 2470  ...
```

`lua test.lua` reports the same as `FAIL lisp interp (fusion off/on): expected 2470, got -1`.

The range rule can be switched off for comparison (a temporary debug switch in `pe.lua`, `fits`):

```sh
LJNOFIT=1 lua lassojit.lua lisp lisp/interp.lisp 20      # prints 2470 ok
```

Note that `LJNOFIT=` (set but empty) also switches it off: Lua treats `""` as true.

`LJDEBUG=1` prints each decision `fits` makes that the result is an int.

## What is known

1. **The only range decision in this program is sound.** With `LJDEBUG=1` there is exactly one per
   run (`lassojit.lua lisp` runs the program twice, fusion off then on, so it is printed twice):

   ```text
   fits add v696[-2147483648,2147483647] k0[0,0] -> [-2147483648,2147483647] held=S0 tagfact=1 ip=2407
   ```

   At `ip` 2407 the program computes `acc + reg[arg]` (the guest's `add` instruction). `acc` is
   known to be an INT, and `reg[arg]` is the constant 0 (`reg` is a fresh `(array 4)` PE follows). An
   INT plus 0 is an INT.

2. **With the rule on, the compiled versions differ from version 8 on.** Dumping every version's
   residual HIR for both runs and diffing them (fusion off), the first difference is in version 8's
   context, which gains the fact `(tag c#1:1)=1`: word 1 of fresh object #1 (`reg`) is an INT. That is
   true (the addition's result was stored there). After that, some kind tests fold, and generalization
   happens at other points, so the later versions are not comparable one to one.

3. **The failing test.** With the rule on (fusion off), the run compiles 25 versions. The last ones:

   ```text
   version 21  ip 1552   context: S-16 in [0, 64) and an INT, S-27 is the code array (an ARRAY, its
                         words known as places: S-27>18=5, ...)
     load r5 S-27 S-16          ; arg = code[2*pc + 1]
     bin add r4 S-23 1          ; pc + 1
     tag r6 S-18
     bin eq r2 r6 1
     mov S-13 r5                ; arg goes to S-13
     mov S-21 r6
     const S-22 -1
     mov S-23 r4
     if r2 exit 1 else exit 2

   version 22  ip 1771   op == 0 ?        (does not touch S-13)
   version 23  ip 1841   op == 1 ?        (does not touch S-13)

   version 24  ip 2012   context: op (S-18) is 1; nothing known about S-13, which is in memory
     tag r0 S-13                ; is arg an INT?  (aset! reg arg acc)
     bin eq r2 r0 1
     if r2 exit 1 else exit 2

   version 25  ip 2028   halt -1
   ```

   Every context here has a frame of 27 cells and no cached registers (`...:27:0:...`), so `S-13` is
   the same memory cell in versions 21 to 24. Version 24's test finds a word that is not an INT. The
   program only ever stores INTs into the code array, so at that point `S-27` (the code array
   pointer) or the word it points to was wrong when version 21 ran, or `S-13` was overwritten between
   version 21 and version 24. The code of the four versions, as printed, looks correct.

4. **Where in guest time.** A copy of the program that calls `printf` (through the FFI) at every guest
   step, with `pc`, `op`, `arg` and `acc`, matches the reference exactly for the first 38 steps, then
   halts with `-1` during the 39th (guest `pc` 15, `op` 0, `acc = reg[arg]`, or the fetch of the
   next instruction). That copy compiles different versions than the original, so it locates the
   failure in guest time, not in code. An `i64` argument prints a word that is not an INT as some
   number (here 0), so the printed `arg` is not proof that it was an INT.

5. **What does not reproduce it.** Two small programs with the same ingredients (a fresh array,
   `acc + reg[0]`, storing `acc` into the array, a loop; one of them a tiny bytecode loop) give the
   reference's result. Dropping the kind facts about fresh-object words (`(tag c#n:k)`) from contexts
   does not fix the failure.

## Resolution

Version 17 materializes `code` but emits no store for `code[35]`, the zero argument
of instruction 17. PE assumes fresh words are INT zero. `calloc` supplied zero bits,
which NaN-boxing decodes as FLOAT +0.0. Version 21 loaded that word and version 24
correctly rejected it as an array index.

The allocator now initializes words with `mkint(0)`. Range specialization remains
enabled. The debug switches above were temporary and have been removed.
