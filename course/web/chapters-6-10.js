// Chapters 6–10: Partial Evaluator, LBBV & Green Vars, SCC Fusion, Regalloc & Copy-and-Patch, Immix GC
window.COURSE_CHAPTERS_6_10 = [
  {
    id: "ch6",
    num: "06",
    title: "Inside the Partial Evaluator (pe.lua)",
    short: "3-Layer State · Virtual Objects · Ranges",
    files: ["pe.lua", "memory.lua"],
    html: `
      <div class="chapter-hero">
        <div class="chapter-kicker">Chapter 06 · The Heart of Specialization</div>
        <h1>Bindings, Knowledge, and Physical Locations</h1>
        <p class="chapter-lead">
          A naive partial evaluator mixes up <em>"what value a variable holds"</em> with <em>"what bits are currently in
          hardware register r0"</em>. LassoJIT's <code>pe.lua</code> strictly separates three layers — enabling
          zero-cost constant folding, allocation sinking, interval range proofs, and minimal parallel moves.
        </p>
        <div class="file-pills" data-files="pe.lua,memory.lua"></div>
      </div>

      <h2>1. The Golden Rule: Learning a Constant Is Not a Write</h2>
      <p>
        Suppose a version enters with <code>r0 = INT 1</code> and frame cell <code>S0 = INT 7</code>. PE creates fresh
        symbolic identities <code>v1</code> and <code>v2</code> and tracks three completely separate tables:
      </p>

      <div class="diagram-block">
        <div class="diagram-header"><span>PE'S THREE-LAYER STATE MODEL (pe.lua)</span><span class="diagram-tag">STATE MODEL</span></div>
<pre class="diagram">
  1. <span class="hl-cyan">Logical Bindings (S.env)</span>       2. <span class="hl-amber">Knowledge / Facts</span>           3. <span class="hl-emerald">Physical Locations (S.holder)</span>
     r0  ──▶ v1                        v1 = INT 1                     r0    holds v1
     S0  ──▶ v2                        v2 = INT 7                     fp[0] holds v2
     S1  ──▶ v3                        tag(v3) = INT, 0 ≤ v3 &lt; 10     r1    holds v3

  • Assign <span class="hl-cyan">S0 := 7</span>    → <span class="hl-emerald">0 instructions!</span> fp[0] already holds exact word INT 7.
  • Assign <span class="hl-cyan">S0 := 7.0</span>  → <span class="hl-rose">MUST emit store!</span> Numeric equality ≠ bit equality (FLOAT vs INT).
  • Copy   <span class="hl-cyan">r2 := r0</span>   → <span class="hl-emerald">0 instructions!</span> Both r2 and r0 point to v1 until materialized at an exit.
  • Reuse  <span class="hl-cyan">r0</span>         → Overwriting r0 forgets physical copy, NOT the proven constant v1 = INT 1!
</pre>
      </div>

      <h2>2. Virtual Objects, Places &amp; Aliasing</h2>
      <ul>
        <li><strong>Allocation Sinking (Virtual Objects):</strong> An <code>alloc</code> of known size stays purely virtual inside PE — its header and payload words live only in PE's tables. If it never escapes, <strong>zero allocation ever happens at runtime!</strong> If it escapes (e.g. stored into a real heap object or returned), PE materializes the object <em>once</em> and publishes its pointer before initializing its fields so cycles work cleanly.</li>
        <li><strong>Places &amp; Aliasing:</strong> A <em>place</em> (like <code>S-2&gt;0</code> or <code>base&gt;@idx</code>) is an observation of real memory. Stack cells never escape, so a heap store never invalidates frame cells. A heap store invalidates potentially aliasing places — <em>except</em> when an array index is proven <code>≥ 0</code>, because header words (<code>TAG</code>, <code>SHAPE</code>, <code>LEN</code>, <code>META</code>) live at negative offsets <code>-4..-1</code>!</li>
        <li><strong>Interval Range Analysis:</strong> PE derives integer bounds on demand from definitions and branch conditions (<code>i &lt; 1000</code>, <code>i &gt;= 0</code>). If <code>[lo, hi]</code> of <code>a + b</code> fits in signed 32-bit INT, PE proves the result is <code>INT</code> — eliminating overflow tag checks and selecting immediate integer stencils!</li>
        <li><strong>Parallel Move Materialization:</strong> At any exit or join, <code>pe.materialize</code> computes the minimal set of moves to reach the target layout, breaking register swap cycles (like <code>r0 ↔ r1</code>) through a scratch temporary.</li>
      </ul>

      <div class="anim-mount" data-anim="pe-workbench"></div>
    `
  },
  {
    id: "ch7",
    num: "07",
    title: "Lazy Basic Block Versioning & Green Variables",
    short: "lbbv.lua · context.lua · promote!",
    files: ["lbbv.lua", "context.lua"],
    html: `
      <div class="chapter-hero">
        <div class="chapter-kicker">Chapter 07 · On-Demand Specialization</div>
        <h1>Specializing Just Enough — And Never Too Much</h1>
        <p class="chapter-lead">
          Lazy Basic Block Versioning (LBBV) compiles a version of an interpreter block <em>only when execution actually
          reaches it</em>, specialized to the exact <code>Context</code> at that edge. To prevent infinite version
          explosion on loops while still letting guest interpreters specialize away their bytecode, LassoJIT combines
          <strong>skeleton generalization</strong> with PyPy-style <strong>green variables</strong>.
        </p>
        <div class="file-pills" data-files="lbbv.lua,context.lua"></div>
      </div>

      <h2>1. Contexts, Skeletons &amp; Generalization</h2>
      <p>
        A <code>Context</code> records everything known at block entry: <code>ip</code>, allocation destination
        <code>dest</code> (<code>HEAP</code>/<code>S0</code>/<code>S1</code>), live register homes <code>regs</code>,
        exact cell constants, proven facts as expression trees, equalities, places, and live virtual objects — strictly
        bounded to the <strong>current frame</strong> (never a caller's frame!).
      </p>

      <div class="diagram-block">
        <div class="diagram-header"><span>GENERALIZATION VS GREEN VARIABLES (context.lua &amp; lbbv.lua)</span><span class="diagram-tag">TERMINATION</span></div>
<pre class="diagram">
  Visit 1 of loop header:   ip=14, r0=<span class="hl-amber">INT 0</span> (loop counter), r1=<span class="hl-cyan">INT 100</span>
  Visit 2 of loop header:   ip=14, r0=<span class="hl-amber">INT 1</span> (changed!),     r1=<span class="hl-cyan">INT 100</span>
                            └─ Same <span class="hl-violet">skeleton</span>! Generalize: drop r0's constant, keep <span class="hl-emerald">tag(r0)=INT</span>!
                            └─ Result: 1 generalized version serves ALL iterations 1..100.

  <span class="hl-emerald">BUT WHAT ABOUT AN INTERPRETER WRITTEN IN LASSOLISP (interp.lisp)?</span>
  Its guest program counter <span class="hl-emerald">pc</span> ALSO changes on every loop visit (pc=0, 1, 2, 3...)!
  If generalization dropped <span class="hl-emerald">pc</span>, the guest interpreter loop wouldn't specialize away!

  Solution: <span class="hl-emerald">(promote! pc)</span> marks pc as a <span class="hl-emerald">GREEN variable</span>.
  Green cell constants are included in the <span class="hl-violet">skeleton</span> → never generalized!
  Result on interp.lisp: <span class="hl-amber">0.134 s → 0.004 s</span> (11–35× faster than LuaJIT — guest bytecode compiled away!)
</pre>
      </div>

      <h2>2. Return Continuation IP Versioning (<code>intern_ret</code>)</h2>
      <p>
        To keep callee versions reusable from any call site, contexts never include caller frame cells. Yet when a
        callee returns, the caller wants to know the tags of its own saved locals without re-checking them!
        LassoJIT solves this with a brilliant trick: at a <code>call</code>, <code>fusion.walk</code> interns a
        specialized negative return IP tagged with the caller's immutable saved-frame tags (<code>P.intern_ret</code>).
        The callee still sees an opaque negative integer, while <code>ret</code> dispatches straight into a post-call
        version that already knows every saved local's tag!
      </p>

      <div class="anim-mount" data-anim="lbbv-green"></div>
    `
  },
  {
    id: "ch8",
    num: "08",
    title: "Immediate SCC Fusion (fusion.lua)",
    short: "Tarjan Condensation · 165× Speedup",
    files: ["fusion.lua", "lbbv.lua"],
    html: `
      <div class="chapter-hero">
        <div class="chapter-kicker">Chapter 08 · Trace / Region Compilation</div>
        <h1>Closing the Lasso: Immediate Cycle Fusion</h1>
        <p class="chapter-lead">
          Why is it called <strong>LassoJIT</strong>? Because a continuous execution walk traces a <em>lasso</em>:
          a stem of versions followed by a loop that closes back onto an earlier version on the active path stack.
          The moment a cycle closes, <code>fusion.lua</code> contracts the strongly connected component (SCC) and
          re-specializes the <strong>original <code>INTERP</code> HIR</strong> across the entire cycle in one PE pass!
        </p>
        <div class="file-pills" data-files="fusion.lua,lbbv.lua"></div>
      </div>

      <h2>1. The Active Condensation Stack</h2>
      <p>
        Because LassoJIT observes one continuous execution walk per graph, the condensation DAG of visited SCCs is
        always a simple <strong>stack</strong>! Whenever execution takes a fresh edge <code>A → B</code>:
      </p>
      <ul>
        <li>If <code>B.component</code> is <strong>not</strong> on the stack: push it.</li>
        <li>If <code>B.component</code> <strong>is</strong> already on the stack: every component from <code>B.component</code> to the top of the stack is now mutually reachable! Pop &amp; merge that entire suffix into one cyclic SCC <code>C</code> and call <code>compile_region(C)</code> <em>immediately</em> — zero heat counters, zero magic thresholds!</li>
      </ul>

      <div class="diagram-block">
        <div class="diagram-header"><span>WHY FUSION DELIVERS 104×–165× SPEEDUPS ON CALL-HEAVY LOOPS</span><span class="diagram-tag">IMPACT</span></div>
<pre class="diagram">
  <span class="hl-rose">BEFORE FUSION (single-block LBBV):</span>
    Caller version ──(static jmp)──▶ Callee version ──(<span class="hl-rose">dynamic ret exit!</span>)──▶ Lua run loop ──▶ Caller post-call
    Every function return bounces back to Lua! (fib: <span class="hl-rose">11,405,786</span> returns to Lua · 3.797 s)

  <span class="hl-emerald">AFTER IMMEDIATE SCC FUSION (fusion.lua):</span>
    1. Identify multi-entry <span class="hl-cyan">labels</span> in SCC C; single-entry members are <span class="hl-emerald">inlined straight through</span>.
    2. Re-walk original <span class="hl-violet">INTERP HIR</span> (via shared <code>fusion.walk</code>) from each label in one PE pass.
    3. Dynamic <code>ret</code> exits become direct native equality chains / inlined jumps inside the region;
       caller save/reload pairs &amp; <code>fp</code> shifts cancel out!
    4. Redirect every member's stable entry to its new fused native address.
    Result on fib: <span class="hl-emerald">20</span> returns to Lua · <span class="hl-emerald">0.023 s</span> (<span class="hl-amber">165× faster!</span>) · bodies: <span class="hl-amber">104× faster!</span>
</pre>
      </div>

      <div class="anim-mount" data-anim="scc-fusion"></div>
    `
  },
  {
    id: "ch9",
    num: "09",
    title: "Post-PE Regalloc & Copy-and-Patch Backend",
    short: "regalloc.lua · 195,937 Stencils · Patching",
    files: ["regalloc.lua", "native/backend.lua", "native/generate.lua", "native/extract.lua"],
    html: `
      <div class="chapter-hero">
        <div class="chapter-kicker">Chapter 09 · Machine Code Generation</div>
        <h1>From Residual HIR to Patched x86-64 in Microseconds</h1>
        <p class="chapter-lead">
          Instead of writing an x86-64 instruction selector and assembler from scratch, LassoJIT compiles C handler
          templates ahead of time with Clang's <code>preserve_none</code>, strips trailing jumps into fallthroughs,
          and at runtime simply <strong>copies bytes and patches relocation holes</strong> into an executable arena.
        </p>
        <div class="file-pills" data-files="regalloc.lua,native/backend.lua,native/generate.lua,native/extract.lua"></div>
      </div>

      <h2>1. Post-PE Interference Register Allocation (<code>regalloc.lua</code>)</h2>
      <p>
        After PE and SCC fusion inline callees and eliminate dead branches, many hardware registers sit idle while
        virtualized callee slots (<code>S&lt;k&gt;</code>) and PE temporaries (<code>tmp&lt;k&gt;</code>) still live
        in frame slots. <code>regalloc.run(body, exit_live)</code> builds an interference graph over the structured
        residual HIR:
      </p>
      <ul>
        <li>Values live at entry or external exits remain pinned to their contract homes.</li>
        <li>Dead-at-exit <code>S&lt;k&gt;</code> and <code>tmp&lt;k&gt;</code> are colored onto non-interfering <code>f0..f7</code> (proven <code>FLOAT</code>s) or <code>r0..r7</code> / <code>t0..t2</code> (words).</li>
        <li>Live-register 11-bit GC masks on heap <code>alloc</code>/<code>ralloc</code> statements are updated automatically!</li>
      </ul>

      <h2>2. Copy-and-Patch Stencils &amp; Hot/Cold Arena</h2>
      <p>
        <code>native/generate.lua</code> generates <strong>195,937</strong> specialized C stencils compiled in parallel
        across 16 parts by Clang. <code>native/extract.lua</code> reads ELF relocations and <code>objdump</code>
        boundaries to optimize layout: transforming <code>jcc L; jmp K; L:</code> into <code>j!cc K</code> and deleting
        trailing <code>jmp NEXT</code> trampolines — so <strong>195,675 of 195,937 stencils (99.87%)</strong> fall
        straight through into the next stencil!
      </p>

      <div class="diagram-block">
        <div class="diagram-header"><span>HOT / COLD EXECUTABLE ARENA &amp; LIVE PATCHING (native/backend.lua)</span><span class="diagram-tag">NATIVE ARENA</span></div>
<pre class="diagram">
  ┌────────────────────────────────────────────────────────┬───────────────────────────────────────┐
  │  <span class="hl-amber">HOT HALF (mainline native code, falls through)</span>        │  <span class="hl-cyan">COLD HALF (stubs &amp; slow paths)</span>       │
  ├────────────────────────────────────────────────────────┼───────────────────────────────────────┤
  │ [Hdr: State*, fp_limit] [iadd r0,r1,r2] [blt r0,r3]───▶│ [Stub #1: save regs, ret exit_id=1]   │
  │                                  │ (first taken!)      │ [Alloc slow path: call immix_gc]      │
  │                                  ▼                     │ [Side-exit arms of fused regions]     │
  │  <span class="hl-emerald">On first taken exit:</span>                                  └───────────────────────────────────────┘
  │   1. Compile target version.
  │   2. If <code>jmp Stub</code> is at the tail of the hot arena → <span class="hl-emerald">OVERWRITE jmp</span> (zero-branch fallthrough!).
  │   3. Else → <span class="hl-amber">PATCH rel32 displacement</span> directly to target!
  │   4. If a cold <code>if</code> arm is taken first → <span class="hl-violet">BRANCH FLIP</span> so the hot arm falls through inline!
  └────────────────────────────────────────────────────────────────────────────────────────────────┘
</pre>
      </div>

      <div class="anim-mount" data-anim="copy-patch"></div>

      <div class="callout violet">
        <div class="callout-title">C FFI With Zero Runtime Marshalling</div>
        <p>
          System V x86-64 passes integers and doubles in separate registers regardless of argument order. So
          <code>native/generate.lua</code> emits just 4 stencils per C type (<code>&lt;t&gt;arg</code>,
          <code>&lt;t&gt;cc</code>, <code>&lt;t&gt;ld</code>, <code>&lt;t&gt;st</code>) targeting a single staging
          prototype of 6 integers + 8 doubles (with <code>al</code> set for variadics like <code>printf</code>).
          Clang generates all the ABI moves and VM register saves statically!
        </p>
      </div>
    `
  },
  {
    id: "ch10",
    num: "10",
    title: "Immix Mark-Region GC & Benchmark Mastery",
    short: "native/rt.c · Immix GC · Benchmarks",
    files: ["native/rt.c", "native/abi.h"],
    html: `
      <div class="chapter-hero">
        <div class="chapter-kicker">Chapter 10 · Runtime Memory &amp; Real Performance</div>
        <h1>Non-Moving Immix GC &amp; Beating LuaJIT</h1>
        <p class="chapter-lead">
          Objects that escape both PE's allocation sinking and <code>escape.lua</code>'s <code>S0</code>/<code>S1</code>
          scope stacks land on LassoJIT's <strong>Immix mark-region collector</strong> in <code>native/rt.c</code>:
          bump-pointer fast, precise, non-moving, and requiring zero write barriers.
        </p>
        <div class="file-pills" data-files="native/rt.c,native/abi.h"></div>
      </div>

      <h2>1. Immix Heap Structure: 32 KiB Blocks &amp; 128-Byte Lines</h2>
      <p>
        Immix combines the bump-pointer allocation speed of a copying collector with the non-moving simplicity of
        mark-sweep:
      </p>

      <div class="diagram-block">
        <div class="diagram-header"><span>IMMIX 32 KiB BLOCK = 256 × 128-BYTE LINES (native/rt.c)</span><span class="diagram-tag">COLLECTOR</span></div>
<pre class="diagram">
  32 KiB Block:
  ┌──────────────┬────────┬────────┬────────┬────────┬────────┬────────┬────────┬───┐
  │ Line Marks + │ Line 2 │ Line 3 │ Line 4 │ Line 5 │ Line 6 │ Line 7 │ Line 8 │ … │
  │ Metadata     │ <span class="hl-emerald">[LIVE]</span> │ <span class="hl-dim"> free </span> │ <span class="hl-dim"> free </span> │ <span class="hl-emerald">[LIVE]</span> │ <span class="hl-dim"> free </span> │ <span class="hl-dim"> free </span> │ <span class="hl-dim"> free </span> │   │
  └──────────────┴────────┴───▲────┴────▲───┴────────┴───▲────┴────────┴────▲───┴───┘
                              │  Hole 1 │                │     Hole 2       │
                              └<span class="hl-cyan">cur..limit</span>                └── next hole! ────┘

  • <span class="hl-cyan">Fast path (inline stencil):</span>  <code>if (cur + bytes &lt;= limit) { p = cur; cur += bytes; }</code> (no C call!)
  • <span class="hl-amber">Epoch marking:</span> increment <code>heap.epoch++</code> — never clear old mark bits! Live objects mark spanned lines.
  • <span class="hl-emerald">Precise roots:</span> frame stack <code>mbase .. fp+extent</code> + 11-bit live reg <code>mask</code> + live <code>S0</code>/<code>S1</code> slices.
  • <span class="hl-violet">Sweeping:</span> 0 marked lines → <span class="hl-emerald">FREE</span> · some free lines → <span class="hl-amber">RECYCLABLE</span> · all marked → <span class="hl-rose">FULL</span>.
  • <span class="hl-rose">Audit mode:</span> swept lines are poisoned with <code>0xde</code> so any dangling pointer faults immediately!
</pre>
      </div>

      <div class="anim-mount" data-anim="immix-gc"></div>

      <h2>2. Real Measured Performance (Are We Fast Yet &amp; Core Suite)</h2>
      <p>
        Measured on AMD Ryzen 7 PRO 8840HS (Linux, Lua 5.4.8, Clang 22.1.8) across all 9 official <em>Are We Fast Yet</em>
        benchmarks and 6 core benchmarks — comparing PUC Lua 5.4.8, LassoJIT, and LuaJIT:
      </p>

      <table class="data-table">
        <thead>
          <tr><th>Benchmark</th><th>PUC Lua</th><th>LassoJIT</th><th>LuaJIT</th><th>vs PUC Lua</th><th>vs LuaJIT</th><th>Ver / Fus</th></tr>
        </thead>
        <tbody>
          <tr><td><strong>AWFY storage</strong></td><td>72.48 ms</td><td><strong>6.17 ms</strong></td><td>28.39 ms</td><td>11.8× faster</td><td><span class="hl-emerald">4.60× faster</span></td><td>69 / 6</td></tr>
          <tr><td><strong>AWFY towers</strong></td><td>84.66 ms</td><td><strong>5.09 ms</strong></td><td>9.93 ms</td><td>16.6× faster</td><td><span class="hl-emerald">1.95× faster</span></td><td>116 / 13</td></tr>
          <tr><td><strong>AWFY permute</strong></td><td>46.01 ms</td><td><strong>4.20 ms</strong></td><td>6.90 ms</td><td>11.0× faster</td><td><span class="hl-emerald">1.64× faster</span></td><td>69 / 8</td></tr>
          <tr><td><strong>AWFY list</strong></td><td>20.57 ms</td><td><strong>4.88 ms</strong></td><td>6.58 ms</td><td>4.2× faster</td><td><span class="hl-emerald">1.35× faster</span></td><td>115 / 19</td></tr>
          <tr><td><strong>AWFY bounce</strong></td><td>27.05 ms</td><td><strong>2.32 ms</strong></td><td>2.61 ms</td><td>11.7× faster</td><td><span class="hl-emerald">1.12× faster</span></td><td>101 / 20</td></tr>
          <tr><td><strong>Core sieve (10M)</strong></td><td>700.1 ms</td><td><strong>86.32 ms</strong></td><td>178.1 ms</td><td>8.1× faster</td><td><span class="hl-emerald">2.06× faster</span></td><td>36 / 7</td></tr>
          <tr><td><strong>Core queens (9)</strong></td><td>11.95 ms</td><td><strong>1.62 ms</strong></td><td>2.29 ms</td><td>7.4× faster</td><td><span class="hl-emerald">1.42× faster</span></td><td>83 / 31</td></tr>
          <tr><td><strong>AWFY Geomean (all 9)</strong></td><td>—</td><td>—</td><td>—</td><td><strong>8.5× faster</strong></td><td><span class="hl-emerald">1.26× faster</span></td><td>—</td></tr>
          <tr><td><strong>Core Geomean (all 6)</strong></td><td>—</td><td>—</td><td>—</td><td><strong>9.6× faster</strong></td><td><span class="hl-emerald">1.07–1.14× faster</span></td><td>—</td></tr>
        </tbody>
      </table>

      <div class="callout emerald">
        <div class="callout-title">You've Completed the Whole Architecture!</div>
        <p>
          From a single Futamura equation (<code>run(PE(INTERP, P), x) ≡ INTERP(P, x)</code>), LassoJIT derives
          type specialization, constant folding, allocation sinking, region fusion, interpreter compilation via green
          variables, and copy-and-patch native code — verified across 35,910 JIT test results with 0 failures!
        </p>
      </div>
    `
  }
];
