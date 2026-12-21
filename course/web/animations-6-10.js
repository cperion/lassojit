// Interactive Animations 7–11 (Chapters 6–10)
window.COURSE_ANIMATIONS = window.COURSE_ANIMATIONS || {};

/* ============================================================================
   ANIMATION 7: Partial Evaluator 3-Layer Workbench (Chapter 6)
   ============================================================================ */
window.COURSE_ANIMATIONS["pe-workbench"] = function (el) {
  const steps = [
    {
      op: "ENTRY Context",
      bindings: ["r0 → v1", "S0 → v2", "r1 → v3"],
      knowledge: ["v1 = INT 1", "v2 = INT 7", "tag(v3) = INT", "0 ≤ v3 < 10"],
      physical: ["r0 holds v1", "fp[0] holds v2", "r1 holds v3"],
      residual: ["; Entry: no moves needed"],
      narration: "<strong>Version Entry:</strong> PE separates <em>Logical Bindings</em>, <em>Knowledge</em>, and <em>Physical Locations</em>. Notice <code>r0</code> and <code>fp[0]</code> already hold their incoming words."
    },
    {
      op: "S0 := 7   (same exact word)",
      bindings: ["r0 → v1", "S0 → INT 7", "r1 → v3"],
      knowledge: ["v1 = INT 1", "v2 = INT 7", "tag(v3) = INT", "0 ≤ v3 < 10"],
      physical: ["r0 holds v1", "fp[0] holds v2 (=INT 7)", "r1 holds v3"],
      residual: ["; 0 instructions! pe.holds(fp[0], INT 7) is TRUE"],
      narration: "<strong>Zero-Cost Assignment:</strong> Assigning <code>INT 7</code> to <code>S0</code> checks <code>pe.holds(fp[0])</code> — it already contains exact bits <code>0xfff9000000000007</code>, so nothing is emitted!"
    },
    {
      op: "alloc p, 2  ; p[0] = r1  (Virtual Object!)",
      bindings: ["r0 → v1", "S0 → INT 7", "r1 → v3", "p → VObj#1"],
      knowledge: ["VObj#1.size = 2", "VObj#1[0] = v3", "VObj#1[1] = INT 0 (default)"],
      physical: ["r0 holds v1", "fp[0] holds v2", "r1 holds v3", "(VObj#1 NOT on heap!)"],
      residual: ["; 0 instructions! Allocation sunk into PE virtual heap"],
      narration: "<strong>Allocation Sinking:</strong> <code>alloc</code> stays completely virtual! Unwritten word <code>VObj#1[1]</code> defaults to <code>INT 0</code>."
    },
    {
      op: "r2 := load p, 0  +  1",
      bindings: ["r0 → v1", "r1 → v3", "r2 → v4 (=v3+1)", "p → VObj#1 (dead!)"],
      knowledge: ["tag(v4) = INT (proven!)", "1 ≤ v4 ≤ 10"],
      physical: ["r0 holds v1", "r1 holds v3", "r2 holds v4"],
      residual: ["iaddi r2, r1, 1   ; load forwarded from VObj#1[0]!"],
      narration: "<strong>Store-to-Load Forwarding + Range Proof:</strong> <code>load p, 0</code> forwards directly to <code>v3</code>! <code>VObj#1</code> is now dead and <strong>never allocated</strong>. Range <code>[1,10]</code> proves <code>iaddi</code> cannot overflow."
    },
    {
      op: "Exit Materialize: swap(r0 ↔ r1)",
      bindings: ["r0 → v3", "r1 → v1 (=INT 1)", "r2 → v4"],
      knowledge: ["v1 = INT 1 (reconstructible!)"],
      physical: ["r0 holds v3", "r1 holds v1", "r2 holds v4"],
      residual: ["mov    r0, r1     ; no temp needed!", "consti r1, 1      ; v1 is a known constant!"],
      narration: "<strong>Smart Parallel Move:</strong> Swapping <code>r0 ↔ r1</code> normally needs a scratch temp — but because <code>v1 = INT 1</code> is a known constant, PE simply overwrites <code>r0</code> and materializes <code>1</code> into <code>r1</code>!"
    }
  ];

  return window.createSteppedWidget(el, {
    badge: "ANIMATION 07",
    title: "PE 3-Layer State Workbench: Virtual Objects, Forwarding & Parallel Moves",
    steps,
    render(stage, s) {
      const list = (arr, cls) => arr.map(x => `<div class="chip ${cls}" style="margin-bottom:5px;display:block;">${x}</div>`).join("");
      stage.innerHTML = `
        <div class="chip amber" style="margin-bottom:12px;display:inline-block;">Op: ${s.op}</div>
        <div class="anim-grid-3" style="margin-bottom:12px;">
          <div class="panel-box"><div class="panel-label">1. Bindings (S.env)</div>${list(s.bindings, "cyan")}</div>
          <div class="panel-box"><div class="panel-label">2. Knowledge &amp; Ranges</div>${list(s.knowledge, "amber")}</div>
          <div class="panel-box"><div class="panel-label">3. Physical Locations</div>${list(s.physical, "emerald")}</div>
        </div>
        <div class="panel-box">
          <div class="panel-label">Emitted Residual HIR</div>
          <pre class="diagram pulse-highlight" style="padding:10px;background:var(--bg);border-radius:6px;font-size:12px;">${s.residual.join("\n")}</pre>
        </div>
      `;
    }
  });
};

/* ============================================================================
   ANIMATION 8: LBBV Generalization vs Green Variables (Chapter 7)
   ============================================================================ */
window.COURSE_ANIMATIONS["lbbv-green"] = function (el) {
  let greenMode = false;

  const normalSteps = [
    { versions: ["V1: ip=14, i=INT 0"], active: 0, note: "First visit to loop header compiles <b>V1</b> specialized to <code>i = INT 0</code>." },
    { versions: ["V1: ip=14, i=INT 0", "V2 (generalized): ip=14, tag(i)=INT"], active: 1, note: "Iteration 2 arrives with <code>i = INT 1</code>. Same skeleton as V1! Generalization drops the constant and keeps <code>tag(i)=INT</code>." },
    { versions: ["V1: ip=14, i=INT 0", "V2 (generalized): ip=14, tag(i)=INT (reused for i=1..999!)"], active: 1, note: "<strong>Termination Guaranteed:</strong> Iterations 2..999 all reuse <b>V2</b> directly — zero version explosion!" }
  ];

  const greenSteps = [
    { versions: ["V1: ip=14, pc=0 [GREEN] → guest OP_ADD"], active: 0, note: "With <code>(promote! pc)</code>, <code>pc=0</code> is inside the <b>skeleton</b>! PE folds <code>code[0] → OP_ADD</code> completely!" },
    { versions: ["V1: pc=0 → OP_ADD", "V2: pc=1 [GREEN] → guest OP_SUB"], active: 1, note: "Next iteration arrives with <code>pc=1</code>. Because <code>pc</code> is GREEN, skeletons differ → NOT generalized! PE folds <code>code[1] → OP_SUB</code>!" },
    { versions: ["V1: pc=0 → OP_ADD", "V2: pc=1 → OP_SUB", "V3: pc=2 [GREEN] → guest OP_JLT 0"], active: 2, note: "<strong>Guest Bytecode Compiled Away!</strong> The interpreter loop dissolves into straight native code for the guest program (<code>0.134s → 0.004s</code> on <code>interp.lisp</code>!)." }
  ];

  let idx = 0;
  function render() {
    const steps = greenMode ? greenSteps : normalSteps;
    if (idx >= steps.length) idx = steps.length - 1;
    const s = steps[idx];

    el.innerHTML = `
      <div class="anim-widget">
        <div class="anim-header">
          <div class="anim-title-wrap">
            <span class="anim-badge">ANIMATION 08</span>
            <span class="anim-title">LBBV Skeleton Generalization vs. Green Variables</span>
          </div>
          <div class="anim-controls">
            <button class="ctrl-btn ${!greenMode ? "active" : ""}" data-gm="0">Normal Loop Counter (i)</button>
            <button class="ctrl-btn ${greenMode ? "active" : ""}" data-gm="1">Green Variable (promote! pc)</button>
          </div>
        </div>
        <div class="anim-stage">
          <div class="pill-row">
            ${steps.map((_, i) => `<button class="ctrl-btn ${i === idx ? "active" : ""}" data-s="${i}">Visit ${i + 1}</button>`).join("")}
          </div>
          <div class="panel-box">
            <div class="panel-label">Compiled Version Table (${greenMode ? "Green pc in Skeleton" : "Normal Skeleton — Constants Generalized"})</div>
            <div style="display:flex;flex-direction:column;gap:8px;">
              ${s.versions.map((v, i) => `<div class="chip ${i === s.active ? (greenMode ? "emerald pulse-highlight" : "cyan pulse-highlight") : ""}" style="padding:10px;">${v}</div>`).join("")}
            </div>
          </div>
        </div>
        <div class="anim-narration">
          <span class="anim-step-pill">${greenMode ? "GREEN" : "GENERALIZE"}</span>
          <span>${s.note}</span>
        </div>
      </div>
    `;
    el.querySelectorAll("[data-gm]").forEach(b => b.onclick = () => { greenMode = b.dataset.gm === "1"; idx = 0; render(); });
    el.querySelectorAll("[data-s]").forEach(b => b.onclick = () => { idx = Number(b.dataset.s); render(); });
  }
  render();
  return { destroy() {} };
};

/* ============================================================================
   ANIMATION 9: Immediate SCC Cycle Detection & Fusion (Chapter 8)
   ============================================================================ */
window.COURSE_ANIMATIONS["scc-fusion"] = function (el) {
  const steps = [
    {
      stack: ["[A: loop_hdr]"],
      edges: [],
      fused: false,
      narration: "<strong>Step 1:</strong> Execution enters version <code>A</code> (loop header). Push singleton component <code>[A]</code> onto the active condensation stack."
    },
    {
      stack: ["[A: loop_hdr]", "[B: call_helper]"],
      edges: ["A → B (static)"],
      fused: false,
      narration: "<strong>Step 2:</strong> Static edge <code>A → B</code> enters helper call site. <code>[B]</code> is not on stack → push <code>[B]</code>."
    },
    {
      stack: ["[A: loop_hdr]", "[B: call_helper]", "[C: helper_ret]"],
      edges: ["A → B (static)", "B → C (call)"],
      fused: false,
      narration: "<strong>Step 3:</strong> Call enters helper <code>C</code>. Push <code>[C]</code>. So far, returning from <code>C</code> would exit dynamically back to Lua!"
    },
    {
      stack: ["[A: loop_hdr]", "[B: call_helper]", "[C: helper_ret]"],
      edges: ["A → B", "B → C", "C → A (CYCLE CLOSED!)"],
      fused: "closing",
      narration: "<strong>Step 4 — Lasso Closed!</strong> Dynamic return edge <code>C → A</code> targets <code>[A]</code> which is <em>already on the stack</em>! Immediately contract suffix <code>[A, B, C]</code> into one cyclic SCC!"
    },
    {
      stack: ["[SCC {A, B, C} — FUSED!]"],
      edges: ["A ──(inline B)──(inline C)──▶ A (native loop!)"],
      fused: true,
      narration: "<strong>Step 5 — Immediate Fusion:</strong> <code>fusion.lua</code> re-walks original <code>INTERP</code> HIR from label <code>A</code>, inlining <code>B</code> and <code>C</code>, cancelling <code>fp</code> shifts &amp; saves, and patching all incoming edges to the fused native loop! (<code>165×</code> faster on <code>fib</code>!)"
    }
  ];

  return window.createSteppedWidget(el, {
    badge: "ANIMATION 09",
    title: "The Lasso: Active Condensation Stack & Immediate SCC Fusion",
    steps,
    render(stage, s) {
      const boxCls = s.fused === true ? "emerald pulse-highlight" : s.fused === "closing" ? "rose pulse-highlight" : "cyan";
      stage.innerHTML = `
        <div class="anim-grid-2">
          <div class="panel-box">
            <div class="panel-label">Active Condensation Stack (lbbv.run)</div>
            <div style="display:flex;flex-direction:column-reverse;gap:6px;min-height:120px;justify-content:flex-start;">
              ${s.stack.map(item => `<div class="chip ${boxCls}" style="padding:9px 12px;text-align:center;font-weight:700;">${item}</div>`).join("")}
            </div>
          </div>
          <div class="panel-box">
            <div class="panel-label">Observed Version Graph</div>
            <div style="display:flex;flex-direction:column;gap:6px;">
              ${s.edges.length ? s.edges.map(e => `<div class="chip ${e.includes("CYCLE") ? "rose" : e.includes("inline") ? "emerald" : "amber"}">${e}</div>`).join("") : '<span class="hl-dim">No edges taken yet</span>'}
            </div>
          </div>
        </div>
      `;
    }
  });
};

/* ============================================================================
   ANIMATION 10: Copy-and-Patch Stencil Assembler & Arena Patcher (Chapter 9)
   ============================================================================ */
window.COURSE_ANIMATIONS["copy-patch"] = function (el) {
  const steps = [
    {
      hot: ["[0x00] iadd r0,r1,r2  (14B)", "[0x0E] blt r0,r3 → <HOLE:REL32>"],
      cold: ["[0x8000] Stub #1: save regs, ret exit=1"],
      patch: "Select stencils from 195,937 precompiled Clang preserve_none templates.",
      narration: "<strong>1. Copy Stencils:</strong> <code>native/backend.lua</code> copies raw machine bytes for <code>iadd</code> (which falls straight through!) and <code>blt</code> into the Hot Arena."
    },
    {
      hot: ["[0x00] iadd r0,r1,r2  (14B)", "[0x0E] blt r0,r3 → 0x8000 (Stub #1)"],
      cold: ["[0x8000] Stub #1: save regs, ret exit=1"],
      patch: "Patched REL32 hole to Cold Stub #1 (target not yet compiled!).",
      narration: "<strong>2. Lazy Exit Stub:</strong> Before the target block has ever run, the branch points to a tiny Cold Stub that returns <code>exit_id=1</code> to Lua."
    },
    {
      hot: ["[0x00] iadd r0,r1,r2  (14B)", "[0x0E] blt r0,r3 → 0x8000 (TAKEN!)", "[0x18] (compiling target V2...)"],
      cold: ["[0x8000] Stub #1 HIT! → Lua compiles V2"],
      patch: "First taken branch hits Stub #1 → LBBV compiles V2 at 0x18!",
      narration: "<strong>3. First Taken Exit:</strong> Execution hits Stub #1, returning to Lua once. <code>lbbv.lua</code> compiles target version <code>V2</code> right at the end of the Hot Arena."
    },
    {
      hot: ["[0x00] iadd r0,r1,r2  (14B)", "[0x0E] blt r0,r3 → 0x18 (PATCHED!)", "[0x18] V2: imul r0,r0,r2 (fallthrough!)"],
      cold: ["[0x8000] Stub #1 (never hit again!)"],
      patch: "backend.patch() overwrote the 4-byte rel32 in place! (Or overwrote a trailing jmp for zero-branch fallthrough!)",
      narration: "<strong>4. Live Native Linking:</strong> The 4-byte displacement is patched directly to <code>0x18</code>. From now on, native code runs straight from V1 to V2 with <strong>zero returns to Lua</strong>!"
    }
  ];

  return window.createSteppedWidget(el, {
    badge: "ANIMATION 10",
    title: "Copy-and-Patch Hot/Cold Arena & Live Jump Patching",
    steps,
    render(stage, s) {
      stage.innerHTML = `
        <div class="anim-grid-2" style="margin-bottom:10px;">
          <div class="panel-box">
            <div class="panel-label">Hot Arena (Executable Mainline)</div>
            ${s.hot.map(x => `<div class="chip ${x.includes("PATCHED") ? "emerald pulse-highlight" : x.includes("TAKEN") ? "rose" : "amber"}" style="display:block;margin-bottom:6px;">${x}</div>`).join("")}
          </div>
          <div class="panel-box">
            <div class="panel-label">Cold Arena (Stubs &amp; Slow Paths)</div>
            ${s.cold.map(x => `<div class="chip ${x.includes("HIT") ? "rose pulse-highlight" : "cyan"}" style="display:block;margin-bottom:6px;">${x}</div>`).join("")}
          </div>
        </div>
        <div class="chip violet" style="display:block;padding:8px 12px;">${s.patch}</div>
      `;
    }
  });
};

/* ============================================================================
   ANIMATION 11: Immix Mark-Region GC Simulator (Chapter 10)
   ============================================================================ */
window.COURSE_ANIMATIONS["immix-gc"] = function (el) {
  let epoch = 1;
  // 16 simulated 128-byte lines in a block
  let lines = Array.from({ length: 16 }, () => ({ state: "free", obj: null, root: false }));
  let nextObjId = 1;
  let msg = "Click <b>Alloc Object</b> to bump-allocate into free line holes, then toggle roots and run <b>Immix GC</b>!";

  function allocObj(sizeLines) {
    for (let i = 0; i <= lines.length - sizeLines; i++) {
      let ok = true;
      for (let k = 0; k < sizeLines; k++) if (lines[i + k].state !== "free") ok = false;
      if (ok) {
        const id = "Obj#" + (nextObjId++);
        for (let k = 0; k < sizeLines; k++) {
          lines[i + k] = { state: "alloc", obj: id, root: true };
        }
        msg = `<strong>Fast-path bump alloc:</strong> Placed <code>${id}</code> (${sizeLines * 128}B) in hole at Line ${i}..${i + sizeLines - 1}. Click any line to toggle reachability from roots!`;
        render();
        return;
      }
    }
    msg = `<span class="hl-rose">No contiguous hole of ${sizeLines} line(s) left!</span> Run <b>Immix GC</b> to sweep dead lines into recyclable holes!`;
    render();
  }

  function runGC() {
    epoch++;
    let liveCount = 0, sweptCount = 0;
    lines.forEach(l => {
      if (l.state === "alloc" || l.state === "live") {
        if (l.root) { l.state = "live"; liveCount++; }
        else { l.state = "poison"; l.obj = "0xde"; l.root = false; sweptCount++; }
      }
    });
    const blkStatus = liveCount === 0 ? "FREE" : liveCount === lines.length ? "FULL" : "RECYCLABLE";
    msg = `<strong>GC Epoch #${epoch} Complete:</strong> Marked <b>${liveCount}</b> live lines (0 pointers moved!), poisoned <b>${sweptCount}</b> dead lines with <code>0xde</code>, block classified <b>${blkStatus}</b>. Click <b>Reclaim Holes</b> or allocate!`;
    render();
  }

  function reclaim() {
    lines.forEach(l => { if (l.state === "poison") { l.state = "free"; l.obj = null; } });
    msg = "<strong>Holes Ready:</strong> Swept lines are now free holes ready for O(1) bump-pointer allocation!";
    render();
  }

  function render() {
    const cells = lines.map((l, i) => {
      const cls = l.state === "live" ? "emerald" : l.state === "alloc" ? (l.root ? "cyan" : "amber") : l.state === "poison" ? "rose" : "";
      const tag = l.state === "free" ? "free" : l.state === "poison" ? "0xde" : `${l.obj}${l.root ? " ★" : " (dead)"}`;
      return `<button class="chip ${cls}" data-line="${i}" style="padding:8px 4px;text-align:center;cursor:pointer;font-size:11px;">
        <div style="opacity:0.65;font-size:9.5px;">L${i}</div><div>${tag}</div>
      </button>`;
    }).join("");

    el.innerHTML = `
      <div class="anim-widget">
        <div class="anim-header">
          <div class="anim-title-wrap">
            <span class="anim-badge">ANIMATION 11</span>
            <span class="anim-title">Immix Mark-Region Non-Moving GC Simulator</span>
          </div>
          <div class="chip violet">Epoch #${epoch}</div>
        </div>
        <div class="anim-stage">
          <div class="pill-row">
            <button class="ctrl-btn" data-act="alloc1">+ Alloc Record (1 line)</button>
            <button class="ctrl-btn" data-act="alloc2">+ Alloc Grow (2 lines)</button>
            <button class="ctrl-btn active" data-act="gc">⚡ Run Immix GC</button>
            <button class="ctrl-btn" data-act="reclaim">♻ Reclaim Holes</button>
            <button class="ctrl-btn" data-act="reset">↺ Reset</button>
          </div>
          <div class="panel-box">
            <div class="panel-label">Immix Block (16 × 128-Byte Lines · Click an allocated object to drop/keep its root ★)</div>
            <div style="display:grid;grid-template-columns:repeat(4,1fr);gap:6px;">${cells}</div>
          </div>
        </div>
        <div class="anim-narration">
          <span class="anim-step-pill">IMMIX</span>
          <span>${msg}</span>
        </div>
      </div>
    `;

    el.querySelector('[data-act="alloc1"]').onclick = () => allocObj(1);
    el.querySelector('[data-act="alloc2"]').onclick = () => allocObj(2);
    el.querySelector('[data-act="gc"]').onclick = runGC;
    el.querySelector('[data-act="reclaim"]').onclick = reclaim;
    el.querySelector('[data-act="reset"]').onclick = () => {
      epoch = 1; nextObjId = 1;
      lines = Array.from({ length: 16 }, () => ({ state: "free", obj: null, root: false }));
      msg = "Block reset. Allocate objects and test Immix hole recycling!";
      render();
    };
    el.querySelectorAll("[data-line]").forEach(btn => {
      btn.onclick = () => {
        const i = Number(btn.dataset.line);
        const obj = lines[i].obj;
        if (!obj || lines[i].state === "poison") return;
        const newRoot = !lines[i].root;
        lines.forEach(l => { if (l.obj === obj) l.root = newRoot; });
        msg = newRoot
          ? `<code>${obj}</code> is now <b>reachable</b> from roots (frame stack / 11-bit reg mask / S0-S1).`
          : `<code>${obj}</code> is now <b>unreachable (dead)</b> — next GC will sweep &amp; poison its lines with <code>0xde</code>!`;
        render();
      };
    });
  }

  // Seed with 3 initial objects (one dead) so the user immediately sees an interesting state
  allocObj(1); allocObj(2); allocObj(1);
  lines.forEach(l => { if (l.obj === "Obj#2") l.root = false; });
  msg = "Seeded with 3 objects (<code>Obj#2</code> is unreachable). Click <b>⚡ Run Immix GC</b> to watch non-moving epoch marking &amp; <code>0xde</code> audit poisoning!";
  render();
  return { destroy() {} };
};
