// Interactive Animations 1–6 (Chapters 1–5)
window.COURSE_ANIMATIONS = window.COURSE_ANIMATIONS || {};

// Shared helper to create a stepped playable animation widget
window.createSteppedWidget = function (el, cfg) {
  let step = 0;
  let timer = null;
  const total = cfg.steps.length;

  el.innerHTML = `
    <div class="anim-widget">
      <div class="anim-header">
        <div class="anim-title-wrap">
          <span class="anim-badge">${cfg.badge || "INTERACTIVE"}</span>
          <span class="anim-title">${cfg.title}</span>
        </div>
        <div class="anim-controls">
          ${cfg.extraControls || ""}
          <button class="ctrl-btn" data-act="prev">◀ Step</button>
          <button class="ctrl-btn active" data-act="play">▶ Play</button>
          <button class="ctrl-btn" data-act="next">Step ▶</button>
          <button class="ctrl-btn" data-act="reset">↺</button>
        </div>
      </div>
      <div class="anim-stage"></div>
      <div class="anim-narration">
        <span class="anim-step-pill"></span>
        <span class="anim-narr-text"></span>
      </div>
    </div>
  `;

  const stage = el.querySelector(".anim-stage");
  const pill = el.querySelector(".anim-step-pill");
  const narr = el.querySelector(".anim-narr-text");
  const playBtn = el.querySelector('[data-act="play"]');

  function stop() {
    if (timer) { clearInterval(timer); timer = null; }
    playBtn.textContent = "▶ Play";
  }

  function render() {
    const s = cfg.steps[step];
    pill.textContent = `Step ${step + 1} / ${total}`;
    narr.innerHTML = s.narration;
    cfg.render(stage, s, step);
  }

  el.querySelector('[data-act="prev"]').onclick = () => { stop(); step = Math.max(0, step - 1); render(); };
  el.querySelector('[data-act="next"]').onclick = () => { stop(); step = Math.min(total - 1, step + 1); render(); };
  el.querySelector('[data-act="reset"]').onclick = () => { stop(); step = 0; render(); };
  playBtn.onclick = () => {
    if (timer) { stop(); return; }
    if (step >= total - 1) step = 0;
    playBtn.textContent = "⏸ Pause";
    render();
    timer = setInterval(() => {
      if (step < total - 1) { step++; render(); }
      else { stop(); }
    }, cfg.interval || 1900);
  };

  render();
  return { destroy: stop, rerender: render, setStep: (n) => { stop(); step = n; render(); } };
};

/* ============================================================================
   ANIMATION 1: End-to-End Pipeline Tracer (Chapter 1)
   ============================================================================ */
window.COURSE_ANIMATIONS["pipeline-tracer"] = function (el) {
  const stages = [
    {
      name: "1. Source HIR", file: "lisp.lua", color: "cyan",
      code: `(defun sum (n)\n  (let ((s 0) (i 0))\n    (while (< i n)\n      (set! s (+ s i))\n      (set! i (+ i 1)))\n    s))`,
      meta: "Structured AST → HIR statements (no jumps, only if/loop/block).",
      narration: "<strong>Source HIR:</strong> <code>lisp.lua</code> parses LassoLisp into structured HIR with named locals <code>n, s, i</code>."
    },
    {
      name: "2. Expand Library", file: "expand.lua", color: "cyan",
      code: `loop:\n  tag t1, i; tag t2, n\n  if !(t1==INT && t2==INT) -> float_cmp\n  lt c, i, n; if !c -> break\n  tag t3, s; if t3==TABLE -> call @add\n  bin add, s, s, i\n  bin add, i, i, 1`,
      meta: "All dynamic type checks, @add hooks, and % guards become ordinary HIR.",
      narration: "<strong>Expansion:</strong> <code>expand.lua</code> lowers <code>+</code> and <code>&lt;</code> into explicit <code>tag</code> checks and metatable hooks — PE will fold them later!"
    },
    {
      name: "3. Escape Proof", file: "escape.lua", color: "emerald",
      code: `; Call-graph SCC: [sum]\n; Allocations: none (0 HEAP, 0 D, 0 T)\n; Pure scalar loop → zero smark/sreset needed!`,
      meta: "Non-escaping objects would be assigned R_T (T(D)) or R_D (D).",
      narration: "<strong>Escape Proof:</strong> <code>escape.lua</code> proves allocation lifetimes over call-graph SCCs before static PE."
    },
    {
      name: "4. Lower & Image", file: "lower.lua / image.lua", color: "violet",
      code: `frame locals=3, bank={n:r0, s:r1, i:r2}\nip=0:  consti 0 -> r1     ; s = 0\nip=3:  consti 0 -> r2     ; i = 0\nip=6:  loop\nip=7:    lt r2, r0 -> t0  ; t0 = (i < n)\nip=11:   if t0 ... else break`,
      meta: "Sethi-Ullman schedules onto t0..t2; loop-weighted banking picks r0..r2.",
      narration: "<strong>Lowering &amp; Image:</strong> <code>lower.lua</code> assigns <code>r0..r2</code> and serializes structured varint LIR into the bytecode image."
    },
    {
      name: "5. LBBV + PE", file: "lbbv.lua / pe.lua", color: "amber",
      code: `; Specialize INTERP at ip=6 with Context:\n;   r0=INT, r1=INT, r2=INT (0 <= r2 < r0)\n; ALL tag checks FOLD AWAY!\n; i + 1 proven to fit int32 → no overflow check!`,
      meta: "PE runs INTERP with known ip; dispatch & type guards vanish completely.",
      narration: "<strong>LBBV + PE:</strong> <code>pe.lua</code> walks <code>INTERP</code> at known <code>ip</code>. Every dispatch and proven tag check vanishes!"
    },
    {
      name: "6. SCC Fusion & Native", file: "fusion.lua / backend.lua", color: "emerald",
      code: `L_loop:                       ; Hot Arena @ 0x7f..1040\n  cmp   r13d, r12d            ; blt r2, r0 (monomorphic INT!)\n  jge   L_exit                ; cold exit stub\n  add   ebx, r13d             ; iadd r1, r1, r2 (jo → float)\n  add   r13d, 1               ; iaddi r2, r2, 1 (no overflow!)\n  jmp   L_loop                ; direct native loop, 0 Lua returns`,
      meta: "Copy-and-patch Clang preserve_none stencils, 99.87% fallthrough!",
      narration: "<strong>Fused Native x86-64:</strong> <code>fusion.lua</code> closes the loop SCC and <code>native/backend.lua</code> copies &amp; patches monomorphic stencils into the hot arena!"
    }
  ];

  return window.createSteppedWidget(el, {
    badge: "ANIMATION 01",
    title: "Live Pipeline Tracer: From LassoLisp to Patched x86-64",
    steps: stages,
    render(stage, s, idx) {
      const nodes = stages.map((st, i) => {
        const active = i === idx;
        const done = i < idx;
        const cls = active ? `${st.color} pulse-highlight` : (done ? "emerald" : "");
        return `<div class="chip ${cls}" style="padding:7px 10px;${active ? "font-weight:700;" : ""}">${st.name}</div>${i < stages.length - 1 ? '<span class="hl-dim">→</span>' : ""}`;
      }).join("");

      stage.innerHTML = `
        <div style="display:flex;flex-wrap:wrap;align-items:center;gap:6px;margin-bottom:14px;">${nodes}</div>
        <div class="anim-grid-2">
          <div class="panel-box">
            <div class="panel-label">Active Stage Output (${s.file})</div>
            <pre class="diagram" style="padding:10px;background:var(--bg);border-radius:6px;font-size:12px;">${s.code}</pre>
          </div>
          <div class="panel-box" style="display:flex;flex-direction:column;justify-content:center;gap:10px;">
            <div class="panel-label">What Changed Here</div>
            <div style="font-size:14px;color:var(--text);">${s.meta}</div>
            <div class="chip ${s.color}" style="align-self:flex-start;">Stage ${idx + 1} of ${stages.length} · ${s.file}</div>
          </div>
        </div>
      `;
    }
  });
};

/* ============================================================================
   ANIMATION 2: First Futamura Projection Visualizer (Chapter 1)
   ============================================================================ */
window.COURSE_ANIMATIONS["futamura-add"] = function (el) {
  const cases = [
    {
      label: "x = INT 41 (exact constant)",
      known: "r0 → v1,  v1 = INT 41",
      interp: "1. Read r0 → INT 41\n2. Check tag(r0)==INT → TRUE (folded!)\n3. alu.add(41, 1) → INT 42\n4. Check tag(res)==INT → TRUE (folded!)",
      residual: "; 0 instructions emitted!\n; PE binds r0 → INT 42 in S.env",
      badge: "emerald",
      narration: "<strong>Constant Folding:</strong> Because <code>x = INT 41</code> is exact, both arithmetic and the downstream <code>INT</code> check disappear. Zero residual instructions!"
    },
    {
      label: "x = INT 2147483647 (int32 max)",
      known: "r0 → v1,  v1 = INT 2147483647",
      interp: "1. Read r0 → INT 2147483647\n2. alu.add(2147483647, 1) → overflows int32!\n3. Exact result → FLOAT 2147483648.0\n4. tag(res)==INT → FALSE (folded!)",
      residual: "; 0 arithmetic instructions!\n; PE knows r0 = FLOAT 2147483648.0",
      badge: "amber",
      narration: "<strong>Exact Overflow Folding:</strong> <code>alu.lua</code> promotes <code>2147483647 + 1</code> to <code>FLOAT 2147483648.0</code> at compile time — matching guest arithmetic bit-for-bit!"
    },
    {
      label: "x is INT, 0 ≤ x < 10 (bounded range)",
      known: "r0 → v1,  tag(v1)=INT,  range=[0, 9]",
      interp: "1. tag(r0)==INT → TRUE (folded!)\n2. range(v1 + 1) = [1, 10] ⊆ [-2³¹, 2³¹-1]\n3. Result GUARANTEED INT!\n4. Downstream tag(res)==INT → TRUE (folded!)",
      residual: "iaddi  r0, r0, 1   ; direct immediate add!\n                   ; NO overflow jump, NO tag test!",
      badge: "cyan",
      narration: "<strong>Interval Range Proof:</strong> PE doesn't know <code>x</code>'s exact value, but proves <code>1 ≤ x+1 ≤ 10</code> fits in int32 — selecting the fast immediate <code>iaddi</code> stencil and folding away the later tag check!"
    },
    {
      label: "x is INT, unbounded",
      known: "r0 → v1,  tag(v1)=INT,  range=[-2³¹, 2³¹-1]",
      interp: "1. tag(r0)==INT → TRUE (folded!)\n2. range(v1 + 1) = [-2³¹+1, 2³¹] → MAY OVERFLOW!\n3. Result could be INT or FLOAT\n4. Downstream tag(res)==INT MUST stay!",
      residual: "iadd   r0, r0, K(1) ; checks JO → float slow path\ntag    t0, r0       ; residual tag check kept",
      badge: "rose",
      narration: "<strong>Soundness First:</strong> Without a tighter range bound, <code>x + 1</code> might overflow to <code>FLOAT</code>. PE keeps the overflow-safe <code>iadd</code> stencil and cannot assume the result is <code>INT</code>."
    }
  ];

  return window.createSteppedWidget(el, {
    badge: "ANIMATION 02",
    title: "Futamura Projection: Specializing r0 = r0 + 1 Under 4 Knowledge States",
    steps: cases,
    render(stage, s, idx) {
      const tabs = cases.map((c, i) =>
        `<button class="ctrl-btn ${i === idx ? "active" : ""}" data-pick="${i}">${c.label}</button>`
      ).join("");
      stage.innerHTML = `
        <div class="pill-row">${tabs}</div>
        <div class="anim-grid-3">
          <div class="panel-box">
            <div class="panel-label">Entry Context Knowledge</div>
            <div class="chip ${s.badge}" style="display:block;padding:10px;">${s.known}</div>
          </div>
          <div class="panel-box">
            <div class="panel-label">PE Evaluating INTERP Handler</div>
            <pre class="diagram" style="padding:8px;font-size:11.5px;background:var(--bg);border-radius:6px;">${s.interp}</pre>
          </div>
          <div class="panel-box">
            <div class="panel-label">Residual Code Emitted</div>
            <pre class="diagram pulse-highlight" style="padding:8px;font-size:11.5px;background:var(--bg);border-radius:6px;border:1px solid var(--${s.badge});">${s.residual}</pre>
          </div>
        </div>
      `;
      stage.querySelectorAll("[data-pick]").forEach(btn => {
        btn.onclick = () => {
          const w = el._widgetRef;
          if (w) w.setStep(Number(btn.dataset.pick));
        };
      });
    }
  });
};

/* ============================================================================
   ANIMATION 3: Interactive 64-Bit NaN-Box Bit Explorer (Chapter 2)
   ============================================================================ */
window.COURSE_ANIMATIONS["nanbox-explorer"] = function (el) {
  const presets = [
    { label: "INT 42", kind: "INT", hex: "fff900000000002a", note: "Tag 0xfff9 in bits 63..48; signed int32 0x0000002a (42) in bits 31..0." },
    { label: "INT -1", kind: "INT", hex: "fff90000ffffffff", note: "Two's complement int32 -1 is 0xffffffff in the low 32 bits; upper 16 bits stay 0xfff9." },
    { label: "INT 0", kind: "INT", hex: "fff9000000000000", note: "INT 0 is 0xfff9000000000000 — NOT all-zero bits! Allocator initializes fresh words to this." },
    { label: "FLOAT +0.0", kind: "FLOAT", hex: "0000000000000000", note: "All-zero 64-bit word is IEEE-754 +0.0 (word < 0xfff9000000000000). Zero boxing!" },
    { label: "FLOAT 3.14159", kind: "FLOAT", hex: "400921f9f01b866e", note: "Raw IEEE-754 double bits! Same bits in a word register and in XMM f0..f7." },
    { label: "CANON_NAN", kind: "FLOAT", hex: "7ff8000000000000", note: "Every floating-point NaN is canonicalized to 0x7ff8... so 0xfff9+ stays free for tags." },
    { label: "2147483647 + 1", kind: "FLOAT", hex: "41e0000000000000", note: "INT overflow! 2^31 does not fit int32, so alu.lua & iadd promote it to FLOAT 2147483648.0." },
    { label: "Heap PTR", kind: "PTR", hex: "fffa00007f4a2080", note: "Tag 0xfffa + 48-bit x86-64 Box* address. Precise Immix GC checks (x >> 48) == 0xfffa!" }
  ];

  let cur = 0;
  function hexToBits(h) {
    return h.split("").map(c => parseInt(c, 16).toString(2).padStart(4, "0")).join("");
  }

  function render() {
    const p = presets[cur];
    const bits = hexToBits(p.hex);
    const kindColor = p.kind === "INT" ? "amber" : p.kind === "PTR" ? "emerald" : "cyan";
    const isDbl = p.kind === "FLOAT";
    const isInt = p.kind === "INT";
    const isPtr = p.kind === "PTR";

    const bitCells = bits.split("").map((b, i) => {
      const bitIdx = 63 - i;
      let col = "var(--text-dim)";
      let bg = "var(--surface-3)";
      if (p.kind === "FLOAT") {
        if (bitIdx === 63) { col = "var(--rose)"; bg = "var(--rose-soft)"; }
        else if (bitIdx >= 52) { col = "var(--violet)"; bg = "var(--violet-soft)"; }
        else { col = "var(--cyan)"; bg = "var(--cyan-soft)"; }
      } else if (p.kind === "INT") {
        if (bitIdx >= 48) { col = "var(--amber)"; bg = "var(--amber-soft)"; }
        else if (bitIdx < 32) { col = "var(--emerald)"; bg = "var(--emerald-soft)"; }
      } else {
        if (bitIdx >= 48) { col = "var(--emerald)"; bg = "var(--emerald-soft)"; }
        else { col = "var(--cyan)"; bg = "var(--cyan-soft)"; }
      }
      return `<div style="width:100%;text-align:center;font-family:var(--mono);font-size:11px;padding:4px 0;border-radius:3px;color:${col};background:${bg};font-weight:700;">${b}</div>`;
    });

    el.innerHTML = `
      <div class="anim-widget">
        <div class="anim-header">
          <div class="anim-title-wrap">
            <span class="anim-badge">ANIMATION 03</span>
            <span class="anim-title">Interactive 64-Bit NaN-Boxing Bit Explorer</span>
          </div>
          <div class="chip ${kindColor}">0x${p.hex.match(/.{4}/g).join("_")}</div>
        </div>
        <div class="anim-stage">
          <div class="pill-row">
            ${presets.map((pr, i) => `<button class="ctrl-btn ${i === cur ? "active" : ""}" data-p="${i}">${pr.label}</button>`).join("")}
          </div>
          <div class="panel-box" style="margin-bottom:12px;">
            <div class="panel-label">Bits 63 → 32 (Upper 32 bits: Tag / Sign+Exp)</div>
            <div style="display:grid;grid-template-columns:repeat(32,1fr);gap:2px;margin-bottom:10px;">${bitCells.slice(0, 32).join("")}</div>
            <div class="panel-label">Bits 31 → 0 (Lower 32 bits: int32 / Mantissa / Ptr low)</div>
            <div style="display:grid;grid-template-columns:repeat(32,1fr);gap:2px;">${bitCells.slice(32).join("")}</div>
          </div>
          <div class="anim-grid-3">
            <div class="panel-box">
              <div class="panel-label">is_double(x)</div>
              <div class="chip ${isDbl ? "cyan" : ""}">${isDbl ? "TRUE (x < 0xfff9...)" : "false"}</div>
            </div>
            <div class="panel-box">
              <div class="panel-label">is_int(x)</div>
              <div class="chip ${isInt ? "amber" : ""}">${isInt ? "TRUE (x>>48 == 0xfff9)" : "false"}</div>
            </div>
            <div class="panel-box">
              <div class="panel-label">is_ptr(x)</div>
              <div class="chip ${isPtr ? "emerald" : ""}">${isPtr ? "TRUE (x>>48 == 0xfffa)" : "false"}</div>
            </div>
          </div>
        </div>
        <div class="anim-narration">
          <span class="anim-step-pill">${p.kind}</span>
          <span>${p.note}</span>
        </div>
      </div>
    `;
    el.querySelectorAll("[data-p]").forEach(b => {
      b.onclick = () => { cur = Number(b.dataset.p); render(); };
    });
  }
  render();
  return { destroy() {} };
};

/* ============================================================================
   ANIMATION 4: Record Shape Transitions & Typed Grow Widening (Chapter 3)
   ============================================================================ */
window.COURSE_ANIMATIONS["shapes-grows"] = function (el) {
  let mode = "record";
  let fields = [];
  let growKind = "empty";
  let growElems = [];

  function render() {
    if (mode === "record") {
      const inlineSlots = Array.from({ length: 8 }, (_, i) => {
        const f = fields[i];
        return f
          ? `<div class="chip ${f.kind === "INT" ? "amber" : f.kind === "FLOAT" ? "cyan" : "violet"}">slot ${i}: <b>${f.name}</b> (${f.kind})</div>`
          : `<div class="chip" style="opacity:0.45;">slot ${i}: empty</div>`;
      }).join("");
      const extSlots = fields.slice(8).map((f, i) =>
        `<div class="chip rose">EXT[${i}]: <b>${f.name}</b> (${f.kind})</div>`
      ).join("");

      el.innerHTML = `
        <div class="anim-widget">
          <div class="anim-header">
            <div class="anim-title-wrap">
              <span class="anim-badge">ANIMATION 04</span>
              <span class="anim-title">Inline-8 Record Shapes &amp; Typed Grow Widening</span>
            </div>
            <div class="anim-controls">
              <button class="ctrl-btn active" data-mode="record">Inline-8 Record</button>
              <button class="ctrl-btn" data-mode="grow">Typed Grow</button>
            </div>
          </div>
          <div class="anim-stage">
            <div class="pill-row">
              <button class="ctrl-btn" data-add="x:INT">+ t.x = 10 (INT)</button>
              <button class="ctrl-btn" data-add="y:FLOAT">+ t.y = 3.5 (FLOAT)</button>
              <button class="ctrl-btn" data-add="widen_x">+ t.x = 1.5 (Widen x→0)</button>
              <button class="ctrl-btn" data-add="fill8">+ Fill to 8 inline slots</button>
              <button class="ctrl-btn" data-add="overflow">+ Add 9th field (EXT!)</button>
              <button class="ctrl-btn" data-add="reset">↺ Reset</button>
            </div>
            <div class="panel-box" style="margin-bottom:10px;">
              <div class="panel-label">112-Byte Inline Record (fits in 1 × 128B Immix line!) · Shape ID #${fields.length}</div>
              <div style="display:grid;grid-template-columns:repeat(4,1fr);gap:6px;">${inlineSlots}</div>
            </div>
            <div class="panel-box">
              <div class="panel-label">EXT Overflow Val-Grow (${fields.length > 8 ? "ALLOCATED" : "0 / unused"})</div>
              <div style="display:flex;flex-wrap:wrap;gap:6px;">${extSlots || '<span class="hl-dim">No overflow yet — all lookups compile to 1 single field load/store!</span>'}</div>
            </div>
          </div>
          <div class="anim-narration">
            <span class="anim-step-pill">SHAPE #${fields.length}</span>
            <span>Each field addition transitions the record's <code>SHAPE</code>. Inline slots 0..7 fold <code>slot &lt; 8</code> at PE time and carry monotonic <code>fkind</code> tags so field loads need zero runtime type checks!</span>
          </div>
        </div>
      `;
    } else {
      const kColor = growKind === "i32" ? "amber" : growKind === "f64" ? "cyan" : growKind === "val" ? "rose" : "emerald";
      const bytesPer = growKind === "i32" ? 4 : growKind === "f64" || growKind === "val" ? 8 : 0;
      el.innerHTML = `
        <div class="anim-widget">
          <div class="anim-header">
            <div class="anim-title-wrap">
              <span class="anim-badge">ANIMATION 04</span>
              <span class="anim-title">Inline-8 Record Shapes &amp; Typed Grow Widening</span>
            </div>
            <div class="anim-controls">
              <button class="ctrl-btn" data-mode="record">Inline-8 Record</button>
              <button class="ctrl-btn active" data-mode="grow">Typed Grow</button>
            </div>
          </div>
          <div class="anim-stage">
            <div class="pill-row">
              <button class="ctrl-btn" data-push="int">+ push INT (42)</button>
              <button class="ctrl-btn" data-push="float">+ push FLOAT (3.14)</button>
              <button class="ctrl-btn" data-push="tbl">+ push TABLE ({})</button>
              <button class="ctrl-btn" data-push="reset">↺ Reset</button>
            </div>
            <div class="anim-grid-2">
              <div class="panel-box">
                <div class="panel-label">Grow Header (stable pointer!)</div>
                <div class="pill-row">
                  <span class="chip ${kColor}">KIND = ${growKind}</span>
                  <span class="chip">LEN = ${growElems.length}</span>
                  <span class="chip">Elem = ${bytesPer} B</span>
                  <span class="chip ${growKind === "val" ? "rose" : "emerald"}">${growKind === "val" ? "Traced Val[] (GC)" : "RAW bytes (no GC trace!)"}</span>
                </div>
              </div>
              <div class="panel-box">
                <div class="panel-label">BUF Payload (${growKind === "i32" ? "int32_t[]" : growKind === "f64" ? "double[]" : growKind === "val" ? "Val[]" : "none"})</div>
                <div style="display:flex;flex-wrap:wrap;gap:6px;">
                  ${growElems.map((v, i) => `<span class="chip ${kColor}">[${i}] ${v}</span>`).join("") || '<span class="hl-dim">Empty grow — takes the kind of its first pushed element!</span>'}
                </div>
              </div>
            </div>
          </div>
          <div class="anim-narration">
            <span class="anim-step-pill">KIND: ${growKind.toUpperCase()}</span>
            <span>${growKind === "val" ? "<strong>Widened to Val[]!</strong> Mixing types allocated a traced <code>Val[]</code> buffer while keeping the Grow header pointer stable." : "<strong>Packed Scalar Buffer:</strong> Reading an element via <code>rload</code> proves its kind (<code>INT</code> or <code>FLOAT</code>) with zero tag checks and zero GC tracing of elements!"}</span>
          </div>
        </div>
      `;
    }

    el.querySelectorAll("[data-mode]").forEach(b => b.onclick = () => { mode = b.dataset.mode; render(); });
    el.querySelectorAll("[data-add]").forEach(b => b.onclick = () => {
      const a = b.dataset.add;
      if (a === "reset") fields = [];
      else if (a === "x:INT" && !fields.find(f => f.name === "x")) fields.push({ name: "x", kind: "INT" });
      else if (a === "y:FLOAT" && !fields.find(f => f.name === "y")) fields.push({ name: "y", kind: "FLOAT" });
      else if (a === "widen_x") { const fx = fields.find(f => f.name === "x"); if (fx) fx.kind = "POLY(0)"; else fields.push({ name: "x", kind: "POLY(0)" }); }
      else if (a === "fill8") { while (fields.length < 8) fields.push({ name: "f" + fields.length, kind: "INT" }); }
      else if (a === "overflow") { while (fields.length < 8) fields.push({ name: "f" + fields.length, kind: "INT" }); fields.push({ name: "extra" + (fields.length - 8), kind: "VAL" }); }
      render();
    });
    el.querySelectorAll("[data-push]").forEach(b => b.onclick = () => {
      const p = b.dataset.push;
      if (p === "reset") { growKind = "empty"; growElems = []; }
      else if (p === "int") {
        if (growKind === "empty") growKind = "i32";
        else if (growKind !== "i32") growKind = "val";
        growElems.push(Math.floor(Math.random() * 90 + 10));
      } else if (p === "float") {
        if (growKind === "empty") growKind = "f64";
        else if (growKind !== "f64") growKind = "val";
        growElems.push("3.14");
      } else if (p === "tbl") {
        growKind = "val";
        growElems.push("ptr@tbl");
      }
      render();
    });
  }
  render();
  return { destroy() {} };
};

/* ============================================================================
   ANIMATION 5: Dual Scope Stacks S0 / S1 Ping-Pong (Chapter 4)
   ============================================================================ */
window.COURSE_ANIMATIONS["scope-stacks"] = function (el) {
  const steps = [
    {
      fn: "main()", D: "HEAP", T: "S0", s0: ["mark_main"], s1: [], heap: [],
      narration: "<strong>Enter main():</strong> <code>D = HEAP</code>, so temporary stack <code>T(D) = S0</code>. <code>smark</code> saves S0's bump pointer."
    },
    {
      fn: "main() → call make_vec(D=S0)", D: "S0", T: "S1", s0: ["mark_main"], s1: ["mark_vec"], heap: [],
      narration: "<strong>Call make_vec:</strong> Escape proof proved <code>make_vec</code>'s return value stays local to <code>main</code>! So <code>main</code> passes <code>D = S0</code>. Inside <code>make_vec</code>, <code>T(D)</code> flips to <code>S1</code>!"
    },
    {
      fn: "make_vec(): alloc tmp on T(D)=S1", D: "S0", T: "S1", s0: ["mark_main"], s1: ["mark_vec", "tmp_scratch (LOCAL)"], heap: [],
      narration: "<strong>Temporary allocation:</strong> <code>tmp_scratch</code> is <code>LOCAL</code> → bump-allocated on <code>S1</code> in 2 instructions (zero GC safepoint!)."
    },
    {
      fn: "make_vec(): alloc vec on D=S0", D: "S0", T: "S1", s0: ["mark_main", "vec {x,y} (RET)"], s1: ["mark_vec", "tmp_scratch (LOCAL)"], heap: [],
      narration: "<strong>Return-value allocation:</strong> <code>vec</code> has lifetime <code>RET</code> → allocated on caller's destination <code>D = S0</code> so it survives <code>make_vec</code>'s exit!"
    },
    {
      fn: "make_vec() exits: sreset S1!", D: "HEAP", T: "S0", s0: ["mark_main", "vec {x,y} (alive!)"], s1: [], heap: [],
      narration: "<strong>O(1) Scope Reset:</strong> Leaving <code>make_vec</code> executes <code>sreset mark_vec</code> on <code>S1</code> — instantly freeing <code>tmp_scratch</code> while <code>vec</code> on <code>S0</code> stays completely intact!"
    },
    {
      fn: "main() loop ends: sreset S0!", D: "HEAP", T: "S0", s0: [], s1: [], heap: ["escaped_result (HEAP)"],
      narration: "<strong>Zero GC Collections:</strong> When <code>main</code>'s loop iteration ends, <code>sreset mark_main</code> reclaims <code>vec</code> from <code>S0</code> in O(1). Only truly escaping objects ever touch the Immix heap!"
    }
  ];

  return window.createSteppedWidget(el, {
    badge: "ANIMATION 05",
    title: "Dual Scope Stacks (S0 / S1) Destination-Passing Ping-Pong",
    steps,
    render(stage, s) {
      const renderStack = (items, color) => items.length
        ? items.map(x => `<div class="chip ${color} pulse-highlight" style="margin-bottom:5px;">${x}</div>`).join("")
        : `<div class="hl-dim" style="font-family:var(--mono);font-size:12px;">(empty — bump ptr at base)</div>`;

      stage.innerHTML = `
        <div class="pill-row">
          <span class="chip amber">Active: ${s.fn}</span>
          <span class="chip cyan">Return Dest D = ${s.D}</span>
          <span class="chip emerald">Temp Stack T(D) = ${s.T}</span>
        </div>
        <div class="anim-grid-3">
          <div class="panel-box">
            <div class="panel-label">Scope Stack S0 (32 KiB slabs)</div>
            ${renderStack(s.s0, "emerald")}
          </div>
          <div class="panel-box">
            <div class="panel-label">Scope Stack S1 (32 KiB slabs)</div>
            ${renderStack(s.s1, "violet")}
          </div>
          <div class="panel-box">
            <div class="panel-label">Immix Heap (GC managed)</div>
            ${renderStack(s.heap, "rose")}
          </div>
        </div>
      `;
    }
  });
};

/* ============================================================================
   ANIMATION 6: Sethi-Ullman Eval-Stack Scheduler (Chapter 5)
   ============================================================================ */
window.COURSE_ANIMATIONS["sethi-ullman"] = function (el) {
  const steps = [
    {
      expr: "(a * b)  −  ((c + d) * (e − f))",
      stack: [],
      emitted: ["; Left subtree (a*b) needs height 2", "; Right subtree ((c+d)*(e-f)) needs height 3!", "; Sethi-Ullman evaluates RIGHT subtree first!"],
      narration: "<strong>Tree Height Analysis:</strong> Evaluating left-to-right would need 4 eval-stack slots (overflowing <code>t0..t2</code>!). Sethi–Ullman schedules the deeper right subtree first."
    },
    {
      expr: "Evaluating (c + d)",
      stack: ["t0 = c + d"],
      emitted: ["push r2 (c) → t0", "push r3 (d) → t1", "bin add → t0   ; height drops to 1"],
      narration: "<strong>Subtree (c + d):</strong> Computes into <code>t0</code> using peak depth 2 (<code>t0, t1</code>)."
    },
    {
      expr: "Evaluating (e − f)",
      stack: ["t0 = c + d", "t1 = e − f"],
      emitted: ["push r4 (e) → t1", "push r5 (f) → t2", "bin sub → t1   ; peak depth = 3 (fits t0..t2!)"],
      narration: "<strong>Subtree (e − f):</strong> Uses <code>t1, t2</code> while <code>t0</code> stays live — hitting exact peak depth 3 with zero spills!"
    },
    {
      expr: "Combining (c + d) * (e − f)",
      stack: ["t0 = (c+d)*(e-f)"],
      emitted: ["bin mul t0, t1 → t0"],
      narration: "<strong>Reduce Right Subtree:</strong> Multiplies <code>t0 * t1</code> into <code>t0</code>. Now <code>t1</code> and <code>t2</code> are free!"
    },
    {
      expr: "Evaluating left subtree (a * b)",
      stack: ["t0 = (c+d)*(e-f)", "t1 = a * b"],
      emitted: ["push r0 (a) → t1", "push r1 (b) → t2", "bin mul t1, t2 → t1"],
      narration: "<strong>Left Subtree (a * b):</strong> Evaluates cleanly into <code>t1</code> using <code>t1, t2</code> — still never exceeding 3 slots!"
    },
    {
      expr: "perm + final subtraction!",
      stack: ["t0 = (a*b) − ((c+d)*(e-f))"],
      emitted: ["perm (swap t0 ↔ t1) ; restore logical order for '−'", "bin sub t0, t1 → t0"],
      narration: "<strong>Restore Order &amp; Subtract:</strong> Because subtraction is non-commutative, a logical <code>perm</code> swaps <code>t0</code> and <code>t1</code> (free in PE!) before <code>sub</code>."
    }
  ];

  return window.createSteppedWidget(el, {
    badge: "ANIMATION 06",
    title: "Sethi–Ullman Expression Scheduling onto t0..t2",
    steps,
    render(stage, s) {
      const slots = ["t2", "t1", "t0"].map((name, i) => {
        const val = s.stack[2 - i];
        return `<div class="chip ${val ? "emerald pulse-highlight" : ""}" style="display:flex;justify-content:space-between;margin-bottom:6px;padding:8px 10px;">
          <b>${name}</b><span>${val || "(empty)"}</span>
        </div>`;
      }).join("");
      stage.innerHTML = `
        <div class="chip violet" style="margin-bottom:12px;display:inline-block;">Expression: ${s.expr}</div>
        <div class="anim-grid-2">
          <div class="panel-box">
            <div class="panel-label">Eval-Stack Registers (max height = 3)</div>
            ${slots}
          </div>
          <div class="panel-box">
            <div class="panel-label">Lowered LIR Instructions</div>
            <pre class="diagram" style="padding:10px;background:var(--bg);border-radius:6px;font-size:12px;">${s.emitted.join("\n")}</pre>
          </div>
        </div>
      `;
    }
  });
};
