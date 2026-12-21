// Chapters 1–5: Big Picture, NaN-Boxing, HIR/Shapes/Grows, Escape Proof & S0/S1, Lowering & Image
window.COURSE_CHAPTERS_1_5 = [
  {
    id: "ch1",
    num: "01",
    title: "The Big Picture & First Futamura Projection",
    short: "Futamura Projection · Pipeline",
    files: ["lassojit.lua", "vm.lua", "pe.lua", "image.lua"],
    html: `
      <div class="chapter-hero">
        <div class="chapter-kicker">Chapter 01 · Architecture Overview</div>
        <h1>Compiling by Specializing a VM</h1>
        <p class="chapter-lead">
          Most JIT compilers are built as two separate worlds: an interpreter, and a hand-written compiler that
          re-implements every bytecode's semantics. <strong>LassoJIT refuses that split.</strong> It compiles a program
          by <em>partially evaluating the VM that interprets it</em> — applying Yoshihiko Futamura's First Projection
          incrementally, one basic block and one hot cycle at a time.
        </p>
        <div class="file-pills" data-files="lassojit.lua,vm.lua,pe.lua,image.lua"></div>
      </div>

      <h2>1. The Core Equation</h2>
      <p>
        Given an interpreter <code>INTERP</code>, a fixed bytecode program <code>P</code>, and unknown run-time input
        <code>x</code>, partial evaluation (<code>PE</code>) produces a specialized <strong>residual</strong> program
        whose behavior is identical to running the interpreter:
      </p>

      <div class="diagram-block">
        <div class="diagram-header"><span>THE FIRST FUTAMURA PROJECTION</span><span class="diagram-tag">INVARIANT</span></div>
<pre class="diagram">
   <span class="hl-cyan">run</span>( <span class="hl-amber">PE</span>( <span class="hl-violet">INTERP</span>, <span class="hl-emerald">P</span> ), x )   ≡   <span class="hl-violet">INTERP</span>( <span class="hl-emerald">P</span>, x )

   ┌───────────────────────────┐       ┌───────────────────────────────┐
   │  <span class="hl-violet">INTERP</span> (written in HIR)  │       │  Known at compile time:       │
   │  reads opcode at <span class="hl-cyan">ip</span>       │──────▶│   • decoded LIR instructions  │
   │  mutates fp, r0..r7, t0..2│       │   • entry Context C           │
   └───────────────────────────┘       │  Unknown at run time:         │
                                       │   • dynamic values in stack/  │
                                       │     heap & registers          │
                                       └──────────────┬────────────────┘
                                                      ▼
                                       ┌───────────────────────────────┐
                                       │  <span class="hl-emerald">Residual HIR</span> → <span class="hl-amber">x86-64 Code</span>   │
                                       │  dispatch & known checks GONE │
                                       └───────────────────────────────┘
</pre>
      </div>

      <p>
        Notice the elegance: there are two representations (<strong>HIR</strong> and <strong>LIR</strong>), but only
        <strong>one language that PE evaluates</strong>. HIR expresses source programs, the VM's instruction handlers
        (<code>vm.lua</code>), and the residuals emitted by PE. LIR is simply the compact stack-register bytecode image
        that <code>INTERP</code> reads as <em>static data</em>. PE never needs a second evaluator for LIR!
      </p>

      <div class="anim-mount" data-anim="pipeline-tracer"></div>

      <h2>2. The Full Compilation &amp; Execution Pipeline</h2>
      <p>
        LassoJIT runs in two phases: an <strong>ahead-of-time image build</strong> (turning source HIR into a serialized
        bytecode image) and a <strong>run-time specialization loop</strong> (lazily compiling versions, fusing cycles,
        and patching native x86-64 stencils directly in an executable arena).
      </p>

      <div class="diagram-block">
        <div class="diagram-header"><span>END-TO-END LASSOJIT PIPELINE</span><span class="diagram-tag">ARCHITECTURE</span></div>
<pre class="diagram">
  <span class="hl-dim">PHASE A — COMPILE TO BYTECODE IMAGE (image.lua)</span>
  ┌────────────┐   ┌────────────┐   ┌────────────┐   ┌───────────┐   ┌───────────┐   ┌───────────┐
  │ <span class="hl-cyan">Source HIR</span> │──▶│ <span class="hl-cyan">expand.lua</span> │──▶│ <span class="hl-emerald">escape.lua</span> │──▶│ <span class="hl-amber">static PE</span> │──▶│ <span class="hl-violet">lower.lua</span> │──▶│ <span class="hl-cyan">LIR Image</span> │
  │ (lisp.lua) │   │ records,   │   │ S0/S1/Heap │   │ fold pure │   │ Sethi-    │   │ varint +  │
  │            │   │ grows, +, %│   │ & smark    │   │ constants │   │ Ullman    │   │ markers   │
  └────────────┘   └────────────┘   └────────────┘   └───────────┘   └───────────┘   └─────┬─────┘
                                                                                           │
  <span class="hl-dim">PHASE B — RUN-TIME LAZY SPECIALIZATION &amp; FUSION (lbbv.lua + fusion.lua + native/)</span>        │ static data
                                                                                           ▼
  ┌─────────────────────────┐     ┌────────────────────┐     ┌────────────────┐     ┌─────────────┐
  │ Entry <span class="hl-cyan">Context C</span> + <span class="hl-violet">INTERP</span>│────▶│ <span class="hl-amber">pe.lua</span> (fusion.walk)│────▶│  <span class="hl-violet">regalloc.lua</span>  │────▶│ <span class="hl-emerald">backend.lua</span> │
  │ (ip, dest, regs, facts) │     │ specialize handler │     │ color dead S&lt;k&gt;│     │ copy&amp;patch  │
  └────────────▲────────────┘     └─────────┬──────────┘     │ &amp; tmp&lt;k&gt;       │     │ x86-64 code │
               │                            │                └────────────────┘     └──────┬──────┘
               │   <span class="hl-rose">cycle closed in SCC</span>      │                                              │
               └────────────────────────────┴─────── <span class="hl-rose">fusion.lua</span>: re-walk original ─────────┘
                                                     INTERP HIR over whole SCC!
</pre>
      </div>

      <h2>3. Interactive Futamura Specialization</h2>
      <p>
        Watch what happens when <code>PE</code> specializes a single VM instruction — <code>r0 = r0 + 1</code> —
        under four different levels of compile-time knowledge about <code>r0</code>. Notice how <strong>range proofs</strong>
        decide whether a subsequent <code>tag(r0) == INT</code> check can vanish even when the exact value is unknown!
      </p>

      <div class="anim-mount" data-anim="futamura-add"></div>

      <div class="callout emerald">
        <div class="callout-title">Key Design Rule: Separation of Concerns</div>
        <p>
          <strong>PE never decides what code is hot.</strong> <code>pe.lua</code> simply evaluates the HIR it is given
          under the facts it is given. <code>lbbv.lua</code> decides which <code>(node, Context)</code> to specialize
          next; <code>fusion.lua</code> detects when an execution cycle closes and invokes the exact same
          <code>fusion.walk</code> over the whole cycle.
        </p>
      </div>
    `
  },
  {
    id: "ch2",
    num: "02",
    title: "Values, NaN-Boxing & Guest Arithmetic",
    short: "64-Bit NaN-Box · alu.lua · abi.h",
    files: ["native/abi.h", "alu.lua", "hir.lua"],
    html: `
      <div class="chapter-hero">
        <div class="chapter-kicker">Chapter 02 · Runtime Representation</div>
        <h1>One 64-Bit Word for Every Value</h1>
        <p class="chapter-lead">
          In LassoJIT, every value — integer, IEEE-754 double, table, grow, or raw byte buffer — lives in a single
          64-bit word (<code>Val</code>). Doubles pay <strong>zero boxing overhead</strong>: a word register and an XMM
          float register hold the exact same 64 bits.
        </p>
        <div class="file-pills" data-files="native/abi.h,alu.lua,hir.lua"></div>
      </div>

      <h2>1. The NaN-Boxing Bit Layout</h2>
      <p>
        IEEE-754 double-precision floats reserve exponent <code>0x7ff</code> (and <code>0xfff</code>) with a non-zero
        mantissa for <em>Not-a-Number</em> (NaN) values. That leaves millions of unused bit patterns. LassoJIT
        canonicalizes every floating-point NaN to one pattern (<code>CANON_NAN = 0x7ff8000000000000</code>), freeing
        the entire upper space starting at <code>0xfff9…</code> for tagged integers and 48-bit heap pointers.
      </p>

      <div class="diagram-block">
        <div class="diagram-header"><span>64-BIT NAN-BOXED VALUE LAYOUT (native/abi.h)</span><span class="diagram-tag">BIT LAYOUT</span></div>
<pre class="diagram">
  Bit:  63 62────────52 51───48 47──────────────────────────────────────────0
        ┌─┬────────────┬───────┬────────────────────────────────────────────┐
  <span class="hl-cyan">FLOAT</span> │S│ Exponent   │       Mantissa (52 bits)                           │  word &lt; 0xfff9_0000_0000_0000
        └─┴────────────┴───────┴────────────────────────────────────────────┘  (every NaN → 0x7ff8_0000_0000_0000)

        ┌──────────────────────┬───────────────────────┬────────────────────┐
  <span class="hl-amber">INT</span>   │  <span class="hl-amber">0xfff9</span> (16 bits)    │   0x0000 (16 bits)    │ signed int32 (32b) │  (x &gt;&gt; 48) == 0xfff9
        └──────────────────────┴───────────────────────┴────────────────────┘

        ┌──────────────────────┬────────────────────────────────────────────┐
  <span class="hl-emerald">PTR</span>   │  <span class="hl-emerald">0xfffa</span> (16 bits)    │         48-bit x86-64 Heap Pointer         │  (x &gt;&gt; 48) == 0xfffa
        └──────────────────────┴────────────────────────────────────────────┘

  <span class="hl-rose">CRITICAL TRAP:</span>
    • All-zero bits  0x0000_0000_0000_0000  is  <span class="hl-cyan">FLOAT +0.0</span>  (NOT INT 0!)
    • INT zero is    0xfff9_0000_0000_0000  (mkint(0))
    • Fresh heap objects initialize payload words to <span class="hl-amber">INT 0</span>, not zero bytes!
</pre>
      </div>

      <div class="anim-mount" data-anim="nanbox-explorer"></div>

      <h2>2. Guest Numbers &amp; Overflow Semantics (<code>alu.lua</code>)</h2>
      <p>
        Guest arithmetic is defined by <code>alu.lua</code>, completely independent of the host Lua's number rules.
        Every binary operation on 63 edge values (35,721 pairs!) is verified against <code>tools/golden.lua</code> and
        checked identically across <code>reference.lua</code>, <code>pe.lua</code>, and the C stencils in
        <code>native/generate.lua</code>.
      </p>

      <table class="data-table">
        <thead>
          <tr><th>Operation</th><th>INT ∘ INT</th><th>Mixed / FLOAT</th><th>Error / Edge Cases</th></tr>
        </thead>
        <tbody>
          <tr>
            <td><code>+</code>, <code>-</code>, <code>*</code></td>
            <td>Exact 32-bit signed <code>INT</code> if result fits <code>[-2³¹, 2³¹-1]</code>; otherwise <strong>promotes seamlessly to <code>FLOAT</code></strong>!</td>
            <td><code>INT</code> converts to IEEE double → <code>FLOAT</code></td>
            <td><code>+</code> on a table calls its <code>@add</code> metatable hook.</td>
          </tr>
          <tr>
            <td><code>/</code></td>
            <td>Always returns <code>FLOAT</code> (even <code>4 / 2 → 2.0</code>)</td>
            <td>IEEE double division → <code>FLOAT</code></td>
            <td>Div by 0 follows IEEE (<code>±Inf</code> / <code>NaN</code>).</td>
          </tr>
          <tr>
            <td><code>%</code></td>
            <td>Floored remainder → <code>INT</code></td>
            <td><code>ERR_TYPE</code> (requires two <code>INT</code>s)</td>
            <td>Divisor <code>0</code> → <code>ERR_ZERO</code>.</td>
          </tr>
          <tr>
            <td><code>&lt;</code>, <code>&lt;=</code>, <code>==</code>, <code>~=</code></td>
            <td>Returns <code>INT 1</code> or <code>INT 0</code></td>
            <td>Numeric comparison (<code>1 == 1.0</code> is true!)</td>
            <td><code>==</code>/<code>~=</code> compare non-numbers by pointer identity.</td>
          </tr>
        </tbody>
      </table>

      <div class="callout amber">
        <div class="callout-title">Why There Are Zero Generic Arithmetic Stencils</div>
        <p>
          Before LassoJIT made stencils monomorphic, profiling showed <code>bodies</code> spent <strong>72%</strong> of
          its native time in polymorphic arithmetic dispatch. Now, <code>expand.lua</code> emits explicit
          <code>tag</code> tests around every primitive. Whenever PE knows operand kinds, those tests fold away
          completely — leaving a direct monomorphic <code>iadd</code> or <code>fadd</code> stencil. The backend
          literally <em>refuses</em> to emit an arithmetic op whose operand kinds are unknown!
        </p>
      </div>
    `
  },
  {
    id: "ch3",
    num: "03",
    title: "HIR, Expansion, Shapes & Typed Grows",
    short: "hir.lua · expand.lua · Records · Grows",
    files: ["hir.lua", "expand.lua", "reference.lua"],
    html: `
      <div class="chapter-hero">
        <div class="chapter-kicker">Chapter 03 · Core IR &amp; Data Structures</div>
        <h1>One Meaning Per Operation, Orthogonal Aggregates</h1>
        <p class="chapter-lead">
          LassoJIT's HIR has a tiny set of structured primitives. Higher-level aggregates — records (tables), typed
          growable sequences, arrays, strings, <code>+</code> hooks, and <code>%</code> guards — are <strong>not</strong>
          hard-coded into PE. They are library code in <code>expand.lua</code> that PE specializes automatically!
        </p>
        <div class="file-pills" data-files="hir.lua,expand.lua,reference.lua"></div>
      </div>

      <h2>1. One Definition Shared by Reference &amp; Partial Evaluator</h2>
      <p>
        In <code>hir.lua</code>, <code>hir.MEANING</code> defines how every data statement reads operands, invokes a
        primitive, and writes its destination. Two bindings implement those leaves:
      </p>
      <ul>
        <li><strong>Concrete binding (<code>reference.lua</code>):</strong> reads real Lua values and executes the program as the ground-truth oracle.</li>
        <li><strong>Partial binding (<code>pe.lua</code>):</strong> reads symbolic identities / known constants / virtual objects and emits residual HIR only for what remains unknown.</li>
      </ul>

      <h2>2. Inline-8 Records (Tables) &amp; Monotonic Shapes</h2>
      <p>
        Every heap object has a 16-byte physical GC header (<code>size</code>, <code>mark</code>, <code>flags</code>,
        <code>pad</code>), followed by 4 HIR header words at negative offsets (<code>-4 .. -1</code>), followed by
        payload words at <code>0 .. size-1</code>.
      </p>

      <div class="diagram-block">
        <div class="diagram-header"><span>INLINE-8 RECORD LAYOUT — EXACTLY ONE 128-BYTE IMMIX LINE</span><span class="diagram-tag">MEMORY LAYOUT</span></div>
<pre class="diagram">
  Byte Offset:   0        16       24       32       40       48                              112
                ┌────────┬────────┬────────┬────────┬────────┬───────────────────────────────┐
  Physical+HIR: │ <span class="hl-dim">GC Hdr</span> │  <span class="hl-rose">EXT</span>   │  <span class="hl-violet">META</span>  │ <span class="hl-amber">SHAPE</span>  │  <span class="hl-cyan">TAG</span>   │  <span class="hl-emerald">Inline Payload Slots 0 .. 7</span>  │ = 112 B
                │ (16 B) │  (-4)  │  (-3)  │  (-2)  │  (-1)  │  (8 × 8 B = 64 B)             │ (&lt; 128 B line!)
                └────────┴───┬────┴────────┴───┬────┴────────┴───────────────────────────────┘
                             │                 │
                             │ (if slots ≥ 8)  └──▶ <span class="hl-amber">promote</span> reads SHAPE, <span class="hl-cyan">kget</span> folds:
                             ▼                      • slot index  (constant!)
                    ┌─────────────────┐             • slot &lt; 8 ?  (folds to 1 load/store!)
                    │ Overflow val[]  │             • <span class="hl-emerald">fkind</span> (INT / FLOAT / GROW / 0)
                    │ Grow (slots 8+) │               → eliminates downstream tag checks!
                    └─────────────────┘
</pre>
      </div>

      <p>
        Each inline slot's shape also tracks a <strong>monotonic field kind</strong> (<code>INT</code>, <code>FLOAT</code>,
        <code>GROW</code>, or polymorphic <code>0</code> via <code>widen</code>). When a field is always stored as a
        <code>FLOAT</code> (like <code>body.x</code> in N-Body), <code>tget</code> promotes the shape and PE proves
        the loaded word's tag is <code>FLOAT</code> — <em>zero runtime tag check on field loads!</em>
      </p>

      <h2>3. Typed Grows (Sequences), Arrays &amp; Strings</h2>
      <p>
        A <strong>grow</strong> has header words <code>TAG = GROW</code>, <code>KIND</code>, <code>LEN</code>,
        <code>CAP</code>, <code>META</code>, and <code>BUF</code> (a separate buffer object: raw bytes for scalar kinds,
        traced <code>Val</code> words for <code>val</code>).
      </p>
      <ul>
        <li><strong>Element kinds:</strong> <code>empty</code> → <code>u8</code>, <code>i32</code>, <code>f64</code>, or <code>val</code>.</li>
        <li><strong>Arrays (<code>anew n</code>):</strong> start as a packed <code>i32</code> grow (since every element starts as <code>INT 0</code>!) and widen to <code>val</code> only if a non-INT is ever stored. That means <code>sieve</code>, <code>sort</code>, and <code>queens</code> run on dense <code>int32_t[]</code> buffers with proven <code>INT</code> loads!</li>
        <li><strong>Strings (<code>snew</code>):</strong> simply <code>u8</code> grows with the <code>string</code> metatable and a trailing NUL byte so C FFI can pass <code>addr(buf)</code> directly.</li>
      </ul>

      <div class="anim-mount" data-anim="shapes-grows"></div>
    `
  },
  {
    id: "ch4",
    num: "04",
    title: "Escape Proof & Dual Scope Stacks (S0 / S1)",
    short: "escape.lua · Goose Regions · Zero-GC",
    files: ["escape.lua", "native/rt.c"],
    html: `
      <div class="chapter-hero">
        <div class="chapter-kicker">Chapter 04 · Static Memory Analysis</div>
        <h1>Eliminating GC With Two Ping-Pong Scope Stacks</h1>
        <p class="chapter-lead">
          PE's allocation sinking removes short-lived objects inside a single version or fused region — but what about
          objects that cross calls or live across loop boundaries without escaping to the global heap?
          <code>escape.lua</code> proves their lifetimes statically over HIR and assigns them to two bump-pointer
          <strong>scope stacks: <code>S0</code> and <code>S1</code></strong>.
        </p>
        <div class="file-pills" data-files="escape.lua,native/rt.c"></div>
      </div>

      <h2>1. The Escape Lattice &amp; Call-Graph SCCs</h2>
      <p>
        Before compile-time PE runs, <code>escape.lua</code> computes Tarjan strongly connected components over the
        call graph (callees first) and solves a flow-sensitive points-to &amp; containment graph to a fixed point.
        Every allocation site receives one of three regions:
      </p>

      <div class="diagram-block">
        <div class="diagram-header"><span>ESCAPE LATTICE &amp; DESTINATION-PASSING REGIONS (escape.lua)</span><span class="diagram-tag">STATIC PROOF</span></div>
<pre class="diagram">
  Lifetime Level     Region Tag     Where It Allocates                  When It Is Freed
  ──────────────     ──────────     ──────────────────                  ────────────────
  <span class="hl-emerald">LOCAL (0)</span>      ──▶ <span class="hl-emerald">R_T  (T(D))</span>    Temporary stack T(D)                <span class="hl-emerald">O(1) sreset</span> on loop/fn exit!
  <span class="hl-cyan">RET   (1)</span>      ──▶ <span class="hl-cyan">R_D  (D)</span>       Caller's destination stack D        When caller's scope resets!
  <span class="hl-rose">HEAP  (2)</span>      ──▶ <span class="hl-rose">R_HEAP</span>         Immix mark-region heap              Traced &amp; swept by Immix GC

  <span class="hl-amber">Why TWO scope stacks (S0 and S1)?</span>
  A function builds its return value in <span class="hl-cyan">D</span>, while using the OTHER stack <span class="hl-emerald">T(D)</span> for its own scratchpads:

     Caller's D = <span class="hl-rose">HEAP</span>  ──▶  T(D) = <span class="hl-emerald">S0</span>   (caller marks &amp; resets S0; callee returning to caller gets D = S0!)
     Callee's D = <span class="hl-emerald">S0</span>    ──▶  T(D) = <span class="hl-violet">S1</span>   (callee builds return in S0, frees its own temps on S1!)
     Sub-callee D = <span class="hl-violet">S1</span>  ──▶  T(D) = <span class="hl-emerald">S0</span>   (ping-pong continues — S0 and S1 never overwrite each other!)
</pre>
      </div>

      <h2>2. Versioning Destinations for Free via LBBV</h2>
      <p>
        Notice how cleanly this composes with LassoJIT's architecture: the current destination <code>dest</code>
        (<code>0 = HEAP</code>, <code>1 = S0</code>, <code>2 = S1</code>) is simply a field in the VM's
        <code>Context</code>! LBBV lazily generates specialized versions of a function <em>only for the destinations
        actually passed at runtime</em> — no manual 3× function cloning required.
      </p>

      <div class="anim-mount" data-anim="scope-stacks"></div>

      <div class="callout emerald">
        <div class="callout-title">Zero Write Barriers, O(1) Deallocation</div>
        <p>
          Scope allocations are single bump-pointer increments (<code>salloc</code>/<code>sralloc</code>) with
          <strong>no GC safepoint</strong>. Leaving a loop iteration or function executes <code>sreset mark</code> —
          one pointer store that reclaims every temporary object allocated inside that scope. In audit mode, popped
          slices are poisoned with <code>0xde</code> so any bug in the escape proof faults immediately.
        </p>
      </div>
    `
  },
  {
    id: "ch5",
    num: "05",
    title: "Lowering, Sethi–Ullman & The Bytecode Image",
    short: "lower.lua · vm.lua · image.lua",
    files: ["lower.lua", "vm.lua", "image.lua"],
    html: `
      <div class="chapter-hero">
        <div class="chapter-kicker">Chapter 05 · Hybrid Register-Stack VM</div>
        <h1>Designing a VM Whose Handlers Match x86-64</h1>
        <p class="chapter-lead">
          Why does LassoJIT's VM have 8 registers <code>r0..r7</code>, 3 eval-stack slots <code>t0..t2</code>, and
          8 XMM registers <code>f0..f7</code>? Because Clang's <code>preserve_none</code> calling convention passes
          exactly 12 integer arguments (<code>fp</code> + 11 words) and 8 doubles in hardware registers!
        </p>
        <div class="file-pills" data-files="lower.lua,vm.lua,image.lua"></div>
      </div>

      <h2>1. VM State = Hardware ABI (1-to-1)</h2>
      <div class="diagram-block">
        <div class="diagram-header"><span>HYBRID REGISTER-STACK VM ARCHITECTURE (vm.lua &amp; abi.h)</span><span class="diagram-tag">VM ABI</span></div>
<pre class="diagram">
  ┌───────────────────────────────────────────────────────────────────────────────┐
  │  <span class="hl-amber">fp</span> (fixed frame base — never moves during expressions, only call/ret!)       │
  │    fp[-1]          = caller's return continuation IP (negative int)           │
  │    fp[0..locals-1] = spilled locals &amp; saved banked regs during calls          │
  │    fp[max_frame..] = post-PE residual temp spill slots (covered by ensurefp)  │
  ├───────────────────────────────────────────────────────────────────────────────┤
  │  <span class="hl-cyan">r0  r1  r2  r3  r4</span>  │  <span class="hl-cyan">r5  r6  r7</span>    8 banked word registers (params/locals) │
  │  <span class="hl-violet">f0  f1  f2  f3  f4</span>  │                (r0..r4 pair with XMM f0..f4 for FLOAT) │
  ├──────────────────────┴────────────────────────────────────────────────────────┤
  │  <span class="hl-emerald">t0  t1  t2</span>           3 eval-stack registers (addressed by static depth 0..2) │
  │  <span class="hl-violet">f5  f6  f7</span>           (paired XMM homes for proven FLOAT expression values!)  │
  └───────────────────────────────────────────────────────────────────────────────┘
</pre>
      </div>

      <h2>2. Sethi–Ullman Scheduling &amp; Loop-Weighted Banking</h2>
      <p>
        <code>lower.lua</code> translates structured HIR into LIR in two smart steps:
      </p>
      <ol>
        <li><strong>Sethi–Ullman expression scheduling:</strong> Pure subtrees are evaluated onto <code>t0..t2</code> at zero register cost. When two pure subtrees are independent, lowering evaluates the <em>deeper</em> subtree first (and emits a zero-cost <code>perm</code> if needed for non-commutative ops like <code>-</code> or <code>/</code>) so peak eval-stack height stays ≤ 3!</li>
        <li><strong>Loop-depth-weighted register banking:</strong> Parameters <code>0..7</code> pin to <code>r0..r7</code>. Other locals are scored by <code>10^loop_depth</code>, with a bonus for loop-carried variables and a <code>0.01×</code> penalty for cold slow-path <code>if</code> arms (arms containing <code>halt</code>, <code>calli</code>, or <code>alloc</code>). Proven-float locals prefer <code>r0..r4</code> (which have XMM homes <code>f0..f4</code>), while non-floats prefer <code>r5..r7</code> first!</li>
      </ol>

      <div class="anim-mount" data-anim="sethi-ullman"></div>

      <h2>3. The Structured Bytecode Image (<code>image.lua</code>)</h2>
      <p>
        <code>image.lua</code> serializes every function into a compact binary stream: one opcode byte with flag bits
        (last-read, destination, statically known operand kinds), varint operands (zigzag for signed immediates,
        8 bytes for doubles), and <strong>explicit structural markers</strong> (<code>if/else/end</code>,
        <code>loop/end</code>, <code>block/end</code>). Because structure is preserved verbatim, loading the image
        derives every instruction's successors and liveness without any CFG recovery!
      </p>
    `
  }
];
