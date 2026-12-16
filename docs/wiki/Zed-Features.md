# Zed Features

**Zed** is a dataflow programming language built on one foundational premise: **forbidding the ability to read the "current" value of a mutable place turns every program into an explicit, acyclic value-dependency DAG**. Every binding writes once, every pure subgraph is referentially transparent, all memory management is implicit, and every program has one exact mathematical semantics across interpreters, multicore CPUs, GPUs, WebAssembly, and C libraries.

This guide catalogs Zed's most distinctive language, behavioral, and performance capabilities in **inverted-pyramid order** — starting with the highest-impact innovations first, followed by the type system, static verification engine, numerics, algebraic properties, the full 5-layer performance architecture, and supported hardware targets.

| Capability | What Zed Uniquely Does |
| --- | --- |
| **Universal Partial Evaluation** | One 5-tier variability lattice (`S0`–`H_inf`) unifies static/dynamic checking, `mix` specialization, Futamura projections, `#ifdef`-free `TargetSpec` pruning, runtime collapse into the compiled binary (`< 1 MB` stripped, `0 B` unused subsystems), and `536 B` Tier-0 static-syscall Linux ELF64 emission. |
| **Implicit Memory & Zero-RAM Cross-Function Fusion** | No GC pauses, no manual lifetimes, no iterator boilerplate: cross-function producer-consumer pipelines (`.where`/`.map`/`>< (+)` and 2-input zipped producers) compute inline in CPU registers with `0 B` intermediate heap allocation, backed by Perceus `RC == 1` in-place reuse, speculative cancellation (`&&&`/`\|\|\|`), time-travel `::frames`, and DBSP incrementality. |
| **Auto-Parallel & Auto-Vectorized Recurrences / DP** | Naive recursive functions (`fib`, Levenshtein `lev`, 3D LCS) and array-builder recurrences (`d[i][j]`) automatically lower to $O(\log n)$ matrix squaring, $O(n)$ scalar rings, or tiled $d$-D affine wavefronts with SIMD strips and $O(\text{frontier})$ ring buffers. |
| **Tractable $O(n \log n)$ Verification & 374 Lean 4 Theorems** | Zero wall-clock timeouts and zero online NP-complete SMT: 12 polynomial abstract domains + 9-rung proof ladder + deterministic structural refusals + independent `zed-verify` kernel backed by `374` Lean 4 (`--trust=0`) verified soundness theorems (`374` `#print axioms` guards, `0` `sorry`/`admit`). |
| **Set-Theoretic Types, Single-`else`, & Morphisms** | Full unions/intersections/complements (`\|`, `&`, `!`, `\`), `where` refinements, single-`else` multi-arm failure handling (`else #outOfBounds -> -1, #divByZero -> 0, _ -> -2`), and one two-bound law `(L .. U -> V)` unifying functions, arrays, tensors, strings, maps, sets, and bijective maps (`<->`). |
| **Facets, Structural Theories, Taints & `@cryptosafe`** | One verified `Facet(E, V)` algebra powers physical units, information-flow taints, linear `mustConsume` resources, algebraic theories (no global type-class diamonds), and compiler-verified constant-time execution with return wiping. |
| **15 GPU/CPU Floats, Sub-Byte Ints, Units & Calculus** | Exact `int`/`rat`, strict IEEE 754 (no `-ffast-math`), full 15-float spectrum (`f128`..`f4e2m1` + `e8m0`) & sub-byte/extended int family (`i1`/`u1`..`i128`/`u128`, `t1_58`) with deterministic CPU/GPU emulation fallbacks, Hurwitz algebras (`complex`/`quat`/`oct`), 948 collision-free SI/IEC units + affine `degC` (`°C`), and built-in AD (`grad`/`jvp`/`vjp`/`hvp`) + symbolic `derivative`/`integral` with functorial unit propagation. |
| **5-Layer Speed Engine & 6 Native Targets + WASI** | End-to-end work elimination (`536 B` static-syscall ELF64 fast path), zero-RAM deforestation, algorithmic synthesis, SIMD/multicore/GPU throughput, hardware-PMU scaling enforcement, and zero-external-SDK pure-Zed compilation across 6 native targets (`{linux, macos, windows} x {x86_64, aarch64}`) + `wasm32-wasip1` (`wasm32-wasi`) plus CUDA/SPIR-V GPUs. |

---

## 1. Universal Partial Evaluation (One Mechanism Replacing Ten)

Traditional languages maintain separate, incompatible sub-languages for static type checking, runtime validation, `constexpr`/`const fn`, `#ifdef`/`#[cfg]`, templates/`const generics`, macros/parser generators (`protoc`, `yacc`), `no_std` runtime forks, and reactive caches. Zed replaces all of them with **one universal Partial Evaluation (PE) engine** (`mix(p, s)`) generalized along two axes (see [Partial Evaluation](Partial-Evaluation.md) for deep before/after comparisons):

1. **Domain PE (Abstract Early Inputs):** Early inputs need not be concrete constants; they can be abstract domain sets (`int[1..=65535]`, `x mod 4 == 0`, `units("m/s")`, `taint(#untrusted)`). Partially evaluating a safety check against abstract domains *is* static typechecking: proved checks erase (`#divByZero` / `#outOfBounds` vanish), refuted checks emit concrete counterexamples, and uncertain checks remain explicit runtime failure atoms.
2. **Five-Tier Variability Lattice (`ChangeStratum`):** Every ZIR node sits on a totally ordered stability spectrum:

```math
\mathbf{S}_0 \;\text{(Build-Time)} \;<\; \mathbf{I}_1 \;\text{(Startup)} \;<\; \mathbf{L}_d \;\text{(Loop-Invariant)} \;<\; \mathbf{W}_D \;\text{(Reactive Wave)} \;<\; \mathbf{H}_\infty \;\text{(Hot / Port / Secret)}
```

- **Any pure function runs at $`\mathbf{S}_0`$** under explicit deterministic resource caps (`StageLimits(W, M)`, defaulting to $10^8$ steps / $`64\text{ MiB}`$) — no `const fn` subset. Call-site polyvariant specialization projects arguments onto a relevance mask (`SpecMask`), deduplicates identical residual specializations by BLAKE3 content hash (`CanonicalSpecHash`), and applies **Jones's "The Trick"** to tabulate small finite domains into `.rodata` LUTs.
- **Zero `#ifdef` / `#[cfg]` bit-rot, `< 1 MB` slim runtime, & `536 B` static-syscall ELF64 fast path:** Platform configuration is an ordinary typed $`\mathbf{S}_0`$ `TargetSpec` record (`os`, `arch`, `cores`, `threads_allowed`, `freestanding`, `has_fpu`, `has_pmu`). Every OS/ISA branch is parsed and type-checked on every build; `GuardSelect` prunes inactive arms and interprocedural IR tree-shaking drops unused runtime subsystems (`pthreads`, work-stealing, `BigInt`, DBSP, PMU) to **`0 B`**. Passing `--single-core`, `--no-threads`, `--freestanding`, or targeting `wasm32-wasi` automatically downgrades reference counting from atomic to non-atomic and keeps stripped standalone executables strictly `< 1 MB` without a separate `no_std` fork — and when $`\mathbf{S}_0`$ PE folds `main` down to constant `stdout`/`stderr` writes and an exit status, Tier-0 static-syscall Linux ELF64 emission (`x86_64` / `aarch64`) elides `libc` and `zed-rt` completely to emit a **`536 B` zero-dependency static executable** (`Hello, World!`, direct `SYS_write` + `SYS_exit_group`, `0` `PT_INTERP`, `0` `DT_NEEDED`).
- **Futamura 1st-projection codecs & tables:** Declarative bijective `struct ... grammar` codecs, format strings, HTTP/gRPC routers, and static maps are pure Zed interpreters that `mix` specializes at $`\mathbf{S}_0`$ into straight-line native byte loads/stores with zero external code generators or proc-macros.

<pre><code><i>// 1. Typed S0 target specialization: all OS arms are type-checked on every host;</i>
<i>//    GuardSelect prunes non-matching arms to 0 bytes before codegen.</i>
page_size(target: <b>TargetSpec</b>) -&gt; <b>int</b> = <b>match</b> target.os {
  <b>#macos</b> -&gt; <b>if</b> target.arch == <b>#aarch64</b> <b>then</b> 16384 <b>else</b> 4096,
  <b>#linux</b> -&gt; 4096,
  <b>#windows</b> -&gt; 4096,
  <b>#wasi</b> -&gt; 65536,
};

<i>// 2. Declarative lossless binary codec: both parser and serializer specialize at S0</i>
<i>//    into zero-allocation native loads/stores.</i>
<b>struct</b> GgufHeader <b>grammar</b> {
  bytes(0x47, 0x47, 0x55, 0x46)
  version: <b>u32</b> <b>with</b> endian(<b>#little</b>)
  tensor_count: <b>u64</b> <b>with</b> endian(<b>#little</b>)
  kv_count: <b>u64</b> <b>with</b> endian(<b>#little</b>)
}

<i>// 3. Unified static/dynamic checking via Domain PE:</i>
<i>//    dividing by `int[1..]` erases `#divByZero`; unrefined `int` keeps it explicit.</i>
safe_ratio(a: <b>int</b>, b: <b>int</b>) -&gt; <b>int</b> = a <b>div</b> b <b>else</b> <b>#divByZero</b> -&gt; 0;
fast_ratio(a: <b>int</b>, b: <b>int</b>[1..]) -&gt; <b>int</b> = a <b>div</b> b;  <i>// zero runtime check emitted</i></code></pre>

---

## 2. Implicit Memory Management, Zero-RAM Streaming, & Powerful Behavioral Semantics

Because Zed programs express *what* values depend on rather than *where* bytes live in memory, the compiler owns physical representation, allocation, reuse, concurrency, and incremental recomputation automatically:

### 2.1 Zero-RAM Producer-Consumer Fusion & Consumer Hoisting

Modern RAM access is orders of magnitude slower than CPU registers. In Zed, all memory management is implicit — there is no `malloc`/`free`, no garbage-collector pause, no lifetime/borrow-checker sigil clutter, and no manual iterator/stream plumbing (`IntoIterator`, `.collect()`). Whenever a producer builds a collection and passes it to a consumer (whether inside one function, across recursive functions, across DBSP streams, or across separate collection-producing/consuming functions), the optimizer **fuses the pipeline or hoists the consumer directly inside the producer** so each element is consumed in a register the moment it is produced, without storing the intermediate collection in RAM:

- **Vertical & horizontal Weld loop/builder fusion:** Multi-stage `.where`/`.map`/`flatMap`/`group`/`><` (`fold`) and counted `Theta` chains collapse into a single loop with zero intermediate arrays; multiple consumers reading one producer (`(sum(xs), max(xs), count(xs))`) undergo **horizontal fusion** into a single memory pass with all accumulators live in registers.
- **Cross-function deforestation & 2-input zipped producer hoisting:** Recursive list/tree producers feeding fold consumers (`RecDeforest`), chained Value-Hole TRMC stages (`TrmcStageFuse`), DBSP push-pull stream chains (`FusedPushPull`), and inter-procedural collection producer $\to$ consumer calls (`consume(produce(xs))`, `.where`/`.map`/`>< (+)` pipelines, `f3(f2(f1(xs)))`, and **2-input zipped producers** `consume(zip_produce(xs, ys))`) hoist and fuse across function boundaries when the intermediate collection does not escape — streaming elements directly in CPU registers with **`0 B` intermediate heap allocation** (and rolling back atomically if a candidate cannot fuse, guaranteeing zero code bloat).
- **Perceus exact reference counting with `RC == 1` in-place mutation & residual-shell reuse:** Whenever a value *must* be materialized, Zed uses deterministic, pause-free Perceus RC. Any array `.push`/`.set`, record `with { ... }`, map insert, or recursive tree rebuild whose reference count is `1` mutates **in place at C speed** (reusing matching dead shells via verified `reuse_tokens` and `Tuple2Slab` recycling), while static `SharePlan` analysis eliminates atomic RMW instructions on thread-local values.

### 2.2 Value-Identity Semantics, Zero Defensive Copies, & Layout-Abstract Remapping

- **Deep value equality & $O(1)$ structural sharing:** `==` always compares mathematical value (never pointer identity, ignoring collection traversal `order` and `#hint` facets such as `layout` and `names`). Passing a multi-gigabyte array, map, or document snapshot to another function or parallel task shares structure in $O(1)$ with copy-on-write safety and zero defensive copies.
- **Scatter–gather unification:** Scattering into buckets (`words.group(w -> w.len).count`) and gathering per key (`for n in 0..=maxLen { words.where(w -> w.len == n).count }`) lower to the **same kernel normal form**, letting the planner choose the fastest execution strategy automatically.
- **Zero-copy dimension remapping:** Transposing a matrix or switching NHWC $\leftrightarrow$ NCHW (`a as (r -> c -> x) into (c -> r -> x)`) updates its `layout(...)` `#hint` descriptor with **zero data copy**; AoS $`\leftrightarrow`$ SoA, cache blocking, and bank-conflict-free GF(2) XOR swizzles happen invisibly underneath invariant logical keypaths.

### 2.3 Deterministic Concurrency, Speculative Cancellation, Time Travel, & Reactive Incrementality

- **Zero data races & bit-identical `1-core == N-core` determinism:** Acyclic DDG semantics make data races impossible. Independent branches and parallel reductions (`><`) yield bit-identical outputs at any core count — including canonical balanced-tree compensated floating-point sums.
- **Speculative parallel booleans (`&&&` / `|||`) & automatic cancellation:** `p(x) &&& q(x)` evaluates `p(x)` and `q(x)` concurrently and **immediately cancels the losing sibling** the moment either returns `false`. Likewise, parallel searches such as `(for i in n.. { i }).where(isPrime).first` speculate across chunks and cancel all higher-key tasks on the first lower-key hit.
- **Non-empty chunks & explicit single-`else` failure bubbling:** `.chunkBy(...)` guarantees statically non-empty chunks (eliminating empty-group / flush-last-group bugs at compile time), while loose failure atoms bubble through `?.` and arithmetic until handled explicitly in a single `else` clause (`expr else #outOfBounds -> -1, #divByZero -> 0, _ -> -2`; zero `null`, zero uncaught exceptions, zero `-1` sentinels, and no chained `else ... else ...`).
- **Zero-cost-when-unread time travel (`::frames`) & deterministic port replay:** Every generation loop exposes its full state history as an ordinary indexed array `run::frames[t].field` — retained **only when demanded** (`0 B` overhead when unread!). External port logs enable bit-exact deterministic replay, time-travel debugging, and live hot-swap evolution (`Continue` / `Replay`).
- **Spreadsheet-style incrementality (`@memoized` / DBSP) with early cutoff:** Annotating a derived query `@memoized` compiles it into an incremental DBSP Z-set dataflow graph. Editing a single input row propagates only the $O(|\Delta|)$ dirty cone and cuts off early whenever an intermediate aggregate value is unchanged.

<pre><code><i>// 1. Cross-function producer -&gt; consumer: `.where`/`.map` pipelines and 2-input zipped</i>
<i>//    producers fuse into `&gt;&lt; (+)` consumers in CPU registers with 0 B intermediate heap RAM.</i>
active_scores(xs: [<b>int</b>], cutoff: <b>int</b>) -&gt; [<b>int</b>] =
  xs.where(x -&gt; x &gt;= cutoff).map(x -&gt; x * 2).orderedValues;

zip_products(xs: [<b>int</b>], ys: [<b>int</b>]) -&gt; [<b>int</b>] =
  <b>for</b> i <b>in</b> 0..&lt;min(xs.len, ys.len) {
    xi = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
    yi = ys[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
    xi * yi
  };

sum_all(ys: [<b>int</b>]) -&gt; <b>int</b> = ys &gt;&lt; (+) <b>else</b> <b>#empty</b> -&gt; 0;

fused_total(xs: [<b>int</b>], ys: [<b>int</b>]) -&gt; <b>int</b> =
  sum_all(active_scores(xs, 10)) + sum_all(zip_products(xs, ys));  <i>// 0 B intermediate heap allocation</i>

<i>// 2. Perceus RC == 1 in-place mutation: non-aliasing fallback keeps `xs` uniquely owned</i>
<i>//    (`RC == 1`) so `.set` updates the backing buffer in O(1) with zero array copies.</i>
set_in_place(xs: [<b>int</b>], idx: <b>int</b>, val: <b>int</b>) -&gt; [<b>int</b>] =
  xs.set(idx, val) <b>else</b> <b>#outOfBounds</b> -&gt; [];

<i>// 3. Speculative parallel search &amp; parallel short-circuiting boolean (cancels loser automatically)</i>
both_ok(a: Data, b: Data) -&gt; <b>bool</b> = heavy_check(a) &amp;&amp;&amp; heavy_check(b);
first_prime_from(n: <b>int</b>) -&gt; <b>int</b> | <b>#notFound</b> = (<b>for</b> i <b>in</b> n.. { i }).where(is_prime).first;

<i>// 4. Time-travel undo over ::frames (retained ONLY because ::frames is read)</i>
sim = <b>loop</b> t {
  <b>while</b> t &lt; edits.len &amp;&amp; !closed;
  <b>initial</b> .doc = empty_doc;
  .doc' = doc.patch(edits[t] <b>else</b> <b>#outOfBounds</b> -&gt; noop_edit);
};
prev_doc = sim::frames[sim::len - 2].doc <b>else</b> <b>#outOfBounds</b> -&gt; empty_doc;

<i>// 5. Spreadsheet-style DBSP incremental query with dirty-cone early cutoff</i>
<b><i>@memoized</i></b>
region_margin = sales
  .join(costs, on: <b>#sku</b>)
  .group(((s, c)) -&gt; s.region)
  .map(rows -&gt; rows.map(((s, c)) -&gt; margin(s, c)) &gt;&lt; (+));</code></pre>

---

## 3. Automatic Vectorization & Parallelization of Recurrences, DP, and General Loops

Because Zed's dataflow graph exposes exact value dependencies with zero hidden aliasing, the compiler recognizes and lowers **both array-builder recurrences and naive recursive functions** — as well as general nested loops — into asymptotically optimal, vectorized, and parallelized code with **bit-identical `1-core == N-core` determinism**.

### 3.1 Naive Recursion Automatically Lowered to DP & Wavefronts

Pure top-level recursive functions whose self-calls shift $d \ge 1$ integer indices by constant affine offsets (while forwarding invariant parameters such as strings or tables unchanged) are automatically analyzed and rewritten fail-closed into loops, preserving exact semantics on every input (including negative coordinates and arbitrary-precision `BigInt`):

| Recursive Shape Detected | Automatic Lowering | Time & Space |
| --- | --- | --- |
| **1D constant-coefficient linear ($`L \le 4`$)** — e.g., naive `fib(n)` | Exact companion-matrix binary exponentiation | $O(L^3 \log n)$ time, $O(1)$ space (works for 100+-digit `BigInt`!) |
| **1D general bounded-lag ($`L \le 8`$)** — e.g., nonlinear `f(n - 1) + f(n - 2) + n` | Rolling $L$-register `Theta` loop (`0 B` heap) | $O(n)$ time, $O(1)$ registers |
| **$d$-D bounded-lag ($`d \ge 2`$)** — e.g., eager or early-equal recursive Levenshtein `lev(i, j)`, 2D/3D LCS, 4D hypergrid DP, skewed `f(i - 1, j) + f(i - 1, j + 1)` | Certified integer separating hyperplane normal $\mathbf{n}$ ($`\mathbf{n} \cdot \mathbf{d}_k \ge 1`$) + unimodular integer shear $`U \in GL_d(\mathbb{Z})`$ ($`\det U = \pm 1`$) $\to$ tiled $d$-D affine wavefront with $O(\text{frontier})$ ring buffer | $`O(\prod N_r)`$ time, $O(N^{d-1})$ frontier memory (no exponential blowup!) |

### 3.2 Array-Builder Recurrences & General $d$-D Affine Wavefront Engine

Recurrences written declaratively as indexed array builders (`f[i in 2..=n] = ...`, `d[i][j] = ...`) share the exact same affine wavefront machinery:

- **Exact unimodular skewing & SIMD strip synthesis:** Given dependence vectors $`\{\mathbf{d}_k\}`$, the planner computes a minimal integer hyperplane normal $\mathbf{n}$, a verified unimodular skew pair $(U, U^{-1})$ satisfying $`U \cdot U^{-1} = I_d`$ and $`U \mathbf{d}_k \ge 0`$, and an intra-hyperplane SIMD step vector $`\mathbf{v} \in \ker(\mathbf{n}) \cap \mathbb{Z}^d \setminus \{\mathbf{0}\}`$ minimizing linear memory stride. Because $\mathbf{n} \cdot \mathbf{v} = 0$ while $`\mathbf{n} \cdot \mathbf{d}_k \ge 1`$, the $W$ cells $\mathbf{p}, \mathbf{p} + \mathbf{v}, \dots, \mathbf{p} + (W-1)\mathbf{v}$ are provably data-race-free and execute as a single SIMD strip.
- **2D fast-loop pingpong/2x-skew, 1D stack-loop & register-pinning:** Tight 1D/2D dynamic-programming loops (such as Levenshtein edit distance) lower directly to stack-resident pingpong / 2x-skewed ring buffers with register-pinned recurrences and `min`-reassociation, beating `gcc -O3` with zero heap allocation.
- **Quantum-gated multicore dispatch & `S0` serial collapse:** Above the calibrated work quantum (`65,536` cells) on multicore targets, all tiles on the same hyperplane wave $w = \mathbf{n} \cdot \mathbf{t}$ execute in parallel across cores via `HeartbeatScheduler` with an $O(\text{frontier})$ ring buffer (`O(min(m, n))` in 2D, `O(N^2)` in 3D). Below the quantum — or whenever `--single-core` / `--no-threads` is set at $`\mathbf{S}_0`$ — the loop collapses directly to L1-resident serial SIMD with zero thread-pool spawn or synchronization overhead.

### 3.3 General Nested-Loop Auto-Vectorization, LICM, Mod-SR, Scans & Fixpoints

Beyond explicit recurrences, `zed-opt` automatically transforms general loops, folds, and fixpoints:

- **Nested-loop invariant reduction hoisting & unit-stride modulo strength reduction:** In nested loops like `for i in 0..<N { for j in 0..<N { a[i] += j mod u }; a[i] += r }`, `nested_licm` proves the inner exact-integer sum independent of `i` (guarding against 0-trip `#divByZero` traps and refusing unannotated floats) and hoists it out of the outer loop — reducing $O(N^2)$ to $O(N)$. Even when the inner loop *depends* on `i` (e.g., `(i + j) mod u`), `iv_mod_sr` replaces `j mod u` with a single pre-header remainder plus a branchless wraparound counter (`next_r = rem + 1; rem' = if next_r == u { 0 } else { next_r }`), eliminating every hardware `idiv` inside the hot loop and unlocking native SIMD vectorization (`I64X2`/`I32X4`) and multicore outer-loop chunking.
- **Closed parallel/fixpoint synthesis catalog:**
  - Associative `fold` / `><` (including canonical balanced-tree compensated `f64` sums) $\to$ $O(\log n)$-span balanced tree reduction.
  - Finite-state loops (`state[i] = step(state[i - 1], ch[i])`, e.g., CSV/JSON lexers) $\to$ $O(\log n)$-span parallel Blelloch prefix scan over state-transition tables.
  - Affine/semiring recurrences $`\mathbf{x}_i = A_i \mathbf{x}_{i-1} + \mathbf{b}_i`$ $\to$ parallel semiring matrix prefix scan ($`O(\log n)`$ span).
  - Matching left/right folds (Third Homomorphism Theorem / AUX-homsynth) $\to$ synthesized parallel list homomorphism.
  - Monotone relational `fix` $\to$ semi-naive delta fixpoints; closed-semiring graph closure $\to$ Tarjan-SCC block-triangular Bellman closure; selective + superior semirings (shortest paths, Viterbi) $\to$ $O((V + E) \log V)$ Knuth–Dijkstra best-first fixpoint; unbalanced tree folds $\to$ $O(\log^2 n)$-span rake-compress contraction; CALM-monotone subgraphs $\to$ coordination-free parallel execution; exact `int`/`rat` discrete convolutions $\to$ exact $O(n \log n)$ NTT + CRT.

<pre><code><i>// 1. Naive recursive Fibonacci -&gt; automatically lowered to O(log n) companion-matrix squaring</i>
<i>//    (exact arbitrary-precision BigInt, zero exponential recursion).</i>
fib(n: <b>int</b>) -&gt; <b>int</b> = <b>if</b> n &lt;= 1 { n } <b>else</b> { fib(n - 1) + fib(n - 2) };

<i>// 2. Naive recursive Levenshtein -&gt; automatically lowered to tiled 2D affine wavefront</i>
<i>//    with O(min(m, n)) frontier ring, SIMD anti-diagonal strips, and multicore tile dispatch.</i>
lev(i: <b>int</b>, j: <b>int</b>, a: [<b>int</b>], b: [<b>int</b>]) -&gt; <b>int</b> =
  <b>if</b> i &lt;= 0 { j }
  <b>else</b> <b>if</b> j &lt;= 0 { i }
  <b>else</b> {
    ca = a[i - 1] <b>else</b> <b>#outOfBounds</b> -&gt; -1;
    cb = b[j - 1] <b>else</b> <b>#outOfBounds</b> -&gt; -2;
    <b>if</b> ca == cb { lev(i - 1, j - 1, a, b) } <b>else</b> {
      d1 = lev(i - 1, j, a, b);
      d2 = lev(i, j - 1, a, b);
      d3 = lev(i - 1, j - 1, a, b);
      1 + min(min(d1, d2), d3)
    }
  };

<i>// 3. Array-builder recurrence -&gt; identical scalar ring (1D) or affine wavefront (d-D) lowering.</i>
fib_builder(n: <b>int</b>[0..=16384]) -&gt; <b>int</b> {
  f[i <b>in</b> 2..=n] = f[i - 1] + f[i - 2] <b>with</b> f[0] = 0, f[1] = 1;
  f[n] <b>else</b> <b>#notFound</b> -&gt; 0
}

<i>// 4. Nested loop: inner invariant reduction hoisted O(N^2) -&gt; O(N), `j mod u` strength-reduced</i>
<i>//    to zero-idiv wraparound SIMD, and outer independent updates auto-vectorized/parallelized.</i>
nested_sum(n: <b>int</b>[1..=10000], u: <b>int</b>[1..], r: <b>int</b>[0..&lt;10000]) -&gt; <b>int</b> {
  a = <b>for</b> i <b>in</b> 0..&lt;n {
    inner = <b>loop</b> j {
      <b>initial</b> acc = 0;
      <b>while</b> j &lt; n;
      acc' = acc + (j <b>mod</b> u);
      acc'
    };
    inner + r
  };
  a[r] <b>else</b> <b>#outOfBounds</b> -&gt; 0
}</code></pre>

---

## 4. Polynomial $O(n \log n)$ Static Verification, Certifiable Facts, and the 9-Rung Ladder

Every core domain and constraint solver in `zed-domains` runs in **provably polynomial time (targeting $`O(n \log n)`$)** with **zero wall-clock timeouts, zero heuristic iteration caps, and zero online NP-complete SMT**. Acceptance, rejection, and `DomainRefusal` (with concrete counterexamples and repair menus) are strictly invariant to declaration order, variable naming, and CPU speed.

### 4.1 What the Checker Certifies Automatically (12 Abstract Domains)

| Domain / Solver | Representation & Complexity | Certified Facts & Examples |
| --- | --- | --- |
| **Set-Theoretic Types** | Hash-consed canonical DNF + `CarrierMask` | Subtyping, disjointness, exhaustiveness, dead-arm pruning |
| **Integer Intervals & `IntervalSet`** | Exact unbounded `IntInterval` + sorted disjoint interval unions | `0 <= i && i < n`, `cp is int[0..<32, 92, 127..=159]`, machine-word fit (`i64`/`u8`), zero-check elision |
| **Congruences & Stirling Residues** | $x \equiv r \pmod m$ (`CRT`, Granger reduced product) + falling-factorial Stirling expansion | `n mod 2 == 0`, `(x^3 - x) mod 6 == 0`, `(x mod 2 == 1) => (x^2 mod 8 == 1)`, shift/mask strength reduction |
| **Finite Sets** | Canonical sorted `FiniteSet<T>` | Atom/literal membership, `match` coverage, exhaustive `CheckedExhaustive` proofs |
| **IEEE Float Classes** | `FloatInterval` in IEEE `totalOrder` + `may_be_nan` | `f64[finite]`, `f64[nonNaN]`, non-subnormal proofs gating hardware DAZ/FTZ instructions |
| **Reduced Rationals** | `rat[num a..=b, den c..=d]` (`den >= 1`) | Exact positive/bounded rational proofs without rounding drift |
| **Lengths & Cardinalities** | Integer intervals over `.len`, `::card` | Non-empty collection proofs (`xs::len >= 1`), array bounds elision |
| **Grammar Refinements** | `Utf8String matching grammar { ... }` | Nominal grammar identity and recorded implications (e.g., `UnitText`, `Ident`) |
| **Sparse Difference Graph (`DiffGraph`)** | $x - y \le c$, $O((V + E) \log V)$ | Array bounds `i < n`, slice ordering `lo <= hi`, negative-cycle UNSAT witnesses |
| **UTVPI Octagons (`UtvpiSolver`)** | $\pm x \pm y \le c$, doubled-graph $O((V + E) \log V)$ | Tight integer parity ($`2x \le 2k + 1 \implies x \le k`$), `a + b <= 49`, exact odd-cycle detection |
| **Acyclic / Triangular Linear** | Multi-variable linear equalities/inequalities over `int`/`rat` | Exact topological propagation; dense cyclic cores emit deterministic `CoupledDenseSystem` refusal |
| **HC4 Nonlinear + Nelson–Oppen + WTO** | 1-pass HC4 hull revision + union-find equality sharing + 2-phase Bourdoncle WTO fixpoint | `x * x < 100` $\implies$ `int[-9..=9]`, closed-form contracting recurrences (`y' = 3*y div 4 + x`), backward preimages for `@ensure`, symbolic `@cost(O(...))` upper bounds |

- **Exact Constraint Introspection (`::constraints`):** Compile-time expressions can inspect any value's checked constraint cell (`x::min`, `x::max`, `x::range`, `x::residue`, `x::minLen`, `x::maxLen`, `x::constraints.entails(...)`).
- **Closed `@ensure` Elimination:** `@ensure` never inserts silent runtime checks; it discharges `#invalid` via store entailment, `S0` PE, parameter domains, precondition hoisting, or port parse-schema absorption — or rejects naming the exact stopping operation.
- **Deterministic Structural Refusals:** Leaving the tractable core returns one of six named `RefusalKind` diagnostics (`NonLinearTerm`, `CoupledDenseSystem`, `ModulusOverflow`, `UnboundedSplit`, `VarOutOfBounds`, `InvalidConstraint`) with actionable repairs (intermediate bound, `@exact`, or opt-in Rung-8 `proof { }`).

### 4.2 Spec-Fixed 9-Rung Verification Ladder, `zed-verify`, and Lean 4 Audit

Propositions (`law`), loop invariants (`@invariant`), termination measures (`@measure`), algebraic properties, and `@equivalent` switches all flow through one deterministic 9-rung ladder over the grade lattice $`\texttt{Axiom} \gt \texttt{CheckedExhaustive} \mid \texttt{Proved(cert)} \gt \texttt{Bounded} \gt \texttt{Obligated} \gt \texttt{Unknown}`$ (with orthogonal `Assumed(site)` waivers):

1. **Rung 1 — Exhaustive Evaluation & Parametric Naturality:** Enumerates finite/listed domains via PE; polymorphic fixed-shape laws discharge in one index-instance evaluation via parametric naturality.
2. **Rung 2 — Tractable Domains, Polynomials, Stirling Residues & Canonical Operator Normal Forms:** Sparse polynomial/bilinear reasoning (proving `y * w + x < h * w`), factor-preserving equality (`(1+x)^4096 == (1+x)^2048 * (1+x)^2048` without expanding), Stirling congruences, lattice/tropical/GF(2)-ANF/coprime-exponent normal forms, bounded one-unfolding, and one round of proved-law instantiation.
3. **Rung 3 — Weakly Term-Acyclic AC E-Graph:** Saturates under the 28-law catalog and proved non-growing laws with flattened sorted AC multisets (zero step limits, guaranteed termination).
4. **Rung 4 — Automatic Induction:** Structural induction on recursive types, Park fixpoint induction on `fix`, Hoare loop induction on `@invariant`, functional induction along `@measure` descent, and automatic monoid accumulator generalization.
5. **Rung 5 — Ordered Decision-List Bypass ($`O(n \log n)`$) & Non-Explosive Case Split:** Splits only when branch-join precision is lost; halts before exponential blowup, handing open splits to explicit `#cases`.
6. **Rung 6 — Explicit Bounded Model Checking:** Runs only on user-written finite bounds (never hidden cutoffs).
7. **Rung 7 — Content-Addressed Property Testing:** Deterministically seeded by BLAKE3 hash with $O(n \log n)$ halving shrinkers (below proof grade; never licenses optimizations).
8. **Rung 8 — LCF `Proof` Kernel, Reflection (`#reflect`), & `--replay-only` `zed.proof`:** Checks 10-constructor `Proof` terms (`#eval`, `#domain(LinearCert)`, `#rewrite`, `#chain`, `#cases`, `#induction`, `#use`, `#implies`, `#reflect`, `#assume`), LCF tactics (`using`, `byInduction`, `byStrongInduction`, `bySimp`, `byCases`), and user `@decides(Theory)` reflected normalizers. Non-trivial witnesses serialize into BLAKE3-pinned `zed.proof` files; imported packages and `--replay-only` builds verify strictly by cold replay with all proof search disabled.
9. **Rung 9 — Auditable Waivers (`@assume`):** Recorded alongside achieved grade; rejected under `zedc build --strict` and always overridden by any refutation.

**Sealed Trusted Computing Base (`zed-verify` + Lean 4):** `zed-verify` sits isolated at Layer 3 with **zero dependency** on `zed-domains`, `zed-check`, `zed-opt`, `zed-stage`, or `zed-codegen`. It independently replays 3-opcode Farkas / Gomory–Chvátal `LinearCert`s (`Premise`, `NegatedGoal`, `Combine`), exact-integer `BilinearCert`s, `FPTaylor` error-bound proofs, 10-constructor `Proof`s, and ZIR BLAKE3 hash chains in $O(|\text{cert}|)$ time. Its core replay rules and `MOp` machine-code verifier are formally machine-checked in Lean 4 (`verify/lean/ZedVerify.lean`, **`374` verified kernel theorems**, **`374` `#print axioms` guards**, `385` definitions, **`0` `sorry`/`admit`**, `lean --trust=0 -DwarningAsError=true`).

**Three Monotonic Build Tiers (`zedc build`, `--strict`, `--total`) & TLA+ State-Machine Checking:**
- `--strict` rejects unproven `#bug` sites, `@assume` waivers, non-isolated foreign libraries, and unbounded memory values; `--total` additionally requires termination proofs on every loop/recursion.
- Generation loops directly model TLA+ state machines (`initial` = `Init`, primed `x'` = `Next`, `::frames` = behavior trace, `@invariant(p)` = $\square P$, monotone `fix` = explicit-state model checking with first-class replayable counterexample traces).
- `@cost(#required);` mandates checked `@cost(O(...))` bounds on every function in a unit (used across every file of the self-hosted compiler), requiring an explicit `reason:` whenever complexity exceeds $O(n \log n)$.

<pre><code><b><i>@cost</i></b>(<b>#required</b>);

<i>// Proved automatically by Rung 2 (Stirling falling-factorial residue test)</i>
law cube_mod_six(x: <b>int</b>) = (x * x * x - x) <b>mod</b> 6 == 0;

<i>// Proved automatically by Rung 2 (bilinear premise product)</i>
law stride_in_bounds(y: <b>int</b>[0..], x: <b>int</b>[0..], h: <b>int</b>[1..], w: <b>int</b>[1..]) =
  (y &lt; h &amp;&amp; x &lt; w).implies(y * w + x &lt; h * w);

<i>// Checked @cost upper bound + Hoare loop @invariant (Rung 4) + single-origin `.acc'`</i>
<b><i>@cost</i></b>(O(xs::len))
sum_nonneg(xs: [<b>int</b>[0..]]) -&gt; <b>int</b>[0..] {
  run = <b>loop</b> i {
    <b>initial</b> .acc = 0;
    <b>while</b> i &lt; xs.len;
    <b><i>@invariant</i></b>(acc &gt;= 0);
    v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
    .acc' = acc + v;
  };
  run.acc'
}</code></pre>

---

## 5. Set-Theoretic Type System, Inference, Morphisms, and Surface Ergonomics

### 5.1 Kinded Semantic Subtyping & Disjoint Carriers

Types denote sets of values partitioned across pairwise-disjoint carriers (`()`, `bool`, `int`, `rat`, distinct float formats, `Utf8String`/`Bytes`, `#_` atoms, tuples `(..)`, open structural records `{..}`, arrays `[T]`, sets `Set(T)`, and general morphisms `L .. U -> V`). Subtyping is strictly semantic:

```math
S <: T \iff \text{is\_empty}(S \mathbin{\&} !T)
```

- **Full Boolean type connectives:** Unions (`A | B`), intersections (`A & B`), kind-local complements (`int & !0`), and differences (`T \ #notFound`).
- **Bracket & predicate refinements:** Transparent refinements (`(x: int where x >= 0 && x < 10)`) are identical to `int[0..<10]`; multi-interval integer unions (`int[0..<32, 92, 127..=159]`) coalesce eagerly into canonical `IntervalSet`s tested via `x is T` or `x in s` (lowered across 5 native tiers down to branchless bitmasks).
- **Spare-value atom packing:** A union of a bounded integer domain and failure/tag atoms (`int[0..<100] | #unknown | #bad`) packs tag atoms into unused bit patterns with zero separate tag word (fitting in a single `u8`).
- **Regular contractive recursive types (`mu`) with automatic `.fold`/`.map`:** Value-position recursive unions automatically gain structurally terminating `.fold(alg)` catamorphisms and `.map(Param: f)` functors that deforest intermediate trees.
- **No `enum` keyword:** Named atom unions (`type Color = #red | #green | #blue;`) mark family atoms as data (distinct from inline loose failure atoms like `int | #notFound`), providing `Color::values`, `with order(#declared)`, string round-tripping (`Utf8String(c)` / `Color(s)`), and exact exhaustive `match`.

### 5.2 Unified Two-Bound Morphisms & Bijective Maps (`<->`)

One single variance law governs functions, arrays, tensors, strings, maps, sets, and records:

```math
(L_1 .. U_1 \to V_1) <: (L_2 .. U_2 \to V_2) \iff L_2 <: L_1 \;\land\; U_1 <: U_2 \;\land\; V_1 <: V_2
```

- **Guarantee `L` vs. Permission `U`:** Callable functions `(P) -> R` carry open permission `U = _` (classical contravariant parameter / covariant return subtyping); observable data morphisms `L .. U -> V` bound `U` so `::domain`, `::card`, and `.inv` remain exact. Indexing `m[k]` is total (`V`, zero runtime check) when `k <: L`, a compile error when `k` is disjoint from `U`, `V | #outOfBounds` on contiguous intervals (`[T]`, `Utf8String`), and `V | #notFound` otherwise.
- **Auto-total constant maps & zero-alloc `S0` folding:** Indexing a constant map whose domain covers the key's refined type (or inside a `k in m` flow-narrowed branch) proves totality at compile time — erasing `#notFound` handlers completely and folding static lookups at $`\mathbf{S}_0`$ with zero runtime heap allocation.
- **Application $\equiv$ indexing:** Because `U <: _`, any exact array or map passes directly wherever a callable function is expected.
- **Declarative remapping, algebraic folds/scans (`><`, `.scan`, `.foldl`), & named-axis joins:** Multi-level morphisms support `as ... into ...` remapping, `><` parallel reductions (`tree`, `compensated`, `unordered`), `.scan(init, f)` prefix scans (`#canonicalTree` / `#parallel` / `#sequential`), `.foldl(init, f)` left folds, named-level slicing `m[region: "west"]`, and automatic joins on shared level names (`&&` inner, `||` outer, `&& ?` left, `&& !` anti-join).
- **First-class bijective maps (`K <-> V`, `K <->? V`, `m.inv`):** Declares invertible mappings (ideal for wire/enum code tables) enforcing bijectivity at compile time on static displays (`CheckedExhaustive`) and dynamically on `<->?` fallible construction. Both key and value indices are co-indexed and updated synchronously on every mutation; `m.inv` returns the cached/co-indexed inverse in $O(1)$ without rebuilding, and creating a bijective map whose `.inv` is never used emits a compiler warning (`W_BIMAP_INV_UNUSED`) suggesting a standard `->` map instead.

### 5.3 Bidirectional Inference, `DotAssign` Blocks, Single-Origin `acc'`, and Syntax Highlights

- **Exact literal singletons & path-sensitive narrowing:** Literals infer singleton domains (`x = 42` $\to$ `int[42..=42]`), collapsing at explicit ascriptions and widening at loop heads and unannotated module exports. `if`, `match`, `is`, `else #atom ->`, `&&`, `||`, and compound guards narrow both types and relational intervals automatically. Typed holes (`?`) print expected types and matching in-scope bindings (`zedc query --holes --json`).
- **Default-local `DotAssign` blocks (Four Block Forms):** Inside `{ ... }`, bare `x = e;` is always block-local; leading `.x = e;` exposes a structural record field (Form 2 `{ .a = 1; .b = 2; }` $\to$ `{ a: int, b: int }`, Form 3 bare tail expression returns a value). `local` is used only on unit-private top-level declarations and private struct fields.
- **Single-origin loop generations (`acc` vs. `acc'`):** Inside a loop body, `acc` *always* means the value entering the current iteration, and `acc'` *always* means the updated value for the next iteration (DAG-scheduled after `acc' = ...` computes). Ending a Form 3 loop with `acc'` returns the final updated value (while ending with `acc` returns the penultimate value); Form 2 loops may also dot-expose `.acc'` and read `loop { ... }.acc'` on exit.
- **Uniform syntax & single-`else` multi-arm failure handling:** Zero implicit numeric conversions, zero null, zero exceptions. Fallible expressions handle errors in **one single `else` clause** — comma-separated `expr else #outOfBounds -> -1, #divByZero -> 0, _ -> -2` (or braced `else { #a -> x, #b -> y }` or `else (#a | #b) -> x`), where wildcard `_ -> ...` (or `#_ -> ...`) matches any remaining failure atom from `expr` without re-catching atoms produced by earlier arms; bare `else val` (`E_SYN_BARE_ELSE`) and chained `else ... else ...` (`E_SYNTAX_CHAINED_ELSE`) are rejected fail-closed at parse. Also features UFCS (`x.f(a)`), canonical punning (`x:`), named & default parameters, partial currying via `...`, infix calls via `~name~` (zero custom precedence tables), and explicitly parenthesized operator patterns `(0..=9)` / `(-1 | 10)`.

<pre><code><i>// Predicate `where` refinements &amp; coalesced IntervalSet type test (branchless bitmask / range check)</i>
<b>type</b> EvenByte = (b: <b>int</b>[0..=255] <b>where</b> b <b>mod</b> 2 == 0);
<b>type</b> EscapeCp = <b>int</b>[0..&lt;32, 92, 127..=159, 8234..=8238];
needs_escape(cp: <b>int</b>) -&gt; <b>bool</b> = cp <b>is</b> EscapeCp;

<i>// Single-`else` multi-arm failure handling (`_` catches remaining atoms without re-catching arms;</i>
<i>// bare `else` and chained `else ... else ...` are rejected at parse)</i>
compute_rate(divisors: [<b>int</b>], slot: <b>int</b>) -&gt; <b>int</b> | <b>#outOfBounds</b> | <b>#divByZero</b> {
  d = divisors[slot];
  120 <b>div</b> d
}
rate_or_code(divisors: [<b>int</b>], slot: <b>int</b>, stale: <b>bool</b>) -&gt; <b>int</b> {
  raw = <b>if</b> stale <b>then</b> <b>#staleSlot</b> <b>else</b> compute_rate(divisors, slot);
  raw <b>else</b> <b>#outOfBounds</b> -&gt; -1, <b>#divByZero</b> -&gt; 0, _ -&gt; -2
}

<i>// Algebraic morphisms: parallel tree reduction (`&gt;&lt;`), prefix `.scan`, and `.foldl`</i>
prefix_and_total(xs: [EvenByte]) -&gt; ([<b>int</b>], <b>int</b>, <b>int</b>) {
  ps = xs.scan(0, (a, b) -&gt; a + b);
  sum_par = xs &gt;&lt; (+) <b>else</b> <b>#empty</b> -&gt; 0;
  sum_seq = xs.foldl(0, (a, b) -&gt; a + b);
  (ps, sum_par, sum_seq)
}

<i>// Named atom family + exact lookup map (`&lt;-&gt;` bijective map with `.inv` planned post-v0.0.1)</i>
<b>type</b> JoinKind = <b>#inner</b> | <b>#left</b> | <b>#right</b> | <b>#outer</b>;
JOIN_CODE: JoinKind -&gt;? <b>int</b> = { <b>#inner</b> -&gt; 0, <b>#left</b> -&gt; 1, <b>#right</b> -&gt; 2, <b>#outer</b> -&gt; 3 };
encode_join(kind: JoinKind) -&gt; <b>int</b> | <b>#notFound</b> = JOIN_CODE[kind];

<i>// Default-local DotAssign block + Form 2 record + single-origin `acc'` loop</i>
summarize(xs: [<b>int</b>]) {
  total = <b>loop</b> i {
    <b>initial</b> acc = 0;
    <b>while</b> i &lt; xs.len;
    v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
    acc' = acc + v;
    acc'                <i>// DAG-scheduled after `acc' = acc + v` (final updated sum)</i>
  };
  .last = <b>loop</b> i {
    <b>initial</b> acc = 0;
    <b>while</b> i &lt; xs.len;
    v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
    .acc' = acc + v;
  }.acc';               <i>// equivalent Form 2 dot-exposed exit projection</i>
  .count = xs.len;
  .sum = total;
}

<i>// Declarative multi-level remap &amp; named-axis sort (by count, then word)</i>
word_lines(words: [<b>Utf8String</b>]) -&gt; [<b>Utf8String</b>] {
  counts = words.group(w -&gt; w.lower).map(g -&gt; g.count);
  (counts <b>as</b> (w -&gt; n) <b>into</b> ((n, w) -&gt; "${w}: ${n}")).orderedValues
}</code></pre>

---

## 6. Facets, Algebraic Theories (Traits), Information-Flow Taints, `mustConsume`, and `@cryptosafe`

### 6.1 One Unified `Facet(E, V)` Algebra (`@` and `with`)

Physical units, information-flow taints, numerical precision, collection ordering, tensor layouts, algebraic laws, cost bounds, and linear resource tracking are all instances of **one compile-time `Facet(E, V)` / `Lattice(E)` mechanism** (`25` prelude facets + `35` `LANG_FACTS` language-defined facts plus `@intrinsic`, and user-defined total facets). `@name(args)` (prefix) and `with name(args)` (postfix) are two spellings of the exact same attachment; `x::name` reads metadata facts without invoking functions, while `x.name` accesses fields or calls functions (UFCS).

- **Three power-bounded kinds:** `#semantic` (participates in typing and — except `order` — equality: `units`, `taint`, `inexact`, `precision`, `order`, `mustConsume`), `#evidence` (carries a `holds: (E, V) -> bool` concretization whose soundness laws must reach proof grade: `associative`, `commutative`, `idempotent`, `injective`, custom user `parity`), and `#hint` (never alters semantics or equality: `layout`, `names`, `cost`, `@target`).
- **Dead-branch exclusion & strict removal (`without`):** No facet, taint, precision downgrade, or capability requirement from a `GuardSelect`-pruned dead branch ever leaks out. Only `units`, `names`, and `order` allow explicit `without name(args)` (requiring the exact current fact to match); `taint`, `inexact`, `precision`, and `mustConsume` can never be silently stripped.

### 6.2 Algebraic Theories (Traits Without Global Coherence Hazards)

Zed has no global type-class instance table or orphan-rule diamond problems:
- A **theory** is a structural `interface` carrying `law` members (e.g., `Semigroup(T)`, `Monoid(T)`, `CommRing(T)`, `Field(T)`, `OrderedMap(K, V)`) and optional `@erased` specification predicates.
- **Models are ordinary values** passed explicitly as arguments; law obligations discharge at proof grade when ascribed. Inside a function holding a theory parameter over `T`, `+`/`*`/`/`/`0`/`1` elaborate automatically to the theory's operations (rejecting `/` unless `mul` is commutative, and rejecting `Field` models over `f64` or junk totalizations like `inv(0) = 0`).
- **Interface-pinned proof caching:** Caller proofs in `zed.proof` key against the **interface/theory content address**, never the concrete provider implementation — swapping `LinearMap` $\leftrightarrow$ `PamMap` reuses every caller's proofs instantaneously.

### 6.3 Information-Flow Taint, Capabilities, and Linear `mustConsume`

- **Total RVSDG taint noninterference (`#clean < #untrusted`, plus custom `#pii`, `#secret`):** Because control flow is data-flow selection in RVSDG, implicit flows require no program-counter hack. Every operation joins taints from all operands, `if`/`match` selectors, lookup keys, collection **domain taints** (`where`/`group`/`::len`/`::card`), and failure atoms. Security-sensitive sinks (SQL text, templates, regexes, `spawn` paths — which never invoke a shell) require `Utf8String with taint(#clean)`. Only auditable `@sanitizer` functions may lower taint; taint erases to `0 B` at runtime.
- **Structural capabilities & zero ambient authority:** Ports (`MainArgs`, `Files`, `Net`, `Clock`, `Process`) cannot be reached by bare global names; every live (post-PE-pruned) call graph is checked statically against importer `grants` in `zed.manifest`.
- **Linear `mustConsume` without borrow-checker sigils:** Attaching `with mustConsume(by: [commit, rollback], else: "commit or rollback tx")` enforces statically that every value is consumed exactly once by an explicit consumer transition (supporting fallible transitions and `onAbort` cleanup) without introducing lifetime annotations or mutable borrow syntax.

### 6.4 `@cryptosafe(#secret)`: End-to-End Constant-Time Execution & Return Wiping

`@cryptosafe(#secret)` verifies context-sensitively across all transitive callees that branches, memory addresses/allocation sizes, non-DIT instruction operands, and traps/port calls are **100% independent of secrets**:

- **Three automatic branch-free rewrites:** (1) `ctselect` side-by-side selection on secret `if`/`match` (with branch-free failure-flag propagation), (2) full-scan comparisons/lookups/booleans (no early exit or hash shortcuts), and (3) public-bound padded loops for secret `break;`/`until` stops.
- **Rejected leakage vectors:** Secret-indexed array/map lookups, secret-sized allocations, variable-width UTF-8/UTF-16 secret strings, non-constant `div`/`mod`, floats, `rat`, and `int` outside 128 bits are rejected statically with exact constant-time repairs (explicit scan or `ctDivRem`; fixed-layout binary grammars over full-width integers are permitted).
- **Backend preservation, DIT hardware, & return wiping:** Secret bits persist through every ZIR pass (re-verified after each pass), lowering to GPR `cmov`/`csel` (`select_spectre_guard`), `i8x16` `bitselect`, and constant-time Barrett/GM division. A post-emit machine-code verifier audits the final instructions, AArch64 enables `PSTATE.DIT` (x86-64 probes Intel `DOIT`), and every secret register, stack slot, and heap buffer is automatically wiped on return.

<pre><code><i>// Structural algebraic theory (interface + law) with explicit model value (zero global coherence search)</i>
interface Monoid(T) {
  zero: T,
  combine: (T, T) -&gt; T,
  law assoc(a: T, b: T, c: T) = combine(combine(a, b), c) == combine(a, combine(b, c)),
}

<i>// Taint noninterference + auditable @sanitizer boundary</i>
<b><i>@sanitizer</i></b>
sanitize_param(raw: <b>Utf8String</b> <b>with</b> <b>taint</b>(<b>#untrusted</b>)) -&gt; <b>Utf8String</b> <b>with</b> <b>taint</b>(<b>#clean</b>) =
  <b>if</b> raw.len == 0 <b>then</b> "none" <b>else</b> "safe_${raw.trim}";

<i>// Linear mustConsume resource protocol (zero move/lifetime sigils)</i>
<b>type</b> OpenTx = TxHandle <b>with</b> mustConsume(by: [commit, rollback], <b>else</b>: "commit or rollback tx");

<i>// End-to-end constant-time comparison with automatic ctselect &amp; return wiping</i>
<b><i>@cryptosafe</i></b>(<b>#secret</b>)
ct_mac_equal(expected: <b>Bytes</b> <b>with</b> <b>taint</b>(<b>#secret</b>), actual: <b>Bytes</b>) -&gt; <b>bool</b> =
  expected == actual;  <i>// lowered automatically to constant-time full scan + register/stack wipe</i></code></pre>

---

## 7. Exact Numerics, 15 GPU/CPU Float Formats, Physical Units, and Symbolic/AD Calculus

### 7.1 Exact vs. Strict IEEE 754, Precision Lattice, `@approx`, `Fixed`, and `Quant`

- **Unbounded `int` (with exact kept powers $`s \cdot \prod q_i^{e_i}`$) & exact `rat`:** Machine widths (`i8`–`i128`, `u8`–`u128`) are ordinary domain aliases (`u8 = int[0..=255]`). Exact kept-power arithmetic computes products, quotients, and huge powers (`2^10000`) in linear time over coprime bases with decidable exact ordering and single-rounded float conversion. Euclidean `div`/`mod` guarantees $`0 \le x \bmod m \lt m`$ with static $m \ge 1$ enforcement.
- **Strict IEEE 754-2019 default (zero `-ffast-math`):** Bit-identical across `#cpu`, `#wasm`, `#gpu`, and `#mcu` including subnormals and canonical quiet NaN. `int(x)` on a float/rat is a *domain proof* requiring proven integrality; explicit rounding defaults to IEEE ties-to-even (`round`, `floor`, `ceil`, `trunc`, `awayFromZero`, `ties: #away`), decimal-place rounding `places: k` works on `int`/`rat` and rejects binary floats, and `allocate(total, weights, places: k)` performs exact largest-remainder conservation.
- **Precision-contamination lattice (`#exact < #ieee < #approx < #quantized`):** Tracks rounding provenance (recognizing exact integer/power-of-2/Sterbenz operations), warns on `==` or map keys over `inexact()` floats, and lets APIs require `with inexact(false)` or `with precision(#ieee)`.
- **Lexical `@approx` + `FPTaylor` verification:** `@approx(relErr: e)` / `@approx(absErr: e)` unlocks hardware `RSQRTPS`/`rcp.approx` + Newton steps, range-reduced Remez minimax polynomials, 256-entry SIMD activation LUTs, CORDIC, or auto-integerization (`prefer: #fixed` $\to$ `Fixed(intBits:, fracBits:)`). Every compound budget is statically proved inside `zed-verify` using first-order symbolic Taylor sensitivity bounds (`FPTaylor`), refusing with a concrete worst-case witness if exceeded.
- **Complete 15-format GPU/CPU float & sub-byte integer spectrum:**
  - **15 float formats:** `f128`, `f64`, `f32`, `tf32`, `f16`, `bf16`, `f8e5m2`, `f8e5m2fnuz`, `f8e4m3`, `f8e4m3fn`, `f8e4m3fnuz`, `f6e3m2`, `f6e2m3`, `f4e2m1`, plus `e8m0` OCP MX v1.0 shared block scales.
  - **Fixed/sub-byte integers & ternary:** `i1..=i128`, `u1..=u128`, balanced ternary `t1_58`, and explicit `Quant(elem:, scale:)` block/channel descriptors — all backed by deterministic CPU and GPU emulation fallbacks whenever native ISA instructions are absent, plus strict DAZ/FTZ subnormal guards and hardware-verified **Ozaki II** `fp64` emulation (up to 83× on NVIDIA Blackwell `sm_103`, automatically blocking reduced-accumulator Hopper `wgmma` FP8 units).
- **Four Hurwitz normed division algebras & N-D tensors:** `T` ($`\mathbb{R}`$), `complex(T)` ($`\mathbb{C}`$), `quat(T)` ($`\mathbb{H}`$), `oct(T)` ($`\mathbb{O}`$) with exact carrier laws (forbidding `/` on `quat`/`oct`; `cross` strictly in 3D and 7D), generalized $k$-level tensors `[T; d1, ..., dk]`, per-axis level units, and hierarchical `layout(...)` + GF(2) `swizzle(...)` `#hint` combinators (`coalesce`, `compose`, `zippedDivide`, `tile`, `distribute`, `isAffine`).

### 7.2 Physical Units (Zero Runtime Cost)

Physical units form a finite-dimensional vector space over $\mathbb{Q}$ (`units("kg m/s^2")`, rational powers `m^(3/2)`, 948 collision-free SI/IEC/information spellings with full Unicode & ASCII parity, completely erased at $`\mathbf{S}_0`$):

- **Quantity kinds:** Distinguish dimensionally identical concepts (`N m #torque` vs `J`, `Gy` absorbed dose vs `Sv` dose equivalent, `Bq` vs `Hz`).
- **Affine point units:** `°C` (offset $`273.15\text{ K}`$) obeys exact affine algebra — `°C - °C` yields `K`, `°C + K` yields `°C`, while `°C + °C`, `2 * °C`, and `°C > K` are compile errors.
- **Exact cross-unit comparisons & logarithmic units:** `7 with units("bit") < 1 with units("B")` compares exact scaled values without lossy rounding (using error-free FMA transforms on floats). `log(x)`/`log2(x)`/`log10(x)` carry invariant logarithmic units (`log(m) + log(s) -> log(m s)`, `exp(log(m)) -> m`).
- **$O(d \log d)$ shortest-form printing:** Diagnostics print canonical base form paired with the shortest single-alias form (`kg m^2/s^2 (J)`, `8388608 B (8 MiB)`).

### 7.3 First-Class Symbolic Algebra & Automatic Differentiation over `::zir`

Any pure lambda's hash-consed IR (`((x: f64) -> ...)::zir`) is directly transformable by proof-checked symbolic and AD operators, with **functorial dimensional-unit propagation** across every derivative, gradient, integral, JVP, VJP, and HVP:

- **Symbolic CAS:** `derivative` / `diff`, `simplify` (respecting binder domains as assumptions; floats require explicit `laws: #reals`), `expand`, `collect`, self-certified `integral` (with Risch `#notElementary` / `#notInCarrier` diagnostics), and Boolean/bit-word `nnf`, `anf`, `dnf`, `cnf`, `minimize` (Espresso), `sat`, `valid`, `equivalent`, `modelCount`.
- **Automatic differentiation (`grad`, `jvp`, `vjp`, `hvp`):** `jvp` (forward mode), `vjp` and `grad` / `gradient` (reverse mode via `jvp` $\to$ PE unzip $\to$ linear transpose, using linear tape or **Revolve binomial checkpointing**), and $O(\text{work}(f))$ forward-over-reverse `hvp`. At non-differentiable kinks/ties (`abs`, `min`, `max`), derivatives fail cleanly with `#notDifferentiable(at: site)`.

<pre><code><i>// 15-float (`f4e2m1`..`f128`, `bf16`, `e8m0`) &amp; sub-byte integer (`i4`, `t1_58`) carriers</i>
<i>// with deterministic CPU and GPU emulation fallbacks when native ISA instructions are absent</i>
<b>struct</b> QuantTile { w_fp4: [<b>f4e2m1</b>; 32], scale: <b>e8m0</b>, bias: <b>bf16</b>, mask: <b>u4</b>, tern: <b>t1_58</b> }

<i>// Affine point unit algebra (`degC` / `°C`) + exact cross-unit comparison</i>
dt: <b>f64</b> <b>with</b> <b>units</b>("K") = (25.0 <b>with</b> <b>units</b>("degC")) - (20.0 <b>with</b> <b>units</b>("degC"));      <i>// 5.0 K</i>
warmed: <b>f64</b> <b>with</b> <b>units</b>("degC") = (20.0 <b>with</b> <b>units</b>("degC")) + (5.0 <b>with</b> <b>units</b>("K"));  <i>// 25.0 degC</i>
fits: <b>bool</b> = (7 <b>with</b> <b>units</b>("bit")) &lt; (1 <b>with</b> <b>units</b>("B"));                             <i>// true (exact!)</i>

<i>// Symbolic calculus &amp; built-in AD (`grad`, `jvp`, `vjp`, `hvp`) with functorial SI unit propagation</i>
pos(t: <b>f64</b> <b>with</b> <b>units</b>("s")) -&gt; <b>f64</b> <b>with</b> <b>units</b>("m") =
  0.5 * (9.81 <b>with</b> <b>units</b>("m s^-2")) * t * t;

vel = derivative(pos);              <i>// inferred: (f64 with units("s")) -&gt; f64 with units("m s^-1")</i>
acc = derivative(vel);              <i>// inferred: (f64 with units("s")) -&gt; f64 with units("m s^-2")</i>
v3 = vel(3000.0 <b>with</b> <b>units</b>("ms"));  <i>// lossless rescaling ms -&gt; s; evaluates to 29.43 m s^-1</i>

cubic(x: <b>f64</b>) -&gt; <b>f64</b> = x * x * x - 3.0 * x;
slope_at_2 = grad(cubic, 2.0);               <i>// reverse-mode scalar derivative -&gt; 9.0</i>
(y_fwd, dy_fwd) = jvp(cubic, 2.0, 1.0);      <i>// forward-mode primal + tangent  -&gt; (2.0, 9.0)</i>
(y_rev, pullback) = vjp(cubic, 2.0);         <i>// reverse-mode primal + pullback</i>
curv_at_2 = hvp(cubic, 2.0, 1.0);            <i>// O(work) Hessian-vector product -&gt; 12.0</i>

<i>// Multi-axis reverse-mode gradient with heterogeneous per-axis physical units: (N, W)</i>
energy(x: <b>f64</b> <b>with</b> <b>units</b>("m"), t: <b>f64</b> <b>with</b> <b>units</b>("s")) -&gt; <b>f64</b> <b>with</b> <b>units</b>("J") =
  (10.0 <b>with</b> <b>units</b>("N")) * x + (5.0 <b>with</b> <b>units</b>("W")) * t;
(fx, power) = gradient(energy, 2.0 <b>with</b> <b>units</b>("m"), 3.0 <b>with</b> <b>units</b>("s"));</code></pre>

---

## 8. Algebraic Property Tracking on Morphisms

Zed tracks algebraic properties **per function arrow** (carrier-aware: `+` is associative on `int`/`rat` and refuted on `f64`; `*` is associative on `quat` and non-associative on `oct`) — **automatically and demand-driven** without requiring manual `@associative` annotations:

| Tracked Properties | Automatic Derivation & Checking | Compiler Optimization Unlocked |
| --- | --- | --- |
| `associative`, `commutative`, `idempotent`, `identity(e)`, `zero(z)`, `selective` | Rung 2 canonical normal forms (lattice, tropical, GF(2) ANF, Stirling mod-poly), selection rule, carrier transport, $O(N^2)$ clique check, $O(N^2 \log N)$ Light's test w/ Hopcroft refinement | Parallel tree reduction (`><`), unordered combine-as-arrives (`commutative`), deduplication (`idempotent`), empty-collection fold identity, zero short-circuiting (disabled on `#secret`), Knuth–Dijkstra (`selective` + superior) |
| `injective`, `surjective`, `inverse(g)` | Strict tonicity (`↑s`/`↓s`) $\implies$ `injective`, witness-catalog bijections, exhaustive display verification | Collision-free remaps & reindexing (`as ... into ...`), bijective `<->` / `.inv`, compiler-chosen AoS $`\leftrightarrow`$ SoA / tiled / swizzled layout remapping |
| `monotone(↑s \| ↑ \| const \| ↓ \| ↓s)`, `inflationary` | Structural interval/sign analysis over total arrows | Semi-naive delta `fix`, CALM coordination-free parallel cones, backward preimage bisection, sorted-order preservation through remaps |
| `leftDistributesOver`, `rightDistributesOver` | Algebraic normalizers + proved laws | Semiring matrix prefix scans, Tarjan-SCC Bellman closure, bilinear contraction factorization |
| `reflexive`, `symmetric`, `transitive`, `total` | Order/equivalence law discharge | Deterministic sorting, canonical set/map keys, `match` decision lists |
| `idempotentWrite` (`@idempotentWrite`) | Checked effect/port facet | Safely gates `retry`, `repeat`, and `hedge` resilience combinators on ports (rejecting non-idempotent retries with `E_EOP_NON_IDEMPOTENT_COMBINATOR`) |

**Strict Soundness Split:** Only proof-grade evidence (`Axiom`, `CheckedExhaustive`, `Proved(cert)`) licenses typing conclusions (such as collision elimination) and dynamic scheduling freedoms; property tests (`Bounded`/`Obligated`) never license optimizations, and `@assume` is rejected under `--strict`.

---

## 9. Performance Architecture & Mechanisms (The 5-Layer Speed Engine)

Zed is engineered from first principles to match or beat `-O3` C on single-core workloads while scaling cleanly across multicore CPUs and GPUs — without manual memory management, unsafe pointers, or `-ffast-math`. Every performance mechanism sits in one of five cooperating layers, and every algebraic or fusion rewrite emits a BLAKE3 `RewriteCertificate` verified independently by `zed-verify`:

| Layer | Core Principle | Implemented Mechanisms |
| --- | --- | --- |
| **1. Eliminate Work Before Runtime ($`\mathbf{S}_0`$ PE)** | The fastest instruction is the one never emitted | Full-language $`\mathbf{S}_0`$ constant folding; polyvariant `mix` specialization deduplicated by `CanonicalSpecHash`; Jones's `.rodata` LUTs; `GuardSelect` dead-branch & `TargetSpec` runtime collapse into the compiled binary (`< 1 MB` stripped binaries and `536 B` Tier-0 static-syscall Linux ELF64 executables); zero-cost erasure of units, taints, proofs, `names`, and `layout`; Futamura 1st-projection `struct ... grammar` codecs. |
| **2. Eliminate RAM Traffic (Registers & Reuse)** | Keep data in registers and L1; never allocate what can stream | **Vertical & horizontal Weld fusion** (`Appender`/`Merger`/`DictMerger`/`VecMerger`); **cross-function recursive/TRMC deforestation** (`RecDeforest`, `TrmcStageFuse`) & **cross-function collection producer-consumer hoisting** (`cross_fn_fuse`: `.where`/`.map`/`>< (+)` pipelines and 2-input zipped producers in registers with `0 B` intermediate heap RAM); **DBSP push-pull stream fusion** (`FusedPushPull`) + arrangement CSE; **Perceus `RC == 1` in-place mutation** + residual-shell reuse + 24B `NichedPairNode` / 56B `Tuple2Slab`; static `SharePlan` non-atomic local RC; inline `SmallString`/`SmallBytes` (`0..=14` B, `0` allocs); spare-value atom packing (`u8`); unboxed register SSA (zero artificial allocas); multi-state `for`-loop register unpacking (`theta_unpack_state`); flat-record direct field loads; zero-copy `layout(...)` + GF(2) XOR-swizzled cache blocking; $O(\text{frontier})$ ring buffers for $d$-D DP. |
| **3. Eliminate Algorithmic & Loop Overhead** | Lower asymptotic complexity and strip hot-loop checks | **28-law algebraic catalog** + $O(V + E)$ linear canonicalizer + **flattened sorted $O(m \log m)$ AC-multiset e-graph** + Schwartz–Zippel $O(n)$ refutation; naive recursion $\to O(\log n)$ companion-matrix squaring / $O(n)$ scalar rings / $d$-D affine wavefronts; nested-loop invariant reduction hoisting ($`O(N^2) \to O(N)`$); zero-`idiv` unit-stride modulo wraparound (`iv_mod_sr`) & loop-invariant `FastDiv` multiply-shift hoisting; 3-region boundary-unswitched branchless tiling; single-branch unsigned bounds checks (`UInt(idx) < UInt(len)` — never disabled); `zed-domains`-proved bounds/overflow/`#divByZero` check elision; 5-tier `IntervalSet` bitmask lowering; $O(1)$-stack tail-call & mutual-SCC contification (`contify_scc`); small helper/leaf inlining + projection folding; finite-closure defunctionalization; finger-tree rope concatenation/slicing rewrites; Blelloch FSM scans, Tarjan-SCC Bellman closure, Knuth–Dijkstra fixpoints, exact $O(n \log n)$ NTT+CRT convolution. |
| **4. Maximize Hardware Throughput (SIMD, Multicore, GPU)** | Saturate vector lanes, cores, and tensor engines deterministically | Intra-hyperplane $d$-D SIMD strips ($`\mathbf{v} \in \ker(\mathbf{n})`$); EVL predicated-tail vectorization; SLP & loop auto-vectorization; `--cpu-tiers` multi-versioning & `@intrinsic` dispatch; **ML compiler-pushdown** (fused quantized GEMM, online Flash softmax, `vmap` batch lifting, `vpshufb`/`vpermb`/`vtbl`/`vpdpbusd`/`sdot` quantized kernels — keeping `llama`/`torch`/`jax` ports thin); Z3-verified `MOp` ISA superoptimization peepholes; quantum-gated `HeartbeatScheduler` multicore work-stealing + speculative `&&&`/`\|\|\|` cancellation; GPU NESL/Futhark segmented flattening, recursion-free level-sorted tree folds, & hardware-verified Ozaki II `fp64` emulation (up to 83× on Blackwell); **Dual-Strategy Lowering** (`Speed` monomorphized vs. `Fast` layout-polymorphic sharing one unboxed concrete layout). |
| **5. Enforce Performance Permanently** | Catch every asymptotic or allocation regression mechanically | `@cost(#required);` static complexity contracts (`f::cost`, `f::depth`, `f::costWithMultipliers`); `@equivalent` crossover checks; `zed-benchkit` Core-0 hardware-PMU (`RetiredInstructions`) + `CountingAllocator` $1\times \to 8\times$ asymptotic scaling assertions (`ExpectZero` / `MustAllocate`) with mandatory negative controls; `--debug` location-preserving rewrite filter keeping DWARF 5 line/task/keypath debugging intact. |

---

## 10. Supported Backends, ISAs, Hardware Accelerators, and 7 Compilation Targets

### 10.1 Four Compiler Backends & 6 Native Targets + `wasm32-wasip1`

| Backend | Architecture & Role |
| --- | --- |
| **Pure-Zed Self-Hosted (`zed/backend/`, 228 modules)** | 100% pure Zed SSA with block parameters, Wimmer–Franz $O(N \log N)$ linear-scan regalloc + coalescing, list scheduler, `MOp` post-emit verifier, and **built-in ELF64, Mach-O 64 (chained fixups + ad-hoc `LC_CODE_SIGNATURE`), PE32+/COFF (`IAT`/SEH), and Wasm32 linkers** — cross-compiling all 6 native targets + `wasm32-wasip1` from any host with zero external SDKs. |
| **Cranelift SSA (`zed-codegen`)** | Bootstrap native JIT (`zedc run`/`test`) & AOT ELF/object emission with `ld.lld`/`mold`/system linker + sealed symbol boundary (`< 1 MB` stripped binaries, zero compiler symbols). |
| **WAMI Direct Wasm (`zed-codegen/wasm`, `zed/backend/wasm_full`)** | Lowers structured RVSDG `Gamma`/`Theta` straight to structured Wasm `if`/`block`/`loop` with zero Relooper/Stackifier overhead (`wasm32-wasip1`, WasmGC, SIMD128). |
| **MLIR / LLVM Optimizing & GPU Path (`zed-codegen/{mlir,gpu}`, `zed/backend/{mlir_llvm,gpu_full}`)** | Lowers Mid/Low ZIR through `arith`/`scf`/`linalg`/`vector`/`gpu`/`llvm` dialects to CUDA PTX, validated Vulkan SPIR-V, and LLVM HPC vectorization + cross-language `.bc` inlining. |

**6 Native OS/ISA Targets + `wasm32-wasip1` Cross-Compilation Triples:** `{linux, macos, windows} x {x86_64, aarch64}` (`x86_64-linux`, `aarch64-linux`, `x86_64-macos`, `aarch64-macos`, `x86_64-windows`, `aarch64-windows`) plus `wasm32-wasip1` (`wasm32-wasi`), backed by OS-specific pure-Zed capability/ABI modules in `zed/lib/arch/{linux,macos,windows,wasi,ffi_bridge}.zed` (`openat2` / `F_GETPATH` / `CreateFileW` confinement, `epoll`/`kqueue`/Winsock2, `perf_event_open`/`proc_pid_rusage`, Win64 shadow space & SEH, Apple Silicon `x18` & `MAP_JIT`).

### 10.2 Supported CPU ISAs, SIMD Tiers, & GPU Architectures

Zed supports `--cpu-tiers` multi-versioning and `@intrinsic("...")` / `@equivalent if target::has_intrinsic(...)` dispatch where pure-Zed bodies remain the normative executable specification:

- **x86-64:** Baseline, SSSE3/SSE4.2, AVX2 + FMA, BMI1/BMI2 (`ANDN`/`BLSI`/`BLSR`/`BZHI`/`RORX`/`PDEP`/`PEXT`/`MULX`), AVX-512 (with decoupled `AVX512VL` vs. 512-bit ZMM gating), VNNI (`VPDPBUSD`), `PSHUFB`/`VPERMB` quantized LUTs, AVX10.2 (`VMINMAXPS`, subnormal-guarded `BF16`), AMX, SHA, and Intel DOIT constant-time audit.
- **ARM64 / AArch64 (Linux, Apple Silicon, Windows ARM64):** NEON, `SDOT`/`SMMLA`/`BFMMLA`, `TBL`/`LUTI2`/`LUTI4` quantized LUTs, SVE, SME2, and hardware `PSTATE.DIT` activation.
- **RISC-V:** RV64GC + RVV (EVL predicated tails) in Cranelift/spec; RV32IMAC in planned `#mcu`.
- **WebAssembly:** Wasm32 / Wasm64, WASI Preview 1/2 capability ports, WasmGC, and SIMD128 (`i8x16.swizzle` / `i32x4.dot` for `i4`/`t1_58` LUTs).
- **GPUs & Accelerators:** CUDA PTX (NVIDIA Hopper `sm_90`, Blackwell `sm_100`/`103`/`120`), Vulkan & WebGPU SPIR-V, AMD ROCm/AMDGPU (CDNA3/CDNA4/RDNA4), and Apple Metal — featuring NESL/Futhark multi-versioned segmented flattening, recursion-free level-sorted device tree folds, target-ABI `DeviceTypeEncoder`, vendor-abstracted asynchronous `PipelineBackend` (`mbarrier` / atomic rings / threadgroup barriers), and **DLPack v1.0** zero-copy tensor interop.

### 10.3 The Seven Surface Compilation Targets & Fail-Closed Contract

Every backend declares an **exhaustive, wildcard-free 12-variant `TargetProfile` / `TargetHooks` manifest**; unsupported features or targets never silently fall back to `#cpu` and instead emit structured `TargetBlocker` diagnostics:

| Target | Status | Highlights |
| --- | --- | --- |
| **`#cpu` (`cpu`)** | Active | Multicore `x86_64` / `aarch64` / `riscv64`, Linux/macOS/Windows, SIMD + Heartbeat work-stealing, `< 1 MB` stripped binaries |
| **`#wasm` (`wasm`)** | Active | Direct structured WAMI lowering, WASI capability ports, standalone browser playground bundles, SIMD128 |
| **`#gpu` (`gpu`)** | Active | CUDA PTX + validated Vulkan SPIR-V, segmented flattening, Ozaki II `fp64` emulation, DLPack v1.0 |
| **`#c_library` (`c-library`)** | Active | Symmetric `--c-library` export with C11/C++11 `_Static_assert` headers, sealed local-symbol object boundary, optional Landlock/seccomp isolated `@foreign` child workers |
| **`#cluster`** | Planned (fail-closed) | Naiad/DBSP partitioned workers, CALM barrier placement, 2-phase content-addressed BLAKE3 ZIR shipping, Auto-RPC schema handshakes |
| **`#mcu`** | Planned (fail-closed) | Cortex-M / RV32IMAC / Xtensa, `--total` + `@preallocated` + `@stack(bytes:)`, FPU-less `Fixed(m, n)` + shift-add CORDIC |
| **`#hdl`** | Planned (fail-closed) | `--total` + static-shape subset, backward bit-width propagation, Bluespec guarded atomic rules, SDF FIFOs $\to$ SystemVerilog / FIRRTL |

---

## 11. Tooling, Self-Hosting, and Verification Ergonomics

- **Permanent 4-Way Differential Oracle:** Every language feature and optimization is cross-checked bit-for-bit across `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF (< 1 MB, 0 compiler symbols, live_objects() == 0)`.
- **Hermetic Zero-GC Self-Hosting Fixpoint:** The pure-Zed compiler (`zed/selfhost/`, `zed/backend/`) runs on zero-GC exact Perceus RC + `rc == 1` in-place reuse (`146 MB` peak RSS) and bootstraps to a byte-identical `stage1 -> stage2 == stage3` fixpoint (see [Bootstrapping](Bootstrapping.md)).
- **Content-Addressed Caching & Fast Dev Loop:** α-invariant BLAKE3 ZIR ThinLTO/WHOPR deduplicates monomorphizations globally; patchable `UnitImage`s skip external linking in dev builds; `zed.pins` pins every dependency and proof cryptographically.
- **VS Code LSP Extension & Fast Cold Start:** Native `zedc lsp` powers the VS Code extension with scoped transitive-import cold-start loading (`135.8x` faster cold open: `39.4s -> 290ms`), hover type/contract metadata, go-to-definition (`F12`), and completion.
- **Zero-Config Formatting, Diagnostics & Inspection:** `zedc fmt` enforces one canonical format (`0` drift); `zed-diag` produces structured JSON and closed `RepairOption` menus; `zedc inspect --emit clif|vcode` exposes read-only lowered IR and native disassembly; `zedc query --holes --json` resolves typed holes for editors and agents; `zed-benchkit` enforces hardware-PMU (`RetiredInstructions`) + `CountingAllocator` $1\times \to 8\times$ asymptotic scaling assertions.

---

*See also: [Solving the Multicore Dilemma](Solving-the-Multicore-Dilemma.md) · [Motivations and Design Philosophy Behind Zed](Motivations-and-Design-Philosophy-Behind-Zed.md) · [Partial Evaluation](Partial-Evaluation.md) · [Bootstrapping](Bootstrapping.md) · [Full 35-Chapter Language Specification (`design/README.md`)](https://github.com/ZedPL/zedc/blob/main/design/README.md) · [Interactive Playground (`zedpl.org`)](https://zedpl.org/)*
