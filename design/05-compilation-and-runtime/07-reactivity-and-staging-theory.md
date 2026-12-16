# 5.7 Universal Partial Evaluation, Reactivity, Hoisting, and Multi-Axis Staging Theory

This chapter develops Zed's formal theory elevating **Partial Evaluation (PE)** into a **universal architectural principle** spanning static/dynamic checking, erased metadata, target-specialized runtimes, Futamura 1st-projection libraries, constant folding, static LUT generation, loop- and init-once hoisting ("soft reactivity"), and wave-incremental reactive DAG memoization (`@reactive` / `@memoized`) under a single ordered variability lattice and an explicit **four-axis user tradeoff profile**.

---

## 1. Unifying Principle: Universal Partial Evaluation Across One Variability Spectrum

Mainstream languages split one mathematical idea — **Partial Evaluation** (`eval(mix(p, s), d) == eval(p, s, d)`) — into eight mutually incompatible, ad-hoc fragments: restricted `const fn`/`constexpr` vs. `build.rs`, static typechecking vs. dynamic runtime checks, generics/`const generics` vs. dynamic vtables, `#ifdef`/`#[cfg]` preprocessors vs. manual SIMD dispatch, proc-macros and external parser/codec generators, monolithic runtime archives vs. `no_std` forks, constant folding vs. LICM vs. caching vs. reactive frameworks, and boxed middleware / fixed AoS data layouts.

Two generalizations turn textbook partial evaluation into Zed's complete compilation model:

1. **Abstract values as early inputs (Abstract Interpretation = Domain PE):** The early input `s` need not be a single concrete scalar; it can be an abstract set of values — an exact integer interval `int[1..=65535]`, a congruence `x mod 4 == 0`, a structural union, a physical dimension `m s^-2`, or a taint label `#untrusted`. Partially evaluating a predicate against abstract inputs *is* static typechecking and proof discharge.
2. **A five-tier variability spectrum (`ChangeStratum`):** Inputs do not arrive at only "compile time" or "runtime." Values stabilize at build time ($`\mathbf{S}_0`$), once at process/session startup ($`\mathbf{I}_1`$), across inner loop iterations ($`\mathbf{L}_d`$), or across reactive waves ($`\mathbf{W}_D`$), unifying four classical compiler passes:
   - **Constant folding** ("soft partial evaluation") — evaluating small static expressions at compile time when the result is no larger than the code it replaces.
   - **Partial evaluation (`mix`) and static lookup tables (LUTs)** — specializing pure subgraphs over compile-time or finite-domain inputs, trading compile time and compiled binary size for runtime speed.
   - **Loop-invariant and init-once hoisting** ("soft reactivity") — computing pure runtime expressions whose inputs do **not** vary across loop iterations or successive reactive waves **once** per binding lifetime and reusing the result from a direct frame/register slot with zero hash-table or dependency-graph overhead.
   - **Full reactive incrementalization (`@reactive`, `@memoized`, DBSP waves)** — tracking ONLY the **hot-path transitive closure** from dynamic inputs that actually change across successive waves, while pre-computing, hoisting, or early-cutoff-memoizing everything outside that dirty cone.

**Normative Principle:** In Zed, all four transformations — together with checking, metadata erasure, runtime specialization, and library staging — are instances of **one single static analysis and cost-bounded placement problem** over the pure RVSDG (`ZirModule`):

- Anything independent of runtime inputs ($`\mathbf{S}_0`$) belongs to compile-time partial evaluation within the user's compile-time and code-size budgets.
- Anything dependent on runtime inputs that **remain constant across successive waves or loop iterations** ($`\mathbf{I}_1`$, $`\mathbf{L}_d`$) belongs to **one-shot hoisting** ("soft reactivity"): compute once when the dynamic input arrives, bind to a slot, and pay zero per-wave memoization overhead.
- Only nodes inside the **forward hot-path transitive closure** $`\text{Reach}^+(\mathcal{R}_{\text{wave}})`$ of wave-varying inputs (port reads repeated per wave, live playground edits, stream ticks, or loop-varying iterators) ever re-execute across waves — and even inside that hot path, reactive memoization checkpoints are placed **selectively** where provable time savings outweigh lookup, insertion, and memory costs under the user's explicit tradeoff profile.

### 1.1 Universal Partial Evaluation Across Every Layer of Zed

| Traditional Fragment | Unified Zed Realization via Universal PE |
|---|---|
| `const fn` / `constexpr` / `build.rs` | Any pure Zed function evaluated at stratum $`\mathbf{S}_0`$ under deterministic `StageLimits(W, M)`. |
| Separate static typechecker + runtime validation guards | **Unified Domain-PE Checking:** Every safety check (`div`, indexing, bounds, contracts) has one pure `T \| #failureAtom` predicate semantics. Domain PE over `zed-domains` proves it `true` (pruning the failure atom and runtime check), `false` (compile-time rejection with counterexample witness), or residual (retained checked runtime guard). |
| Separate unit/taint/proof runtime wrappers | **Erased $`\mathbf{S}_0`$ Projection:** Physical units (`units("m s^-2")`), taint (`#clean < #untrusted`), `@erased` ghost proof fields, and algebraic lambda differentiation (`derivative`), integration (`integral`), and simplification (`simplify`) over static SI physical units are $`\mathbf{S}_0`$ metadata paired with values; after checking and compile-time conversion folding (`km -> m` folds to `* 1000.0`), projecting away $`\mathbf{S}_0`$ leaves raw unboxed registers with zero runtime cost. |
| Monolithic runtime archive / `no_std` forks | **Runtime-as-Specialized-Zed:** The pure-Zed runtime (`zed/selfhost/rt/` + `libzed.sys.arch`) is parameterized by an $`\mathbf{S}_0`$ `TargetSpec` (`os`, `arch`, `cores`, `threads_allowed`, `freestanding`, `has_fpu`, `has_pmu`). PE + embedded-runtime dead-code elimination (`--no-threads`, `--single-core`, `--freestanding`, kernel targets) drops unused subsystems (`pthreads`, work-stealing, `BigInt`, DBSP, PMU) to `0 B`, downgrades single-core/WASI RC to non-atomic, inlines hot slab/reuse/indexing paths directly into user loops (`< 1 MB` stripped binaries), and lowers constant-output `main` programs to **`536 B` Tier-0 static-syscall Linux ELF64 executables** ([Runtime and Parallelism §1.4](./05-runtime-and-parallelism.md#14-runtime-as-specialized-zed-zero-monolithic-runtime-archive)). |
| Generics + `const generics` + dynamic vtables | **Stage-Polymorphic Generics & Dimensions:** One function `matmul(a, b)` over element type `T` and shapes `(m, k, n)` monomorphizes and unrolls via `mix` when `T` and shapes are $`\mathbf{S}_0`$, and lowers via witness/stride descriptors under Dual-Strategy Lowering when dynamic. |
| `#ifdef` / `#[cfg]` / manual SIMD dispatch | **Type-Checked `BuildEnv` & `TargetSpec` PE:** Platform branches inspect typed $`\mathbf{S}_0`$ records (`BuildEnv`, `TargetSpec`) across all 6 native targets (`{linux, macos, windows} x {x86_64, aarch64}`) plus `wasm32-wasip1` (`wasm32-wasi`), or $`\mathbf{S}_0`$/$`\mathbf{I}_1`$ `target::has_intrinsic(...)` inside `@equivalent`. Every OS/ISA branch is type-checked on every build; PE erases non-matching branches with zero preprocessor bit-rot. |
| Proc-macros / `protoc` / `yacc` / regex JITs | **Futamura 1st Projection & Static `.rodata` Bijective Maps:** Clean pure-Zed interpreters for bijective text/binary `struct T grammar` codecs, format strings, regex DFAs, HTTP/gRPC routers, and DBSP query plans specialize via `mix` into straight-line native code. Static ($`\mathbf{S}_0`$) bijective maps (`K <-> V`) lower both forward `m[k]` and inverse `m.inv[v]` into zero-heap `.rodata` perfect hashes/LUTs (`0 B` heap, `O(1)` lookup), while dynamic bijective maps use the runtime co-indexed structure. |
| Fixed AoS layouts / hand-tiled DP / boxed middleware | **Staged Layouts, Wavefront Schedules & Zero-Tax EOP:** Passing $`\mathbf{S}_0`$ representation policies (`Packed`, `SoA`, `NicheTagged`, `InlineSmall`), anti-diagonal DP wavefront tiling + `O(min(m, n))` ring-buffer schedules, and `WireGraph`/`Layer`/capability/logging environments collapses layout and middleware abstractions before codegen — compiling disabled tracing or debug logging to `0` emitted instructions. |
| Hand-written C++/CUDA ML kernels & tracing JITs | **ML Compiler-Pushdown (`S0` PE Fusion):** Pure-Zed quantized GEMM (`Q8_0`/`Q4_0`/`MXFP4` across the 15-float `f4e2m1`..`f128` + `e8m0` and sub-byte `i1..=i128` / `u1..=u128` / `t1_58` carriers), online softmax, and `vmap` batching loops specialize over $`\mathbf{S}_0`$ block scales, geometries, and mapped closures via `mix`, fusing dequantization in registers and reusing `RC=1` buffers in place without a separate kernel DSL or tracing JIT. |

### 1.2 Five Non-Negotiable Universal PE Invariants (Normative)

1. **Bit-Exact Semantic Invariance:** `eval(mix(p, s), d) == eval(p, s, d)` holds strictly across integers, canonical IEEE-754 floats, balanced-tree reductions, and failure atoms — continuously checked by the 4-way differential oracle (`zed-kernel == Pre-PE JIT == Post-PE JIT == Stripped AOT`).
2. **Strict `O(n log n)` / Deterministic `StageLimits(W, M)` Termination:** Specialization never relies on wall-clock timeouts or unbounded unfolding; exceeding budget deterministically leaves the subgraph residual at a later stratum ($`\mathbf{I}_1`$ or $`\mathbf{W}_D`$) with identical semantics.
3. **Hard `@cryptosafe` / `#secret` Barrier ($`\mathbf{H}_\infty`$):** Secret-tainted values are statically forbidden from driving branches, specialization keys, code clones, or `.rodata` LUT lookups — preserving hardware constant-time guarantees (Intel DOIT / Arm DIT / RISC-V `Zkt`).
4. **Trap & Effect Purity:** Impure port operations never reorder or duplicate across stages, and fallible expressions never hoist out of zero-trip loops unless proved total or guarded behind a one-shot lazy slot.
5. **Inspectable Residuals (`::zir`, `::residual`, `zedc inspect`, and planned post-`v0.0.1` `zedc explain --pe`):** Every specialization, `.rodata` LUT, hoisted slot, residual check, lowered IR/disassembly (`zedc inspect --emit clif|vcode`), and active target law table (`zedc inspect --relevant-laws <TARGET>`) is deterministic and inspectable by both humans and automated agents.

---

## 2. The Five-Tier Variability Stratum Lattice (`ChangeStratum`)

Within any pure RVSDG region at loop/wave nesting depth $D \ge 0$, every value-producing node $v$ is assigned a **variability stratum** from the finite totally ordered chain:

```math
\mathbf{S}_0 \;<\; \mathbf{I}_1 \;<\; \mathbf{L}_1 \;<\; \dots \;<\; \mathbf{L}_{D-1} \;<\; \mathbf{W}_D \;<\; \mathbf{H}_\infty
```

| Stratum | Name | Meaning | Canonical Examples |
|---|---|---|---|
| **$`\mathbf{S}_0`$** | `Static` | Known completely at compile time (literals, pinned `@hash` build inputs, type/shape metadata, `PeOutcome`). | `2 * pi`, compiled regex DFA for literal pattern, unit conversion factor. |
| **$`\mathbf{I}_1`$** | `InitOnce` | Depends on runtime-only input(s) established **once** before any wave/loop begins (CLI args, config file read once, loaded weights, outer function parameter invariant across a session). | Parsed JSON schema, pre-normalized lookup map, session configuration derived from startup port read. |
| **$`\mathbf{L}_d`$** | `LoopInvariant(d)` | Varies with enclosing loop/wave level $`d \lt D`$, but is **strictly invariant** across all iterations of inner loops/waves at depths $d+1 \dots D$. | Matrix row stride or precomputed prefix table used inside an inner `for` loop over list items. |
| **$`\mathbf{W}_D`$** | `WaveReactive(D)` | Lies inside the **forward hot-path transitive closure** $`\text{Reach}^+(\mathcal{R}_{\text{wave}})`$ of dynamic inputs changing on every wave/tick/edit at depth $D$ (e.g., per-wave port reads, live documentation playground edits, spreadsheet cells). | Re-parsed edited cell, downstream dependent layout node, stream delta query. |
| **$`\mathbf{H}_\infty`$** | `HotTransient` | Uncacheable / non-reusable ceiling: impure external I/O, `@cryptosafe` / `#secret`-tainted values, non-deterministic reads, or explicitly uncached single-use transients. | Secret key schedule, `stdout <- msg`, volatile clock read, trivial `x + 1`. |

### 2.1 $O(V + E)$ Monotone Propagation & Hot-Path Transitive Closure

In a single topological pass over an acyclic RVSDG region (and Bourdoncle WTO pass over `Theta` cycles):

1. **Roots:**
   - Compile-time constants and pinned build inputs receive $`\mathbf{S}_0`$.
   - Session-invariant runtime inputs (parameters or port reads outside the enclosing wave/loop) receive $`\mathbf{I}_1`$.
   - Loop induction variables / per-iteration item bindings at loop depth $d$ receive $`\mathbf{L}_d`$ (or $`\mathbf{W}_D`$ at the active reactive wave boundary $`D`$).
   - Reactive wave input roots $`\mathcal{R}_{\text{wave}}`$ (per-wave port reads, live playground editable inputs, stream wave arrivals) receive $`\mathbf{W}_D`$.
   - Any impure effectful node or any node carrying `#secret` taint or residing inside `@cryptosafe` receives the hard ceiling $`\mathbf{H}_\infty`$.
2. **Pure Join Rule:** For any pure, non-secret node $`v = \text{op}(u_1, \dots, u_m)`$:

   ```math
   \text{Stratum}(v) = \bigsqcup_{i=1}^{m} \text{Stratum}(u_i)
   ```
3. **Exact Hot-Path Transitive Closure:**

   ```math
   \text{Reach}^+(\mathcal{R}_{\text{wave}}) = \lbrace\, v \in V \mid \text{Stratum}(v) \ge \mathbf{W}_D \,\rbrace
   ```
   Every pure node $`v \notin \text{Reach}^+(\mathcal{R}_{\text{wave}})`$ is **provably invariant** across waves at depth $D$:
   - If $`\text{Stratum}(v) = \mathbf{S}_0`$, $v$ is eligible for **compile-time partial evaluation / folding / static LUT**.
   - If $`\text{Stratum}(v) \in \lbrace \mathbf{I}_1, \mathbf{L}_d \rbrace`$ ($`d \lt D`$), $v$ is eligible for **one-shot hoisting ("soft reactivity")** into scope $d$, executing once per outer binding with zero per-wave tracking.

---

## 3. Multi-Axis User Tradeoff Profile (`ReactivityProfile`)

Reactivity and partial evaluation trade across **four distinct resource axes** whose relative weights vary widely by deployment target (e.g., an FPU-less MCU with 64 KiB Flash, a `< 1 MB` browser Wasm bundle, a high-throughput server, or an interactive live documentation playground). Zed never hides these tradeoffs behind opaque compiler heuristics; instead, every build target, manifest, CLI invocation, or `@reactive(...)` scope selects an explicit `ReactivityProfile`:

| Axis | Parameters | Tradeoff Controlled |
|---|---|---|
| **Axis 1: Compile Time vs. Runtime** | `compile_work_budget: u64` ($`W_{\text{compile}}`$), `compile_weight: u64` ($`\lambda_c`$) | Maximum abstract PE/staging steps per unit and compile-time penalty per saved runtime unit. |
| **Axis 2: Binary / Code Size (LUTs & Clones) vs. Runtime** | `lut_code_budget_bytes: u64` ($`M_{\text{lut}}`$), `code_size_weight: u64` ($`\lambda_{\text{code}}`$, cycles saved required per byte of `.rodata`/code) | Hard byte cap on compile-time LUTs and specialized residual clones, plus marginal size-vs-speed price. |
| **Axis 3: Runtime Memo Memory vs. Runtime Time** | `memo_budget_bytes: u64` ($`M_{\text{memo}}`$), `mem_weight: u64` ($`\lambda_{\text{mem}}`$, cycles saved required per byte of runtime memo state), `max_untrusted_entries: usize` | Hard byte cap on runtime `@reactive` / `@memoized` tables, marginal RAM-vs-speed price, and deterministic cap for `#untrusted` keys. |
| **Axis 4: Safety & Semantic Ceilings (Non-Overridable)** | Hard fail-closed invariants | Zero caching or LUT-indexing of `#secret` / `@cryptosafe` values; zero caching of impure effects; zero trap introduction on hoisted 0-trip loops; bit-exact parity (`Reactive == Batch == Kernel`). |

### 3.1 Built-In Named Profiles

| Profile | $`W_{\text{compile}}`$ | $`M_{\text{lut}}`$ | $`\lambda_{\text{code}}`$ (cyc/B) | $`M_{\text{memo}}`$ | $`\lambda_{\text{mem}}`$ (cyc/B) | Intended Use |
|---|---|---|---|---|---|---|
| **`#tiny`** | $10^5$ | `4 KiB` | `16` | `0 B` | $\infty$ | Microcontrollers, strict size-constrained ELFs; constant folding + scalar hoisting only (zero memo tables). |
| **`#balanced`** (default) | $10^7$ | `64 KiB` | `4` | `4 MiB` | `2` | General native binaries (`< 1 MB` ELF friendly); folds, modest LUTs, loop/init hoisting, selective `@reactive` checkpoints. |
| **`#throughput`** | $10^8$ | `1 MiB` | `1` | `64 MiB` | `1` | Long-running servers, numerical/ML pipelines; aggressive compile-time specialization, larger LUTs, rich reactive caching. |
| **`#playground`** | $5 \times 10^5$ | `32 KiB` | `8` | `16 MiB` | `1` | Interactive docs playground, IDE/LSP, REPL; fast compile time + responsive incremental wave re-evaluation with early cutoff. |

Users may also supply explicit overrides on `@reactive(...)` or in `zed.manifest`, e.g.:

<pre><code><b><i>@reactive</i></b>(profile: <b>#playground</b>, memoBytes: 8_388_608, lutBytes: 16_384, memWeight: 2)</code></pre>

---

## 4. Exact Delineations: Five Closed-Form Admission Rules

For each pure, non-secret candidate subgraph $G$ with statically estimated (via `CostCert` / `zed-domains` / `ValRepr`):

- $`C_{\text{eval}}(G)`$: static work cost (abstract instruction units) to evaluate $G$;
- $`S_{\text{val}}(G)`$: output value footprint in bytes;
- $`S_{\text{code}}(G)`$: code footprint of leaving $G$ unspecialized;
- $`K(G) = \prod_{x \in \text{FreeDyn}(G)} |\text{Dom}(x)|`$: static input domain cardinality from `zed-domains` (finite $`K \lt \infty`$ or $`\infty`$);
- $`T_{\min}(G)`$: statically proved minimum reuse/trip count across enclosing loops or waves ($`T_{\min} \ge 1`$ when loop entry is proved, or $0$ if zero-trip is possible);
- $`p_{\text{hit}}(G) \in [0, 1]`$: static early-cutoff / cache-reuse factor inside a `@reactive` DAG (strictly positive when $G$ sits on an independent cone or a **narrow-waist** coarsening boundary such as a digest, boolean predicate, count, or structural summary).

The planner (`zed-stage::reactive`) assigns every node one of six deterministic `ReactiveAction` decisions in strict priority order:

### Rule 1 — Constant Folding ("Soft Partial Evaluation", Always On)
- **Scope:** All code (no annotation required).
- **Condition:** $`\text{Stratum}(G) = \mathbf{S}_0`$, pure, non-secret, $`C_{\text{eval}}(G) \le W_{\text{fold}}`$, and $`S_{\text{val}}(G) \le S_{\text{code}}(G)`$.
- **Action:** `FoldStatic` — unconditionally faster and no larger than unspecialized code.

### Rule 2 — Compile-Time Partial Evaluation (`mix`) & Static LUT Emission
- **Scope:** All code (bounded by `ReactivityProfile`).
- **Condition A (Static Precomputation):** $`\text{Stratum}(G) = \mathbf{S}_0`$, fits within remaining $`W_{\text{compile}}`$ and $`M_{\text{lut}}`$, and:
  ```math
  E_{\text{runs}} \cdot \big(C_{\text{eval}}(G) - C_{\text{const\_load}}\big) \;>\; \lambda_c \cdot C_{\text{eval}}(G) + \lambda_{\text{code}} \cdot \max\big(0,\, S_{\text{val}}(G) - S_{\text{code}}(G)\big)
  ```
- **Condition B (Finite-Domain Dynamic LUT via Jones's Trick):** $`K(G) \lt \infty`$, NOT `#secret`/`@cryptosafe`, $`S_{\text{lut}} = K(G) \cdot S_{\text{val}}(G) \le M_{\text{lut\_remaining}}`$, $`K(G) \cdot C_{\text{eval}}(G) \le W_{\text{compile\_remaining}}`$, and:
  ```math
  E_{\text{runs}} \cdot \big(C_{\text{eval}}(G) - C_{\text{lut\_index}}\big) \;>\; \lambda_{\text{code}} \cdot S_{\text{lut}}
  ```
- **Action:** `EmitStaticLut` / specialized constant in `.rodata`. If budget or profitability fails, fall through cleanly to Rules 3–5.

### Rule 3 — Soft-Reactive Hoisting (`InitOnce` & Loop-Invariant Code Motion)
- **Scope:** **Automatic on ALL pure code** (no `@reactive` annotation required!).
- **Condition:** $`\text{Stratum}(G) \in \lbrace \mathbf{I}_1, \mathbf{L}_{d'} \rbrace`$ with $`d' \lt D_{\text{use}}`$, pure, non-secret, **trap-safe** (either $G$ is total/cannot fail, OR `zed-domains` proves $`T_{\min} \ge 1`$, OR $G$ is guarded behind a one-shot lazy-init slot inside the loop entry so zero-trip loops NEVER trigger spurious traps!), and:
  ```math
  \max(1, T_{\min} - 1) \cdot C_{\text{eval}}(G) \;>\; C_{\text{slot\_spill}} + \lambda_{\text{mem}} \cdot S_{\text{val}}(G)
  ```
  *(For register-sized values $`S_{\text{val}} \le 32\text{ B}`$ with $`T_{\min} \ge 2`$, $`C_{\text{slot\_spill}} \approx 0`$ and hoisting succeeds unconditionally with ZERO hash-table overhead. For large heap-allocated intermediates, $`\lambda_{\text{mem}} \cdot S_{\text{val}}(G)`$ prevents hoisting a huge buffer when memory is tight unless reuse justifies it.)*
- **Action:** `HoistInitOnce` (computed once per session/dynamic input arrival into a direct slot) or `HoistLoopInvariant(target_depth)` (hoisted strictly above loop level `target_depth + 1` in `zed-opt::hoist`).
- **One-Shot Dynamic Staging Extension:** When an $`\mathbf{I}_1`$ value flows into a callee's `SpecMask` across $R \gg 1$ wave invocations (e.g., a runtime regex or schema loaded once), it may be promoted to one-shot `rt_compile` specialization when $`R \cdot (C_{\text{unspec}} - C_{\text{spec}}) \gt C_{\text{rt\_mix}} + \lambda_{\text{mem}} \cdot S_{\text{jit\_code}}`$.

### Rule 4 — Selective Wave-Reactive Memoization (`@reactive` / Adapton Early Cutoff)
- **Scope:** **Opt-in** via `@reactive` / `@reactive(...)` (or automatic on `Stream`/DBSP reactive pipelines and the live documentation playground). Ordinary non-`@reactive` batch functions NEVER pay dependency-graph or memo-table overhead.
- **Pre-condition:** Rules 1–3 have already folded $`\mathbf{S}_0`$ and hoisted $`\mathbf{I}_1/\mathbf{L}_{d'}`$ completely outside the wave graph. Only nodes $`v \in \text{Reach}^+(\mathcal{R}_{\text{wave}})`$ remain candidates.
- **Admission Inequality (`MemoWorthwhile`):** A node $`v \in \text{Reach}^+(\mathcal{R}_{\text{wave}})`$ is admitted as a `MemoCheckpoint` iff ALL four conditions hold:

1. **Purity & Security:** $v$ is pure, deterministic, NOT `@cryptosafe`/`#secret`-tainted; if `#untrusted`-tainted, its table is bounded by `max_untrusted_entries` with deterministic eviction.
2. **Minimum Compute Floor ($`\tau_{\text{memo}}`$):** $`C_{\text{eval}}(v) \ge \tau_{\text{memo}}`$ where $`\tau_{\text{memo}} = C_{\text{lookup}} + C_{\text{eq}}(S_{\text{val}}(v)) + \Delta_{\text{margin}}`$ (typically $\ge 48$ abstract cycles). Trivial arithmetic (`a + 1`, field projections, bit ops) ALWAYS fails this floor and recomputes inline.
3. **Amortized Time-vs-Memory Inequality:** Letting $`S_{\text{entry}}(v) = S_{\text{key}}(v) + S_{\text{val}}(v) + S_{\text{meta}}`$:

   ```math
   E_{\text{waves}} \cdot p_{\text{hit}}(v) \cdot \big(C_{\text{eval}}(v) - C_{\text{lookup}}(v)\big) \;>\; C_{\text{insert}}(v) + \lambda_{\text{mem}} \cdot S_{\text{entry}}(v)
   ```
4. **Narrow-Waist Early-Cutoff & Budget Knapsack:** A checkpoint whose output is coarser/smaller than its input (e.g., `parse(src) -> AstDigest`, `filter(xs) -> count`, `score > threshold -> bool`) earns a cutoff multiplier proportional to its downstream subgraph cost $`C_{\text{downstream}}(v)`$, because `v_new == v_old` halts the entire downstream wave cone in $O(1)$! All admissible checkpoints are ranked deterministically by net benefit per byte:

   ```math
   \text{Density}(v) = \frac{\text{NetCyclesSaved}(v) + p_{\text{cutoff}}(v) \cdot C_{\text{downstream}}(v)}{S_{\text{entry}}(v)}
   ```
   and admitted greedily in descending `(Density(v), NodeId(v))` order up to the hard cap $`\sum_{v \in \mathcal{M}} S_{\text{entry}}(v) \le M_{\text{memo}}`$. Any candidate exceeding $`M_{\text{memo}}`$ cleanly falls back to Rule 5 (`InlineRecompute`).

### Rule 5 — Uncached Hot Transient (`InlineRecompute`)
- **Scope:** Any node failing Rules 1–4, all impure/external-effect nodes, and all `@cryptosafe`/`#secret` nodes.
- **Action:** `InlineRecompute` — lowered as ordinary straight-line/loop native code with zero memoization or tracking overhead.

---

## 5. Formal Invariants & Semantic Equivalence

1. **Profile & Reactivity Invariance Theorem (4-Way Parity):** For every valid Zed program $P$, any reactive input wave sequence $`\vec{w} = (w_0, w_1, \dots, w_T)`$, and ANY two `ReactivityProfile` configurations $`\Pi_1, \Pi_2`$ (including `#tiny` vs. `#balanced` vs. `#throughput` vs. `#playground`, and `@reactive` vs. fresh batch execution):

   ```math
   \text{Eval}_{\text{Reactive}}(P, \Pi_1, \vec{w}) \;=\; \text{Eval}_{\text{Reactive}}(P, \Pi_2, \vec{w}) \;=\; \text{Eval}_{\text{Batch}}(P, \vec{w}) \;=\; \text{Eval}_{\text{Kernel}}(P, \vec{w})
   ```
   bit-for-bit across integers, canonical IEEE-754 floats, strings, collections, and failure atoms.
2. **Zero Timing Side-Channel Leakage (`@cryptosafe` / `#secret`):** No `#secret`-tainted value or `@cryptosafe` expression may ever receive `EmitStaticLut` (table-lookup cache-timing leak) or `MemoCheckpoint` (hit/miss timing leak). Such nodes are clamped to `HotTransient` (`InlineRecompute`) or pure branchless scalar hoisting with zero data-dependent table accesses.
3. **Trap-Safe Hoisting Invariant:** Hoisting a fallible expression (such as division or array indexing) out of a conditional or loop is **forbidden** unless either `zed-domains` statically discharges the failure atom (`#divByZero`, `#outOfBounds`) OR the loop is proved to execute at least once ($`T_{\min} \ge 1`$) along an unconditional path OR the hoisted binding uses a lazy-init guard that only evaluates on the first actual entry.
4. **Bounded Memory & Zero Leaks:** Every `ReactiveDag` wave runtime enforces the hard `M_memo` cap deterministically (zero unbounded growth, zero `live_objects()` leak on teardown) and emits structured `--remarks=reactive` explanations reporting each node's `ChangeStratum`, `ReactiveAction`, estimated cycles saved, and bytes spent.

---

## 6. Live Documentation Playground as the Flagship Reactive Workbench

Zed's interactive breadth-first documentation site (`docs/site/`) directly exercises and visualizes this entire theory in the browser:

- Every editable code example compiles its pure dependency graph through the `ChangeStratum` partitioner and runs inside the reactive wave harness (`docs/site/runtime/`).
- When a reader edits a literal, slider, or input binding in place, **only the hot-path transitive closure** from that edited input re-evaluates; static folds ($`\mathbf{S}_0`$), init-once hoisted bindings ($`\mathbf{I}_1`$), and narrow-waist early-cutoff checkpoints stay cached.
- Readers can toggle `ReactivityProfile` (`#tiny` / `#balanced` / `#throughput` / `#playground`) live and observe the interactive DAG visualizer (`docs/site/visualizers/dag_viz.js`) highlight each node's stratum, action (`FoldStatic`, `EmitStaticLut`, `HoistInitOnce`, `MemoCheckpoint`, `EarlyCutoffHit`, `InlineRecompute`), and exact cycle-vs-memory tradeoff breakdown.

---

## 7. Immediate-Mode, Stored-Mode, and Retained-Mode as Specializations of Reactive Staging

Historically, graphics, UI, database, and systems engineering have treated **immediate-mode**, **stored-mode** (compiled display lists / pre-baked tables), and **retained-mode** (persistent object graphs / incremental handles) as competing architectural paradigms requiring completely different programmer APIs:

- **Immediate-Mode** gives the programmer a clean, stateless, declarative function `f(state) -> commands` with zero manual dirty flags, zero stale-object desync, and zero manual lifecycle management — at the cost of naively rebuilding and re-submitting unchanged structure on every frame or wave.
- **Stored-Mode** pre-compiles completely static artifacts (ROM tables, static display lists, immutable templates) once ahead of time, but breaks down as soon as any parameter becomes runtime-dynamic.
- **Retained-Mode** achieves high incremental throughput by mutating persistent objects in place, but traditionally forces the programmer to manually synchronize shadow state, track invalidation cones, and debug resource leaks.

Under Zed's `ChangeStratum` lattice and `ReactivityProfile` admission rules, **stored-mode and retained-mode are NOT separate programming models — they are compiler-derived specializations of an immediate-mode functional specification**:

| `ChangeStratum` Tier | Classical Mode | Compiler / Runtime Lowering in Zed | Overhead per Subsequent Wave |
|---|---|---|---|
| $`\mathbf{S}_0`$ (`Static`) | **Stored-Mode** | Folded or compiled into `.rodata` / static ROM / static buffer / static template fragment (`FoldStatic`, `EmitStaticLut`) | **$0$ work** (pre-baked at compile time) |
| $`\mathbf{I}_1`$ (`InitOnce`) | **One-Shot Retained-Mode** | Evaluated / retained **once** on first dynamic input arrival into a direct indexed slot or retained port handle (`HoistInitOnce`, `RetainPortInitOnce`) | **$O(1)$ slot read** ($`0`$ hash lookup, $0$ allocation) |
| $`\mathbf{L}_{d'}`$ (`LoopInvariant`) | **Pass-/Frame-Hoisted Retained-Mode** | Evaluated / retained once per outer loop or frame pass above inner depth $d' + 1$ (`HoistLoopInvariant`, `RetainPortLoop`) | **$O(1)$ per inner iteration** |
| $`\mathbf{W}_D`$ (`WaveReactive`, inside $`\text{Reach}^+(\mathcal{R}_{\text{wave}})`$) | **Incremental Retained-Mode with Early Cutoff** | Only the dirty cone from changed roots recomputes; narrow-waist checkpoints stop propagation when `v_new == v_old`, and retained ports emit minimal $\Delta$-patches (`MemoCheckpoint`, `RetainPortPatch`) | **$O(\vert\text{dirty cone}\vert)$** ($`O(1)`$ on early cutoff) |
| $`\mathbf{H}_\infty`$ (`HotTransient`) | **Pure Immediate-Mode Streaming** | Computed inline and streamed directly with zero memoization or retention bookkeeping (`InlineRecompute`, `SubmitImmediate`) | **$0$ cache/handle overhead** |

**Key Consequence:** The programmer writes clear, pure, immediate-mode Zed code. The compiler partitions every expression and port interaction across stored-mode ($`\mathbf{S}_0`$), one-shot retained-mode ($`\mathbf{I}_1`$), pass-hoisted retained-mode ($`\mathbf{L}_{d'}`$), incrementally patched retained-mode ($`\mathbf{W}_D`$), and pure immediate-mode streaming ($`\mathbf{H}_\infty`$) automatically according to the active `ReactivityProfile` — without sacrificing determinism, memory bounds, or observational equivalence.

---

## 8. Extending Reactivity Across Port Boundaries (`RetainedPort` Staging)

Section 2 excluded raw arbitrary side effects from pure memoization because general external effects cannot be replayed or elided blindly. However, real external subsystems behind a **Port** (GPU drivers, browser DOM engines, SQL databases, audio DSP hosts, network/TLS stacks, hardware DMA engines) commonly expose **both** a stateless immediate submission API and a stateful **retained-mode handle API** for the static or slowly-changing portion of a computation.

### 8.1 The `RetainedPort` Staging Algebra

A capability port $P$ may declare an explicit **Retained Staging Adapter** consisting of four typed operations over a static/slowly-changing payload $S$, a wave-varying dynamic delta payload $D$, and a hot-transient per-invocation payload $H$:

1. **`retain(s: S) -> Handle(P) [mustConsume]`** — Allocates and uploads/compiles the external retained resource for lower-stratum input $s$ (content-addressed by `(port_id, blake3(s))` when pure/deterministic).
2. **`patch(h: &mut Handle(P), delta: Delta(D)) -> ()`** — Incrementally updates ONLY the wave-varying portion $D$ on an existing retained handle (skipped completely when narrow-waist early cutoff proves `d_new == d_old`).
3. **`invoke(h: &Handle(P), hot: H) -> Out`** — Executes the port operation against the retained handle and hot-transient arguments at $O(1)$ dispatch cost.
4. **`release(h: Handle(P)) -> ()`** — Deterministic Perceus teardown releasing the external handle immediately upon scope exit, upstream stratum invalidation, or bounded-pool eviction (zero leaked GPU buffers, DOM nodes, or prepared statements).

### 8.2 The Retained Port Commutation Law

A `RetainedPort` adapter is sound if and only if it satisfies the **Retained Port Commutation Law** (`@law` / `@equivalent`), guaranteeing that promoting an immediate-mode port submission to retained mode is strictly **observationally invisible**:

```math
\text{invoke}\big(\text{patch}(\text{retain}(s),\,\Delta d),\, h\big) \;\equiv_{\text{obs}}\; \text{submit}_{\text{imm}}(s,\, d \oplus \Delta d,\, h)
```

for every valid sequence of waves $`(s, d_0, h_0), (s, d_1, h_1), \dots, (s, d_T, h_T)`$ where $s$ stays in a strictly lower `ChangeStratum` than $(d, h)$.

### 8.3 Rule 6 — Resource-Bounded Cross-Port Retention Admission

Retained port handles consume **external device/host resources** $`M_{\text{port}}(h)`$ (e.g., GPU VRAM bytes, live DOM node slots, DB prepared-statement cache entries, open file/socket descriptors) and incur one-time creation/upload cost $`C_{\text{retain}}(s)`$ plus incremental patch cost $`C_{\text{patch}}(\Delta d)`$ and invoke cost $`C_{\text{invoke}}`$, versus immediate re-submission cost $`C_{\text{imm}}(s, d, h)`$.

We extend `ReactivityProfile` with an explicit per-port **External Retention Resource Budget** $`M_{\text{port\_budget}}(P)`$ (strictly bounded, zero unbounded external handle growth). An immediate port call `P.submit(s, d, h)` is promoted to `RetainPort` iff ALL four conditions hold:

1. **Strict Stratum Separation:** $\text{Stratum}(s) \prec \max\big(\text{Stratum}(d), \text{Stratum}(h)\big)$ with $`\text{Stratum}(s) \in \lbrace \mathbf{S}_0, \mathbf{I}_1, \mathbf{L}_{d'} \rbrace`$, so $s$ is genuinely static, init-once, or loop-invariant across multiple invocations.
2. **Verified Adapter & Safety Ceilings:** Port $P$ declares a verified `RetainedPort` adapter, `s` is **NOT** `@cryptosafe`/`#secret`-tainted (secrets MUST NEVER key retained caches or leak via handle reuse timing!), and `#untrusted` inputs bound their retained handle pool by `max_untrusted_entries` with deterministic eviction.
3. **Closed-Form Port-Retention Profitability Inequality:** Over expected wave count $`E_{\text{waves}}`$ and dynamic-change probability $`p_{\text{change}}(d)`$:
   ```math
   E_{\text{waves}} \cdot \Big(C_{\text{imm}}(s, d, h) - C_{\text{invoke}} - p_{\text{change}}(d) \cdot C_{\text{patch}}(\Delta d)\Big) - C_{\text{retain}}(s) \;>\; \lambda_{\text{mem}} \cdot M_{\text{port}}(h)
   ```
   *(Under `#tiny`, $`M_{\text{port\_budget}}`$ is small and $`\lambda_{\text{mem}}`$ is high, keeping low-reuse calls in immediate mode; under `#throughput` or `#playground`, high-reuse pipelines/templates/prepared plans retain immediately.)*
4. **Hard External Capacity Knapsack & Deterministic Eviction:** Admissible retained port handles are ranked by savings density:

   ```math
   \text{Density}_{\text{port}}(h) = \frac{\text{NetPortCyclesSaved}(h)}{M_{\text{port}}(h)}
   ```
   and retained up to $`\sum_{h \in \mathcal{H}_P} M_{\text{port}}(h) \le M_{\text{port\_budget}}(P)`$. Any evicted handle runs `release(h)` deterministically and falls back transparently to `submit_imm` (preserving exact observational equivalence!).

---

## 9. Universal Domain Unification Catalog

Because the five-tier `ChangeStratum` lattice and Rules 1–6 operate generically on any pure RVSDG plus any `RetainedPort` adapter, **eleven major domain-specific optimizations unify automatically as instances of one mechanism**:

| # | Domain | Immediate-Mode Authoring | $`\mathbf{S}_0`$ Stored-Mode | $`\mathbf{I}_1`$ / $`\mathbf{L}_{d'}`$ Retained Handle | $`\mathbf{W}_D`$ Incremental Patch & Cutoff | $`\mathbf{H}_\infty`$ Hot-Transient Stream |
|---|---|---|---|---|---|---|
| 1 | **UI & Browser DOM** | Pure `view(state) -> Tree` (ImGui style) | Static HTML/CSS skeleton & constant class tables | Hoisted theme, font metrics, viewport layout slots | Narrow-waist layout box cutoff + surgical DOM text/attr `patch` (no full Virtual-DOM diff) | Ephemeral hover/scroll/animation coordinates |
| 2 | **GPU Graphics & Compute** | Immediate draw / dispatch calls | Compiled SPIR-V/WGSL/PTX shaders, static meshes & LUTs | Retained `VkPipeline`, persistent VBOs, captured CUDA Graphs | Per-frame uniform buffer `patch` only when transform/material changes | Streaming particle buffers & transient scratch |
| 3 | **Databases & IVM** | Ad-hoc declarative query expressions | Static SQL/query AST + compiled query plan | `PREPARE` statement handle + schema bindings | Retained DBSP materialized views receiving $\Delta$-waves with early cutoff | Bound per-request query parameters & cursor rows |
| 4 | **Audio / DSP & Robotics** | Stateless per-sample `step(cfg, ctrl, x)` | Filter topology & fixed CORDIC/trig ROM tables | Sample-rate filter coefficients (`sin`/`cos`/`exp`) hoisted out of 48 kHz loop | Control-rate (`L_d`) gain/cutoff parameter smoothing updates | Sample-rate PCM frames & sensor DMA streams |
| 5 | **ML Inference & Autograd** | Eager tensor layer calls | Static quantized weight packing (`i4`/`t1_58`/`MXFP`) & BilinearCert plans | `InitOnce` disk-loaded model weights pre-swizzled into GPU/SIMD tiles | Prompt-prefix KV-cache narrow-waist checkpoints across decode tokens | Per-token activations & ephemeral softmax logits |
| 6 | **Compilers, Builds & LSP** | Batch whole-program compile | Prelude & stdlib alpha-ZIR / grammar tables | Toolchain target profile & workspace dependency graph | Per-unit AST/type/ZIR checkpoints with alpha-hash early cutoff & `Patchable UnitImages` | Ephemeral cursor hover & completion probes |
| 7 | **Networking & Serialization** | Stateless request/message builders | Pre-encoded static protocol headers & wire schemas | Retained TLS session tickets, connection pools, HTTP/2 HPACK tables | Incremental header/route delta framing | Per-message dynamic request/response bodies |
| 8 | **Parsing & Regex / Grammars** | Interpret pattern/grammar per input | Compiled regex DFA / PEG bytecode (Corpus `#10`, `grammar_mix`) | Runtime config-loaded pattern compiled once via one-shot `rt_compile` | Incremental packrat dirty-span re-parse on edited buffer | Streaming input bytes / log lines |
| 9 | **Physics & Scientific PDEs** | Reassemble matrix / spatial index each step | Static mesh topology & symbolic sparsity graph | Symbolic sparse LU/Cholesky factorization & static-collider BVH | Dynamic-body BVH leaf refit & incremental constraint updates | Per-substep forces, velocities & contact impulses |
| 10 | **Hardware / FPGA Synthesis** | Functional cycle-step hardware description | Block-RAM / LUT ROM tables baked into bitstream | Boot-time configuration register banks | Clock-enable gated pipeline stages (hardware early cutoff) | Wire-speed streaming datapath samples |
| 11 | **DataFrames & Spreadsheets** | Pure functional table transforms | Static schema projections & constant formula cells | Parsed file/columnar index & `InitOnce` lookup tables | Narrow-waist `groupby`/column checkpoints + incremental row-delta appends | Ephemeral interactive filter/sort previews |

Every entry in this table obeys the exact same 5-tier `ChangeStratum` partition, the exact same 4-axis `ReactivityProfile` tradeoff knobs, the exact same `RetainedPort` commutation law, and the exact same safety ceilings (`@cryptosafe`/`#secret` isolation, trap-safe hoisting, hard memory/handle caps, and zero leaks).

---

## Cross-References

- Interleaved Check–PE `CompileDag`, `BindingTime`, `StageLimits`, and Jones's Trick: [5.2 Interleaved Check–PE DAG](./02-interleaved-check-pe-dag.md)
- DBSP Incremental Waves and `@memoized` Dirty-Cone Cutoff: [3.5 Streams, Waves, and DBSP](../03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md)
- Optimization Strategy and `CostCert`: [5.3 Optimization and Certificates](./03-optimization-and-certs.md)
- `@cryptosafe` Constant-Time Isolation: [4.4 Facets, Units, and Security](../04-type-system-and-verification/04-facets-units-and-security.md)
- Capability Ports and Linear Resource Handles: [3.6 Ports, Capabilities, and Units](../03-core-calculus-and-semantics/06-ports-capabilities-and-units.md)
