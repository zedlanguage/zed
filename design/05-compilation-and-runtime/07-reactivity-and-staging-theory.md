# 5.7 Unified Theory of Reactivity, Hoisting, and Multi-Axis Partial Evaluation

This chapter develops Zed's formal theory unifying **constant folding**, **compile-time partial evaluation (`mix`) and static LUT generation**, **loop- and init-once hoisting ("soft reactivity")**, and **wave-incremental reactive DAG memoization (`@reactive` / `@memoized`)** under a single ordered variability lattice and an explicit **four-axis user tradeoff profile**.

---

## 1. Unifying Principle: One Variability Spectrum

Compilers have historically treated four closely related transformations as unrelated passes:

1. **Constant folding** ("soft partial evaluation") — evaluating small static expressions at compile time when the result is no larger than the code it replaces.
2. **Partial evaluation (`mix`) and static lookup tables (LUTs)** — specializing pure subgraphs over compile-time or finite-domain inputs, trading compile time and compiled binary size for runtime speed.
3. **Loop-invariant and init-once hoisting** ("soft reactivity") — computing pure runtime expressions whose inputs do **not** vary across loop iterations or successive reactive waves **once** per binding lifetime and reusing the result from a direct frame/register slot with zero hash-table or dependency-graph overhead.
4. **Full reactive incrementalization (`@reactive`, `@memoized`, DBSP waves)** — tracking ONLY the **hot-path transitive closure** from dynamic inputs that actually change across successive waves, while pre-computing, hoisting, or early-cutoff-memoizing everything outside that dirty cone.

**Normative Principle:** In Zed, all four transformations are instances of **one single static analysis and cost-bounded placement problem** over the pure RVSDG (`ZirModule`):

- Anything independent of runtime inputs ($\mathbf{S}_0$) belongs to compile-time partial evaluation within the user's compile-time and code-size budgets.
- Anything dependent on runtime inputs that **remain constant across successive waves or loop iterations** ($\mathbf{I}_1$, $\mathbf{L}_d$) belongs to **one-shot hoisting** ("soft reactivity"): compute once when the dynamic input arrives, bind to a slot, and pay zero per-wave memoization overhead.
- Only nodes inside the **forward hot-path transitive closure** $\text{Reach}^+(\mathcal{R}_{\text{wave}})$ of wave-varying inputs (port reads repeated per wave, live playground edits, stream ticks, or loop-varying iterators) ever re-execute across waves — and even inside that hot path, reactive memoization checkpoints are placed **selectively** where provable time savings outweigh lookup, insertion, and memory costs under the user's explicit tradeoff profile.

---

## 2. The Five-Tier Variability Stratum Lattice (`ChangeStratum`)

Within any pure RVSDG region at loop/wave nesting depth $D \ge 0$, every value-producing node $v$ is assigned a **variability stratum** from the finite totally ordered chain:

$$\mathbf{S}_0 \;<\; \mathbf{I}_1 \;<\; \mathbf{L}_1 \;<\; \dots \;<\; \mathbf{L}_{D-1} \;<\; \mathbf{W}_D \;<\; \mathbf{H}_\infty$$

| Stratum | Name | Meaning | Canonical Examples |
|---|---|---|---|
| **$\mathbf{S}_0$** | `Static` | Known completely at compile time (literals, pinned `@hash` build inputs, type/shape metadata, `PeOutcome`). | `2 * pi`, compiled regex DFA for literal pattern, unit conversion factor. |
| **$\mathbf{I}_1$** | `InitOnce` | Depends on runtime-only input(s) established **once** before any wave/loop begins (CLI args, config file read once, loaded weights, outer function parameter invariant across a session). | Parsed JSON schema, pre-normalized lookup map, session configuration derived from startup port read. |
| **$\mathbf{L}_d$** | `LoopInvariant(d)` | Varies with enclosing loop/wave level $d < D$, but is **strictly invariant** across all iterations of inner loops/waves at depths $d+1 \dots D$. | Matrix row stride or precomputed prefix table used inside an inner `for` loop over list items. |
| **$\mathbf{W}_D$** | `WaveReactive(D)` | Lies inside the **forward hot-path transitive closure** $\text{Reach}^+(\mathcal{R}_{\text{wave}})$ of dynamic inputs changing on every wave/tick/edit at depth $D$ (e.g., per-wave port reads, live documentation playground edits, spreadsheet cells). | Re-parsed edited cell, downstream dependent layout node, stream delta query. |
| **$\mathbf{H}_\infty$** | `HotTransient` | Uncacheable / non-reusable ceiling: impure external I/O, `@cryptosafe` / `#secret`-tainted values, non-deterministic reads, or explicitly uncached single-use transients. | Secret key schedule, `stdout <- msg`, volatile clock read, trivial `x + 1`. |

### 2.1 $O(V + E)$ Monotone Propagation & Hot-Path Transitive Closure

In a single topological pass over an acyclic RVSDG region (and Bourdoncle WTO pass over `Theta` cycles):

1. **Roots:**
   - Compile-time constants and pinned build inputs receive $\mathbf{S}_0$.
   - Session-invariant runtime inputs (parameters or port reads outside the enclosing wave/loop) receive $\mathbf{I}_1$.
   - Loop induction variables / per-iteration item bindings at loop depth $d$ receive $\mathbf{L}_d$ (or $\mathbf{W}_D$ at the active reactive wave boundary $D$).
   - Reactive wave input roots $\mathcal{R}_{\text{wave}}$ (per-wave port reads, live playground editable inputs, stream wave arrivals) receive $\mathbf{W}_D$.
   - Any impure effectful node or any node carrying `#secret` taint or residing inside `@cryptosafe` receives the hard ceiling $\mathbf{H}_\infty$.
2. **Pure Join Rule:** For any pure, non-secret node $v = \text{op}(u_1, \dots, u_m)$:
   $$\text{Stratum}(v) = \bigsqcup_{i=1}^{m} \text{Stratum}(u_i)$$
3. **Exact Hot-Path Transitive Closure:**
   $$\text{Reach}^+(\mathcal{R}_{\text{wave}}) = \{\, v \in V \mid \text{Stratum}(v) \ge \mathbf{W}_D \,\}$$
   Every pure node $v \notin \text{Reach}^+(\mathcal{R}_{\text{wave}})$ is **provably invariant** across waves at depth $D$:
   - If $\text{Stratum}(v) = \mathbf{S}_0$, $v$ is eligible for **compile-time partial evaluation / folding / static LUT**.
   - If $\text{Stratum}(v) \in \{\mathbf{I}_1, \mathbf{L}_d\}$ ($d < D$), $v$ is eligible for **one-shot hoisting ("soft reactivity")** into scope $d$, executing once per outer binding with zero per-wave tracking.

---

## 3. Multi-Axis User Tradeoff Profile (`ReactivityProfile`)

Reactivity and partial evaluation trade across **four distinct resource axes** whose relative weights vary widely by deployment target (e.g., an FPU-less MCU with 64 KiB Flash, a `< 1 MB` browser Wasm bundle, a high-throughput server, or an interactive live documentation playground). Zed never hides these tradeoffs behind opaque compiler heuristics; instead, every build target, manifest, CLI invocation, or `@reactive(...)` scope selects an explicit `ReactivityProfile`:

| Axis | Parameters | Tradeoff Controlled |
|---|---|---|
| **Axis 1: Compile Time vs. Runtime** | `compile_work_budget: u64` ($W_{\text{compile}}$), `compile_weight: u64` ($\lambda_c$) | Maximum abstract PE/staging steps per unit and compile-time penalty per saved runtime unit. |
| **Axis 2: Binary / Code Size (LUTs & Clones) vs. Runtime** | `lut_code_budget_bytes: u64` ($M_{\text{lut}}$), `code_size_weight: u64` ($\lambda_{\text{code}}$, cycles saved required per byte of `.rodata`/code) | Hard byte cap on compile-time LUTs and specialized residual clones, plus marginal size-vs-speed price. |
| **Axis 3: Runtime Memo Memory vs. Runtime Time** | `memo_budget_bytes: u64` ($M_{\text{memo}}$), `mem_weight: u64` ($\lambda_{\text{mem}}$, cycles saved required per byte of runtime memo state), `max_untrusted_entries: usize` | Hard byte cap on runtime `@reactive` / `@memoized` tables, marginal RAM-vs-speed price, and deterministic cap for `#untrusted` keys. |
| **Axis 4: Safety & Semantic Ceilings (Non-Overridable)** | Hard fail-closed invariants | Zero caching or LUT-indexing of `#secret` / `@cryptosafe` values; zero caching of impure effects; zero trap introduction on hoisted 0-trip loops; bit-exact parity (`Reactive == Batch == Kernel`). |

### 3.1 Built-In Named Profiles

| Profile | $W_{\text{compile}}$ | $M_{\text{lut}}$ | $\lambda_{\text{code}}$ (cyc/B) | $M_{\text{memo}}$ | $\lambda_{\text{mem}}$ (cyc/B) | Intended Use |
|---|---|---|---|---|---|---|
| **`#tiny`** | $10^5$ | `4 KiB` | `16` | `0 B` | $\infty$ | Microcontrollers, strict size-constrained ELFs; constant folding + scalar hoisting only (zero memo tables). |
| **`#balanced`** (default) | $10^7$ | `64 KiB` | `4` | `4 MiB` | `2` | General native binaries (`< 1 MB` ELF friendly); folds, modest LUTs, loop/init hoisting, selective `@reactive` checkpoints. |
| **`#throughput`** | $10^8$ | `1 MiB` | `1` | `64 MiB` | `1` | Long-running servers, numerical/ML pipelines; aggressive compile-time specialization, larger LUTs, rich reactive caching. |
| **`#playground`** | $5 \times 10^5$ | `32 KiB` | `8` | `16 MiB` | `1` | Interactive docs playground, IDE/LSP, REPL; fast compile time + responsive incremental wave re-evaluation with early cutoff. |

Users may also supply explicit overrides on `@reactive(...)` or in `zed.manifest`, e.g.:

```zed
@reactive(profile: #playground, memoBytes: 8_388_608, lutBytes: 16_384, memWeight: 2)
```

---

## 4. Exact Delineations: Five Closed-Form Admission Rules

For each pure, non-secret candidate subgraph $G$ with statically estimated (via `CostCert` / `zed-domains` / `ValRepr`):

- $C_{\text{eval}}(G)$: static work cost (abstract instruction units) to evaluate $G$;
- $S_{\text{val}}(G)$: output value footprint in bytes;
- $S_{\text{code}}(G)$: code footprint of leaving $G$ unspecialized;
- $K(G) = \prod_{x \in \text{FreeDyn}(G)} |\text{Dom}(x)|$: static input domain cardinality from `zed-domains` (finite $K < \infty$ or $\infty$);
- $T_{\min}(G)$: statically proved minimum reuse/trip count across enclosing loops or waves ($T_{\min} \ge 1$ when loop entry is proved, or $0$ if zero-trip is possible);
- $p_{\text{hit}}(G) \in [0, 1]$: static early-cutoff / cache-reuse factor inside a `@reactive` DAG (strictly positive when $G$ sits on an independent cone or a **narrow-waist** coarsening boundary such as a digest, boolean predicate, count, or structural summary).

The planner (`zed-stage::reactive`) assigns every node one of six deterministic `ReactiveAction` decisions in strict priority order:

### Rule 1 — Constant Folding ("Soft Partial Evaluation", Always On)
- **Scope:** All code (no annotation required).
- **Condition:** $\text{Stratum}(G) = \mathbf{S}_0$, pure, non-secret, $C_{\text{eval}}(G) \le W_{\text{fold}}$, and $S_{\text{val}}(G) \le S_{\text{code}}(G)$.
- **Action:** `FoldStatic` — unconditionally faster and no larger than unspecialized code.

### Rule 2 — Compile-Time Partial Evaluation (`mix`) & Static LUT Emission
- **Scope:** All code (bounded by `ReactivityProfile`).
- **Condition A (Static Precomputation):** $\text{Stratum}(G) = \mathbf{S}_0$, fits within remaining $W_{\text{compile}}$ and $M_{\text{lut}}$, and:
  $$E_{\text{runs}} \cdot \big(C_{\text{eval}}(G) - C_{\text{const\_load}}\big) \;>\; \lambda_c \cdot C_{\text{eval}}(G) + \lambda_{\text{code}} \cdot \max\big(0,\, S_{\text{val}}(G) - S_{\text{code}}(G)\big)$$
- **Condition B (Finite-Domain Dynamic LUT via Jones's Trick):** $K(G) < \infty$, NOT `#secret`/`@cryptosafe`, $S_{\text{lut}} = K(G) \cdot S_{\text{val}}(G) \le M_{\text{lut\_remaining}}$, $K(G) \cdot C_{\text{eval}}(G) \le W_{\text{compile\_remaining}}$, and:
  $$E_{\text{runs}} \cdot \big(C_{\text{eval}}(G) - C_{\text{lut\_index}}\big) \;>\; \lambda_{\text{code}} \cdot S_{\text{lut}}$$
- **Action:** `EmitStaticLut` / specialized constant in `.rodata`. If budget or profitability fails, fall through cleanly to Rules 3–5.

### Rule 3 — Soft-Reactive Hoisting (`InitOnce` & Loop-Invariant Code Motion)
- **Scope:** **Automatic on ALL pure code** (no `@reactive` annotation required!).
- **Condition:** $\text{Stratum}(G) \in \{\mathbf{I}_1, \mathbf{L}_{d'}\}$ with $d' < D_{\text{use}}$, pure, non-secret, **trap-safe** (either $G$ is total/cannot fail, OR `zed-domains` proves $T_{\min} \ge 1$, OR $G$ is guarded behind a one-shot lazy-init slot inside the loop entry so zero-trip loops NEVER trigger spurious traps!), and:
  $$\max(1, T_{\min} - 1) \cdot C_{\text{eval}}(G) \;>\; C_{\text{slot\_spill}} + \lambda_{\text{mem}} \cdot S_{\text{val}}(G)$$
  *(For register-sized values $S_{\text{val}} \le 32\text{ B}$ with $T_{\min} \ge 2$, $C_{\text{slot\_spill}} \approx 0$ and hoisting succeeds unconditionally with ZERO hash-table overhead. For large heap-allocated intermediates, $\lambda_{\text{mem}} \cdot S_{\text{val}}(G)$ prevents hoisting a huge buffer when memory is tight unless reuse justifies it.)*
- **Action:** `HoistInitOnce` (computed once per session/dynamic input arrival into a direct slot) or `HoistLoopInvariant(target_depth)` (hoisted strictly above loop level `target_depth + 1` in `zed-opt::hoist`).
- **One-Shot Dynamic Staging Extension:** When an $\mathbf{I}_1$ value flows into a callee's `SpecMask` across $R \gg 1$ wave invocations (e.g., a runtime regex or schema loaded once), it may be promoted to one-shot `rt_compile` specialization when $R \cdot (C_{\text{unspec}} - C_{\text{spec}}) > C_{\text{rt\_mix}} + \lambda_{\text{mem}} \cdot S_{\text{jit\_code}}$.

### Rule 4 — Selective Wave-Reactive Memoization (`@reactive` / Adapton Early Cutoff)
- **Scope:** **Opt-in** via `@reactive` / `@reactive(...)` (or automatic on `Stream`/DBSP reactive pipelines and the live documentation playground). Ordinary non-`@reactive` batch functions NEVER pay dependency-graph or memo-table overhead.
- **Pre-condition:** Rules 1–3 have already folded $\mathbf{S}_0$ and hoisted $\mathbf{I}_1/\mathbf{L}_{d'}$ completely outside the wave graph. Only nodes $v \in \text{Reach}^+(\mathcal{R}_{\text{wave}})$ remain candidates.
- **Admission Inequality (`MemoWorthwhile`):** A node $v \in \text{Reach}^+(\mathcal{R}_{\text{wave}})$ is admitted as a `MemoCheckpoint` iff ALL four conditions hold:
  1. **Purity & Security:** $v$ is pure, deterministic, NOT `@cryptosafe`/`#secret`-tainted; if `#untrusted`-tainted, its table is bounded by `max_untrusted_entries` with deterministic eviction.
  2. **Minimum Compute Floor ($\tau_{\text{memo}}$):** $C_{\text{eval}}(v) \ge \tau_{\text{memo}}$ where $\tau_{\text{memo}} = C_{\text{lookup}} + C_{\text{eq}}(S_{\text{val}}(v)) + \Delta_{\text{margin}}$ (typically $\ge 48$ abstract cycles). Trivial arithmetic (`a + 1`, field projections, bit ops) ALWAYS fails this floor and recomputes inline.
  3. **Amortized Time-vs-Memory Inequality:** Letting $S_{\text{entry}}(v) = S_{\text{key}}(v) + S_{\text{val}}(v) + S_{\text{meta}}$:
     $$E_{\text{waves}} \cdot p_{\text{hit}}(v) \cdot \big(C_{\text{eval}}(v) - C_{\text{lookup}}(v)\big) \;>\; C_{\text{insert}}(v) + \lambda_{\text{mem}} \cdot S_{\text{entry}}(v)$$
  4. **Narrow-Waist Early-Cutoff & Budget Knapsack:** A checkpoint whose output is coarser/smaller than its input (e.g., `parse(src) -> AstDigest`, `filter(xs) -> count`, `score > threshold -> bool`) earns a cutoff multiplier proportional to its downstream subgraph cost $C_{\text{downstream}}(v)$, because `v_new == v_old` halts the entire downstream wave cone in $O(1)$! All admissible checkpoints are ranked deterministically by net benefit per byte:
     $$\text{Density}(v) = \frac{\text{NetCyclesSaved}(v) + p_{\text{cutoff}}(v) \cdot C_{\text{downstream}}(v)}{S_{\text{entry}}(v)}$$
     and admitted greedily in descending `(Density(v), NodeId(v))` order up to the hard cap $\sum_{v \in \mathcal{M}} S_{\text{entry}}(v) \le M_{\text{memo}}$. Any candidate exceeding $M_{\text{memo}}$ cleanly falls back to Rule 5 (`InlineRecompute`).

### Rule 5 — Uncached Hot Transient (`InlineRecompute`)
- **Scope:** Any node failing Rules 1–4, all impure/external-effect nodes, and all `@cryptosafe`/`#secret` nodes.
- **Action:** `InlineRecompute` — lowered as ordinary straight-line/loop native code with zero memoization or tracking overhead.

---

## 5. Formal Invariants & Semantic Equivalence

1. **Profile & Reactivity Invariance Theorem (4-Way Parity):** For every valid Zed program $P$, any reactive input wave sequence $\vec{w} = (w_0, w_1, \dots, w_T)$, and ANY two `ReactivityProfile` configurations $\Pi_1, \Pi_2$ (including `#tiny` vs. `#balanced` vs. `#throughput` vs. `#playground`, and `@reactive` vs. fresh batch execution):
   $$\text{Eval}_{\text{Reactive}}(P, \Pi_1, \vec{w}) \;=\; \text{Eval}_{\text{Reactive}}(P, \Pi_2, \vec{w}) \;=\; \text{Eval}_{\text{Batch}}(P, \vec{w}) \;=\; \text{Eval}_{\text{Kernel}}(P, \vec{w})$$
   bit-for-bit across integers, canonical IEEE-754 floats, strings, collections, and failure atoms.
2. **Zero Timing Side-Channel Leakage (`@cryptosafe` / `#secret`):** No `#secret`-tainted value or `@cryptosafe` expression may ever receive `EmitStaticLut` (table-lookup cache-timing leak) or `MemoCheckpoint` (hit/miss timing leak). Such nodes are clamped to `HotTransient` (`InlineRecompute`) or pure branchless scalar hoisting with zero data-dependent table accesses.
3. **Trap-Safe Hoisting Invariant:** Hoisting a fallible expression (such as division or array indexing) out of a conditional or loop is **forbidden** unless either `zed-domains` statically discharges the failure atom (`#divByZero`, `#outOfBounds`) OR the loop is proved to execute at least once ($T_{\min} \ge 1$) along an unconditional path OR the hoisted binding uses a lazy-init guard that only evaluates on the first actual entry.
4. **Bounded Memory & Zero Leaks:** Every `ReactiveDag` wave runtime enforces the hard `M_memo` cap deterministically (zero unbounded growth, zero `live_objects()` leak on teardown) and emits structured `--remarks=reactive` explanations reporting each node's `ChangeStratum`, `ReactiveAction`, estimated cycles saved, and bytes spent.

---

## 6. Live Documentation Playground as the Flagship Reactive Workbench

Zed's interactive breadth-first documentation site (`R9-01c`, `docs/site/`) directly exercises and visualizes this entire theory in the browser:

- Every editable code example compiles its pure dependency graph through the `ChangeStratum` partitioner and runs inside the reactive wave harness (`docs/site/runtime/`).
- When a reader edits a literal, slider, or input binding in place, **only the hot-path transitive closure** from that edited input re-evaluates; static folds ($\mathbf{S}_0$), init-once hoisted bindings ($\mathbf{I}_1$), and narrow-waist early-cutoff checkpoints stay cached.
- Readers can toggle `ReactivityProfile` (`#tiny` / `#balanced` / `#throughput` / `#playground`) live and observe the interactive DAG visualizer (`docs/site/visualizers/dag_viz.js`) highlight each node's stratum, action (`FoldStatic`, `EmitStaticLut`, `HoistInitOnce`, `MemoCheckpoint`, `EarlyCutoffHit`, `InlineRecompute`), and exact cycle-vs-memory tradeoff breakdown.

---

## Cross-References

- Interleaved Check–PE `CompileDag`, `BindingTime`, `StageLimits`, and Jones's Trick: [5.2 Interleaved Check–PE DAG](./02-interleaved-check-pe-dag.md)
- DBSP Incremental Waves and `@memoized` Dirty-Cone Cutoff: [3.5 Streams, Waves, and DBSP](../03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md)
- Optimization Strategy and `CostCert`: [5.3 Optimization and Certificates](./03-optimization-and-certs.md)
- `@cryptosafe` Constant-Time Isolation: [4.4 Facets, Units, and Security](../04-type-system-and-verification/04-facets-units-and-security.md)
