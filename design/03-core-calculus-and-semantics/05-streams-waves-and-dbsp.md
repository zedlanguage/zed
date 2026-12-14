# 5. Streams, Waves, and DBSP Incremental Execution

This chapter specifies Zed's reactive semantics for unbounded streams,
hierarchical wave stamps, compile-time progress tracking and watermarks, and
the DBSP/DDlog incremental dataflow engine (including hybrid
push-pull `@memoized` dirty-cone cutoff).

---

## 5.1 Unbounded Streams and Hierarchical Wave Stamps

**Normative.** A `Stream(V)` is an unbounded append-only `Seq` fed by one or
more push ports ([Section 6.2](./06-ports-capabilities-and-units.md#62-push-ports-pull-ports-and-ioreason))
or derived from streams via pure and incremental operators.

- **Streams are immutable values:** Reading a stream never consumes or mutates
  it. Multiple consumers reading `m.stdin` and `m.stdin::bytes` (or branching a
  derived stream into two pipelines) observe the identical sequence of items;
  the runtime retains each entry only until every active reader has advanced
  past it.
- **No premature forcing:** Operations over streams (`map`, `where`, `via`,
  `take`, `find`) are demand-driven and incremental; an unbounded stream is
  never materialized whole.

### Hierarchical Wave Stamps (DDG Tier 3 — Nested Reactive Wave DDGs)

Under Zed's **Three-Tier Algebraic DDG Stratification**
([I.1 §2](../01-philosophy-and-overview/01-design-philosophy.md#2-the-fundamental-principle),
[III.1 §1.7](./01-kernel-calculus-part2.md#17-metatheory)), reactive stream networks
and nested incremental fixpoints constitute **DDG Tier 3 (Higher-Order Dynamic
DDGs)**. Every entry arriving on a push port initiates a **wave** tagged with
an immutable **hierarchical wave stamp**:

```text
WaveStamp ::= (a, c1, c2, ..., ck)
```

- `a ∈ int[0..]` is the outermost arrival coordinate assigned at the root push
  port.
- `c1, ..., ck` are nested inner coordinates introduced by:
  1. Nested streams (for example, each connection accepted by `listen(addr)`
     receives a wave stamp `(a)` and each frame arriving on `conn.input`
     receives `(a, c1)`), and
  2. Incremental recursive scopes (`fix` inside a reactive stream appends an
     inner iteration coordinate `c_j`).

### Product Order (`<=p`) vs Lexicographic Order (`<=lex`)

**Normative.** Wave stamps carry two distinct orders with complementary roles:

| Order | Definition | Role in Semantics |
|---|---|---|
| **Product partial order (`<=p`)** | `(a, c1..ck) <=p (a', c1'..ck')` iff `a <= a'` and `c_i <= c_i'` for every coordinate `i` | **Causal visibility and progress frontiers.** Waves with incomparable stamps may execute concurrently and overtake one another inside pure regions. |
| **Lexicographic total order (`<=lex`)** | Compare component-by-component from outermost `a` inward; shorter prefix precedes longer extension | **Canonical output ordering.** `#keypath` output ports (`m.stdout`, `log`, ordered streams) emit entries in `<=lex` order so concurrent execution never alters output order. |

Output ports may explicitly relax `<=lex` via `with order(#wave)` (ordering
entries within each outermost wave `a` while allowing distinct waves to
interleave as they finish) or `with order(#arrival)` (emitting each entry as
soon as computed; listed in the determinism contract).

---

## 5.2 Compile-Time Progress Tracking, Watermarks, and Stream Combinators

### Naiad Compile-Time Path Summaries, Cycle Acyclicity, and Scope Alignment

**Normative.** Following the Timely/Naiad progress-tracking model, the compiler
attaches a static **path summary** to every edge in the reactive dataflow
graph and enforces three fail-closed compile-time DDG Tier-3 invariants:

- **Typed edge summaries (including explicit `EnterScope` / `LeaveScope`):**
  Each directed edge `(u, v)` records its coordinate transformation `Δ(u, v)`:
  - Zero (`0`) along acyclic pure intra-wave stages;
  - Positive delay (`+k`, `k >= 1`) along a `z^{-k}` delay or feedback edge at
    the active scope coordinate;
  - Explicit **`EnterScope`** (pushing a fresh inner coordinate `0` onto the
    stamp vector `(a, ..., c_j) -> (a, ..., c_j, 0)`) when entering a nested
    stream or incremental `fix` scope, and **`LeaveScope`** (popping the inner
    coordinate `(a, ..., c_j, c_{j+1}) -> (a, ..., c_j)`) upon exiting.
  Path summaries **MUST** compose explicitly across balanced
  `EnterScope`/`LeaveScope` transitions rather than assuming a single global
  coordinate depth, so inner feedback progress never forges false advancement
  on an outer wave coordinate.
- **Strict positive-delay cycle law (`Δ(C) > 0`):** Syntactic feedback cycles
  in a reactive dataflow graph (for `z^{-k}` delays and nested incremental
  `fix` loops) are permitted **if and only if** the composed path summary
  `Δ(C)` around **every** directed cycle `C` in the static graph is **strictly
  positive** in the stamp order (every cycle crosses at least one `z^{-k}` with
  `k >= 1` or positive inner iteration step at its governing scope). Any
  zero-delay feedback cycle (`Δ(C) = 0`) is an **unconditional compile-time
  error** (fail-closed — excluding reactive deadlocks and unguarded
  combinatorial loops).
- **Scope-aligned binary operators:** Every binary stream operator
  (`StreamJoin`, `StreamSemijoin`, `AltNeu` multi-way delta join) **MUST**
  statically verify that all input streams reside at the same nested scope
  depth (`scope(left) == scope(right) == scope(op)`). Joining an outer stream
  with an inner-scope stream requires an explicit `EnterScope` lift so wave
  stamps compare unambiguously.
- **Compile-time all-pairs summaries and runtime frontiers:** All-pairs minimal
  path summaries `P(u, v)` are precomputed at compile time over the static
  dataflow graph and checked independently by `zed-verify`. At run time, the
  scheduler maintains the **frontier antichain** of active in-flight stamps. A
  stateful operator, reduction, or `#keypath` output port at stamp `t` knows
  that stamp `t` is **complete** — no further input with stamp `t' <=p t` (or
  `t' <=lex t` for total-order output) can ever arrive — as soon as no
  in-flight message `(u, t_u)` satisfies `t_u + P(u, v) <= t`.

### Event-Time Watermarks and Window Closure

**Normative.** Every entry arriving at a push port carries its arrival
`Instant`, and `.window` may partition a stream by either arrival `Instant` or
an explicit event-time timestamp field:

- A **watermark** `W` is a progress assertion certifying that no future entry
  with event timestamp `< W` will arrive on that stream.
- Once the watermark advances past a window's upper boundary, the window closes
  deterministically, emits its reduced result, and reclaims its buffered
  entries.
- Late entries arriving after window closure are never silently dropped: the
  window's declared policy either routes late entries to an explicit side
  stream or tags them with an explicit failure/late atom.

### `.merge` and `.latest`

- **`s1.merge(s2)`:** Combines two streams into a single stream tagged with
  entry provenance (preserving arrival order, which the replay harness records
  so `zedc replay` reproduces the exact merge interleaving).
- **`s.latest` and version-pinned snapshot boundaries:** `s.latest` exposes the
  most recent committed value of stream `s` as a slowly changing state signal.
  Joining a high-rate stream `events` against `config.latest` binds every read
  within wave `t` to one **immutable snapshot version** of `config` committed
  strictly before wave `t` — never observing mid-wave updates or accumulating
  unbounded history of prior configurations. Likewise, every `store`
  transaction (`StoreTxn`) pins an immutable pre-transaction snapshot version
  (`base_gen`) on open so concurrent commits **MUST NOT** cause read-skew
  within the transaction, and generation counters **MUST** fail closed on
  overflow rather than saturating.

---

## 5.3 DBSP Incremental Reactive Engine

**Normative.** Rather than recomputing derived collections from scratch on
every arriving wave, Zed's reactive compiler lifts pure collection
queries `Q` into incremental delta circuits `Q^Δ` grounded in **DBSP** (Budiu
et al.) and **Differential Dataflow / DDlog**.

### Fundamental Equivalence Invariant (`incremental == batch`)

For every incrementalized dataflow `Q` and any input stream history
`s_0, s_1, ..., s_t`, integrating the incremental delta outputs MUST equal
evaluating the batch reference semantics `Q` on the accumulated prefix:

```text
I(Q^Δ(D(s)))[t]  ==  Q(s[0..=t])     for every wave t >= 0
```

This equivalence is **bit-exact**, including canonical balanced-tree
floating-point sums, sort stability tie-breaking, and `#keypath` output order.

### Six Core DBSP / DDlog Mechanisms

#### 1. Signed Z-Set Deltas (`ZBatch<K, V>`) with Static `distinct` Elision

Every incremental collection delta is represented as a sorted batch of weighted
entries:

```text
ZBatch<K, V> = [(key: K, val: V, weight: i64)]    -- sorted by surface_order(K)
```

where `+1` represents insertion, `-1` represents retraction, and equal `(k, v)`
entries sum weights (canceling to zero and dropping out).

- **Static `distinct` elision:** Standard DBSP inserts expensive `distinct`
  operators after projections and unions to maintain set semantics. Because
  Zed enforces the **Remap Conservation Law**
  ([Section 3.1](./03-collections-and-remapping.md#31-the-remap-conservation-law)),
  every `map`, `where`, and witnessed `reindex` is statically proved injective
  (preserving weight `1` without collisions), so `zed-opt` **elides `distinct`
  entirely** across injective pipelines!
- **Single-arrangement `diff_distinct`:** At genuine many-to-one boundaries
  (`.image`, `group` projections, or recursive `fix` joins), Zed emits DBSP's
  single-arrangement `diff_distinct`, which computes exact `±1` set deltas
  using **one** shared indexed trace instead of maintaining separate positive
  and negative multisets.

#### 2. First-Class Shared `Arrangement` Nodes in ZIR

An **`Arrangement`** (a persistent sorted/indexed trace keyed by `K`) is a
first-class ZIR node rather than an operator-private hash table:

- Multiple joins, lookups, groups, and nested `fix` scopes reading the same
  collection under the same key projection share **one** physical
  `Arrangement` via CSE in `zed-opt`.
- Memory overhead scales with the number of distinct key projections, not the
  number of consuming operators.

#### 3. One-Sided Unindexed `StreamJoin` and `StreamSemijoin`

When joining a transient event stream (or a delta that does not need to be
queried by future waves) against a persistent state `Arrangement`:

- The compiler emits a one-sided **`StreamJoin`** or **`StreamSemijoin`** that
  probes the indexed right-hand `Arrangement` directly without allocating or
  maintaining an index for the left-hand stream.
- Memory stays `O(|state|)` rather than growing unboundedly with event volume.

#### 4. Linear `k`-Way Delta Joins via `AltNeu` Persistent-PAM Trees

A naive `k`-way incremental join `Δ(R1 ⋈ R2 ⋈ ... ⋈ Rk)` expands into
`2^k - 1` delta cross-terms, blowing up exponentially for multi-table queries.

Zed eliminates this blowup using **`AltNeu` dual-version persistent PAM /
B-trees** (holding `old` pre-wave and `new` post-wave snapshots with `O(1)`
structural sharing):

```text
Δ(R1 ⋈ R2 ⋈ ... ⋈ Rk) =
    (ΔR1   ⋈ R2_old ⋈ R3_old ⋈ ... ⋈ Rk_old)
  + (R1_new ⋈ ΔR2   ⋈ R3_old ⋈ ... ⋈ Rk_old)
  + ...
  + (R1_new ⋈ R2_new ⋈ ... ⋈ R_{k-1}_new ⋈ ΔRk)
```

- Exactly **`k` linear join terms** regardless of `k`.
- Switching between `R_old` and `R_new` is a pointer/root swap (`O(1)` time,
  zero table copy), keeping memory overhead proportional to `|ΔR_i| log |R_i|`.

#### 5. Explicit `z^{-k}` Delay, `Diff`, and `Integrate` Mapped to Generations

DBSP's three temporal primitives map directly onto Zed's existing generation
and retention model ([Chapter 4](./04-generations-and-recursion.md)):

| DBSP Operator | Mathematical Definition | Zed Kernel / Generation Realization |
|---|---|---|
| Delay `z^{-k}` | `(z^{-k} s)[t] = s[t - k]` (boundary `0` for `t < k`) | `gen` lookback `walk::frames[t - k]` with inferred retention window `k` |
| Differentiation `D` | `D(s)[t] = s[t] - s[t - 1]` | Wave boundary delta computation between committed snapshots |
| Integration `I` | `I(Δs)[t] = Σ_{i <= t} Δs[i]` | Persistent `Arrangement` updated wave-atomically at `#transactional` boundaries |

Because `D` and `I` are exact inverses (`I(D(s)) == s`, `D(I(Δs)) == Δs`), any
linear operator `L` (such as `map`, `where`, `reindex`) satisfies `L^Δ = L`,
and bilinear operators (such as `join`) satisfy the exact product rule
`Δ(a ⋈ b) = Δa ⋈ b_old + a_new ⋈ Δb`.

#### 6. Nested-Stream Incremental `fix` with 64-Bit Signed Counters

When a monotone recursive query (`fix`, such as graph reachability, transitive
closure, or Datalog-style rules) runs over changing input streams:

- DBSP lifts the inner `fix` into a **nested stream** `Stream(Stream(ZBatch))`
  carrying inner wave coordinates `(a, c1, ...)` bounded by explicit
  `EnterScope`/`LeaveScope` transitions, incrementally propagating both
  insertions and retractions through recursive cycles without recomputing
  unaffected graph components. Every nested `fix` **MUST** satisfy `T-Fix`
  monotonicity, carrier totality, and static convergence/ACC (or explicit
  `@fuel(n)`) obligations at compile time — runtime step caps are defensive
  resource limits, never a substitute for static monotonicity and acyclicity
  verification.
- All Z-set weights use **64-bit signed integers (`i64`)** (with explicit
  overflow checks), preventing silent 32-bit counter wraparound on dense
  high-fan-in transitive derivations.
- **Mutable transition relations (simultaneous `ΔS` and `ΔE`).** An outer wave
  may change the seeds `S` and the edge relation `E` together. With
  `P_t[c] = S_t + π(X_t[c - 1] ⋈ E_t)` and `X_t[c] = distinct(P_t[c])`, the
  runner differentiates each inner level exactly by the bilinear product rule
  `Δ(X ⋈ E) = ΔX ⋈ E_{t-1} + X_t ⋈ ΔE` (equivalently
  `ΔX ⋈ E_{t-1} + X_{t-1} ⋈ ΔE + ΔX ⋈ ΔE`): a semi-naive accumulator against
  `E_{t-1}` plus a cross term `π(X_t[c - 1] ⋈ ΔE)`. The empty-wave shortcut
  applies only when both deltas are empty, and the wave stops at the first
  `c >= depth_{t-1} - 1` whose next input delta equals the current one, which
  proves `P_t[c + 1] = P_t[c]`. Edges and traces commit together or roll back
  together. The equivalence with batch recomputation is machine-checked in
  `verify/lean/ZedVerify.lean` (`DbspBilinear`).

#### Long-Lived Multi-Output Plan Handles and Atomic Steps

**Normative.** A compiled DBSP plan may be instantiated once and stepped many
times. The handle retains every operator's state and arrangements between calls
and accepts one signed batch per input port per call (empty batches allowed).

- **Epoch staging:** several input batches may be staged into one open epoch
  before it is sealed. Unsealed batches are never evaluated or exposed, and
  staging `b1` then `b2` is equivalent to one step with `b1 + b2`.
- **Two-phase commit:** `prepare` evaluates every operator once in topological
  order against `O(1)` persistent snapshots (`AltNeu` old and new roots). `commit`
  publishes one consolidated delta per output port (empty deltas included) by
  moving staged roots, and cannot fail. Any operator failure, abort request, or
  explicit `rollback` discards all staged state and pending inputs, so the
  committed state stays bit-identical to the last commit and the call can be
  retried.
- **Shared arrangements and recursion:** a node consumed by several joins keeps
  one shared arrangement. Mutable-edge `nested_fix` (`STREAM_NESTED_FIX`) is a
  first-class plan operator, so a single atomic step can update seeds, edges,
  witnesses, and answers together. Reachability carries a payload along each
  edge so derivation witnesses keep data-level identity through cycles.
- **Runtime handles and C-ABI entrypoints (`crates/zed-rt/`):** Long-lived
  multi-output plans are instantiated as `DbspPlanHandle` values from compiled
  `CompiledDbspPlan` specs (`dbsp_plan.rs`, `dbsp_plan_exec.rs`,
  `dbsp_plan_ops.rs`, `dbsp_plan_spec.rs`) and exposed across the C-ABI in
  `abi_dbsp_plan.rs` via `zed_rt_dbsp_plan_new`, `zed_rt_dbsp_plan_stage`,
  `zed_rt_dbsp_plan_prepare`, `zed_rt_dbsp_plan_commit`,
  `zed_rt_dbsp_plan_rollback`, `zed_rt_dbsp_plan_output`, and
  `zed_rt_dbsp_plan_epoch`, alongside `zed_rt_dbsp_fix_step_reach_edges` for
  simultaneous seed-and-edge 2D bilinear `nested_fix` waves.

### Incremental Bit-Identical Canonical-Tree Float Reductions

**Normative.** Incrementalizing a floating-point `fold` (`CanonicalTree` or
`Compensated`) MUST preserve the exact bit pattern of the batch canonical
balanced binary-decomposition tree ([Section 3.4](./03-collections-and-remapping.md#34-reductions-canonical-trees-and-scans)).

- Rather than maintaining a naive running floating-point sum `acc = acc + new - old`
  (which destroys bit-identity and fails catastrophically on cancellation or
  `Inf`/`NaN` retractions!), an incremental `fold` stores an **augmented
  balanced tree** caching subtree reductions at internal nodes (or canonical
  power-of-two segment summaries).
- Inserting, updating, or retracting `Δ` entries updates only `O(Δ log n)`
  internal nodes and reconstructs the exact canonical binary-decomposition root
  — guaranteeing bit-identical floating-point output between incremental waves
  and fresh batch execution.

---

## 5.4 Hybrid Push–Pull Execution and `@memoized` Dirty-Cone Cutoff

**Normative.** Zed pairs push-driven DBSP delta propagation with pull-driven
Adapton/Salsa-style memoization under one unified fact-address model:

- **Push side (DBSP):** Bulk collection transformations (`fam`, `reindex`,
  `discard`, joins, aggregations, reactive streams) propagate `ZBatch` deltas
  forward from push ports.
- **Pull side (`@memoized`):** Fine-grained functional computations and sparse
  point lookups cache results by `FactAddress = (static_node_addr,
  dynamic_keypath)` ([Section 2.2](./02-values-and-equality.md#22-keypaths-fact-addresses-and-provenance)),
  recording fine-grained dynamic read dependencies.
- **Dirty-cone cutoff (early termination):** When an upstream input changes,
  dependent `@memoized` nodes are marked potentially dirty, then verified lazily
  on demand (or eagerly at dirty-cone boundaries). If a recomputed node yields
  `v_new == v_old` (matching structural equality / BLAKE3 fingerprint),
  propagation **cuts off immediately** — skipping recomputation of every
  downstream consumer whose inputs did not actually change.

---

## 5.5 Explicit Anti-Patterns Excluded by Design

**Rationale.** Six historical pitfalls of incremental/reactive systems are
excluded structurally in Zed:

1. **No dynamically typed runtime records:** All `ZBatch<K, V>` records are
   monomorphized statically typed ZIR structs/tuples — zero runtime field name
   hashing or boxed dynamic dictionaries.
2. **No unbounded forgotten trace growth:** Every stateful arrangement or
   window is subject to Zed's boundedness, retention window, and watermark
   reclamation rules ([Section 6.9](./06-ports-capabilities-and-units-part2.md#69-boundedness-derived-queue-sizes-and-port-overflow-policies)).
3. **No `2^k` multi-way join blowup:** Multi-way delta joins strictly use
   linear `k`-term `AltNeu` dual-version PAM snapshots.
4. **No silent 32-bit weight overflow:** Mandatory `i64` signed Z-set weights
   with overflow detection.
5. **No duplicate per-operator indexes or redundant `distinct`:** Shared ZIR
   `Arrangement` nodes plus static injectivity elision from the Remap
   Conservation Law.
6. **No incremental/batch float drift or unrecorded nondeterminism:**
   Augmented canonical-tree float accumulators guarantee bit-identical
   `incremental == batch` equivalence, and arrival/merge order is logged for
   deterministic `zedc replay`.

---

## 5.6 Incremental Engine Crate Architecture

**Note.** In the compiler architecture, incremental reactive execution spans
five crates cleanly:

| Crate | Incremental Engine Responsibility |
|---|---|
| `zed-zir` | First-class `Arrangement`, `Diff`, `Integrate`, `Delay(k)`, `EnterScope`, `LeaveScope`, `StreamJoin`, `StreamSemijoin`, and `AltNeu` multi-way delta join nodes with scope-alignment and positive-delay cycle validation |
| `zed-opt` | Static `distinct` elision via injectivity witnesses, `Arrangement` CSE sharing, `Q -> Q^Δ` incremental circuit lifting, and builder fusion |
| `zed-verify` | Independent tiny-TCB verification of `StreamFuseCert` and `TraceOrderCert` (Naiad `Δ(C) > 0` cycle acyclicity and balanced `EnterScope`/`LeaveScope` path summaries) |
| `zed-rt` | Persistent PAM-tree `ZBatch<K, V>`, `i64` weights, long-lived multi-output `DbspPlanHandle` with two-phase `prepare`/`commit`/`rollback` (`dbsp_plan*.rs`, `abi_dbsp_plan.rs`), 2D bilinear mutable-edge `nested_fix` (`dbsp_fix_reach.rs`, `dbsp_fix_runner.rs`), augmented canonical-tree float accumulators, Naiad frontier/watermark tracker with scoped path summaries, version-pinned `StoreTxn` snapshots, and `@memoized` fact-address dirty-cone cache |
| `zed-driver` | Wave-stamped event recording, `zedc replay`, and permanent differential verification (`incremental == batch == kernel`) |

---

## Cross-References

- Keypaths and fact addresses:
  [Section 2.2](./02-values-and-equality.md#22-keypaths-fact-addresses-and-provenance)
- Remap conservation law, canonical-tree reductions, and push-pull duality:
  [Chapter 3: Collections, Remapping & Codecs](./03-collections-and-remapping.md)
- Generations, retention windows, `patch`/`splice`, and `fix`:
  [Chapter 4: Generations, Loops & Recursion](./04-generations-and-recursion.md)
- Push vs pull ports, event classes, port overflow policies, and `::batches`:
  [Chapter 6: Ports, Capabilities & Units](./06-ports-capabilities-and-units.md)
