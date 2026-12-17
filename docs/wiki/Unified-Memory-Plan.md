# Unified Memory Plan (UMP) in Zed

Most compilers treat **reference-counting overhead elimination** and **cross-function collection or buffer deforestation** as completely unrelated subsystems. One team writes a local refcount peephole pass; another writes a fragile iterator or stream fusion pass; a third maintains escape analysis and scalar replacement; and none of them share a formal model or a certification boundary.

In **Zed**, those passes are projections of **one single compile-time partial evaluation plan** — the **Unified Memory Plan (UMP)** — operating over Zed's acyclic RVSDG IR (`ZirModule`) and explicit data-dependency graph (DDG).

- **Formal Specification:** [`design/05-compilation-and-runtime/10-unified-memory-plan.md`](https://github.com/ZedPL/zedc/blob/main/design/05-compilation-and-runtime/10-unified-memory-plan.md)
- **Companion Wiki Guides:** [Home](Home) · [Partial Evaluation](Partial-Evaluation) · [Zed Features](Zed-Features) · [Fuzzing & Concolic Testing](Fuzzing-and-Concolic-Testing) · [Bootstrapping](Bootstrapping)

---

## Executive Overview: Allocation as Residualized Demand

In a pure, acyclic-DAG language where values cannot be mutated through shared aliases, every runtime heap allocation and every runtime Perceus reference-count check exists for at most two structural reasons:

1. **Temporal Bridging:** A value produced at step $`t_1`$ is observed at step $`t_2 \gt t_1`$ in an order, multiplicity, or random-access pattern that cannot be co-scheduled directly in SSA registers.
2. **Unresolved Dynamic Sharing:** A materialized heap object may have more than one live consumer whose relative lifetimes or update order are not statically decided.

The Unified Memory Plan assigns every ZIR SSA value $`v`$ a certified triple:

```math
\text{MemoryPlan}(v) \;=\; \big(\text{Materialization}(v),\; \text{Ownership}(v),\; \text{Algebra}(v)\big)
```

and drives $`v`$ as far **downward** in runtime cost as `zed-verify` can **independently certify in $`O(V + E)`$ linear time** (failing closed to standard dynamic Perceus on any unproven edge):

| Cost Tier | `Materialization(v)` | `Ownership(v)` | Runtime Heap & RC Cost |
| --- | --- | --- | --- |
| **Tier 0** | `Elided::FusedStream` | None (vanished) | `0 B` heap, `0 B` stack, `0` RC ops |
| **Tier 1** | `Elided::Scalarized` (SROA) | None (SSA registers) | `0 B` heap, `0 B` stack, `0` RC ops |
| **Tier 2** | `Placed::StackLocal` | `Unique` (frame-scoped) | `0 B` heap, `0` RC header word, `0` `free()` |
| **Tier 3** | `Placed::RegionArena` | Region-scoped | Bump allocation, $`O(1)`$ bulk release, `0` RC |
| **Tier 4a** | `Placed::Heap` | `Borrowed` | Existing heap block, `0` `Dup`, `0` `Drop` |
| **Tier 4b** | `Placed::Heap` | `Unique` ($`\text{rc} = 1`$) | `0` `rc == 1` checks, `0` CoW fallback, direct `drop_unique` |
| **Tier 4c** | `Placed::Heap` | `KnownShared` ($`\text{rc} \ge 2`$) | Branchless `rc -= 1`, `0` free branch |
| **Tier 4d** | `Placed::Heap` | `Dynamic` ($`\text{rc} \ge 1`$) | Standard Perceus RC & CoW |

```mermaid
flowchart TD
    ZIR["ZIR RVSDG Module + Perceus ModuleRcPlan"]
    P1["Axis I: Algebraic Fusion (Laws M1-M4)"]
    P2["Axis II: Inter-Procedural SROA & Stack/Region Placement"]
    P3["Axis III: StaticCard Lattice & Polyvariant RC Specialization"]
    CERT["Tiny-TCB zed-verify BLAKE3 Certificate (Fail-Closed O(V+E))"]
    CG["Cranelift JIT / AOT + Unconditional rc==1 C-ABI Shims"]
    ZIR --> P1 --> P2 --> P3 --> CERT --> CG
```

---

## Part I — Static Partial Evaluation of Perceus Reference Counting (`UMP-1A`, `UMP-1B`, `UMP-2`)

When a value must materialize on the heap (`Placed::Heap`), standard Perceus still pays for defensive runtime checks on every linear update (`load rc; cmp rc, 1; jne cow_clone`), every reuse site (`TryReuse`), every field take (`DismantleTake`), and every `Drop` (`dec rc; jz slow_free`). **Static Perceus Partial Evaluation** eliminates those checks whenever uniqueness or sharing is statically decidable.

### 1.1 The `StaticCard` Semilattice & $`O(V + E)`$ Forward Analysis (`UMP-1A`)

`crates/zed-zir/src/memory_plan.rs` assigns every ZIR `ValueId` a value in the bounded height-2 monotone semilattice `StaticCard`:

```text
                Dynamic (rc >= 1)
               /        |        \
    Unique (rc == 1)  Borrowed  KnownShared (rc >= 2)
               \        |        /
               Scalar (unboxed / unreachable)
```

Join is commutative, associative, and idempotent (`Unique` $`\sqcup`$ `Unique` = `Unique`, `KnownShared` $`\sqcup`$ `KnownShared` = `KnownShared`, `Borrowed` $`\sqcup`$ `Borrowed` = `Borrowed`, `Scalar` is the identity element, and any mixed heap cards join to `Dynamic`).

The forward analyzer (`memory_plan_eval.rs`, `memory_plan_ops.rs`, `memory_plan_rc.rs`, `memory_plan_ctrl.rs`) walks the RVSDG in $`O(V + E)`$ time across `Prim`, `Gamma`, `Theta`, `ElseHandle`, `ParFork`, and `Apply`:

- Fresh allocations (`ArrayMake`, `MapMake`, `SetMake`, `RecordMake`, `TupleMake`, `ClosureMake`, unique-producing primitives) start at `Unique`.
- Linear mutators consuming a `Unique` container produce a `Unique` result with zero runtime refcount checks.
- `RcOp::Dup(v)` demotes `v` from `Unique` to `KnownShared` (or `Dynamic` across control joins).
- `Gamma` branches use an **$`O(\text{touched})`$ undo-log rollback** instead of cloning the full environment map per branch, guaranteeing strict $`O(V + E)`$ scaling even on deep branch trees.
- `Theta` loop-carried slots converge in at most 2 iterations per slot: a freshly allocated accumulator threaded linearly through a loop body remains `Unique` on every iteration.
- `ParFork` barriers conservatively demote cross-thread shared values (respecting `SharePlan` / `RC_ATOMIC_BIT`).

### 1.2 Post-Perceus Check Elision & Unconditional `rc == 1` Shims (`UMP-1B`, `UMP-1B-SHIMS`)

Once `zed-verify::verify_memory_plan_cert` returns `Grade::Proved`, codegen consumes `NodeElisionPlan` and `RegionElisionPlan` directly:

| Operation | `Dynamic` Lowering | Certified `Unique` ($`\text{rc} = 1`$) Lowering | Certified `KnownShared` ($`\text{rc} \ge 2`$) |
| --- | --- | --- | --- |
| Linear mutators (`ArrayPush`, `ArraySet`, `MapSet`, `MapRemove`, `SetInsert`, `SetRemove`, `RecordWith`) | Load `FLAT_RC_OFF`, `cmp rc, 1`, cold CoW clone block | **Elide RC load, branch, and CoW slow block** — direct in-place mutation | Skip `rc == 1` check; allocate fresh |
| `RcOp::Drop(v)` | Load `rc`, decrement, branch on `0` to recursive free | **Unconditional `zed_rt_drop_unique`** (zero `rc` branch) | **Branchless decrement**: `select(rc == -1, rc, rc - 1)` (never frees) |
| `RcOp::TryReuse` | Runtime `rc == 1` check + CoW alloc/free fallback | **Unconditional in-place overwrite** (`zed_jit_*_reuse_unique_owned`) | Direct `dec_rc` + allocate |
| `RcOp::DismantleTake` | Runtime `rc == 1` check + conditional `inc_rc` | **Unconditional move-out** (`zed_jit_*_take_unique_owned`) | Load + `inc_rc` |
| `RcOp::DropResidual` | Runtime `rc == 1` check on shell | **Unconditional residual slot drop + free** (`zed_jit_drop_residual_unique_owned`) | Bare `rc -= 1` |

The 6 unconditional `rc == 1` Perceus shims live in `crates/zed-codegen/src/rt_ump_fast_shims.rs` (zero Cranelift dependency so `rt_archive_src.rs` compiles them directly into `libzed_aot_rt.a`) and are declared and registered via `UmpRtSymbols` in `crates/zed-codegen/src/rt_ump_fast.rs` (mirrored in `zed/selfhost/codegen/rt_ump_fast.zed`):

- `zed_jit_tuple_reuse_unique_owned(ctx, atoms, old, ptr, len) -> Word`
- `zed_jit_record_make_reuse_unique_owned(ctx, atoms, old, ptr, len) -> Word`
- `zed_jit_atom_wrap_reuse_unique_owned(ctx, atoms, old, tag, ptr, len) -> Word`
- `zed_jit_tuple_take_unique_owned(ctx, atoms, tup, idx) -> Word`
- `zed_jit_record_take_unique_owned(ctx, atoms, rec, field_id) -> Word`
- `zed_jit_drop_residual_unique_owned(ctx, agg, remaining_mask)`

### 1.3 Polyvariant Perceus Ownership Specialization (`UMP-2`)

A helper function called from two sites — once with a freshly allocated `Unique` collection and once with a shared alias — would normally force a single monomorphic signature (`Dynamic`), paying CoW checks on the hot unique path.

`crates/zed-opt/src/rc_specialize/` solves this with **polyvariant ownership specialization** under strict code-size budgets (`DEFAULT_MAX_CLONES_PER_FUNC = 4`, `DEFAULT_MAX_CALLEE_NODES = 128`, profitability check, and self-recursive call remapping):

<pre><code>SCALE_FACTOR = 3;

<i>// One ordinary helper function — called with both Unique and aliased arrays.</i>
push_scaled(xs: [<b>int</b>], n: <b>int</b>) -&gt; [<b>int</b>] = <b>loop</b> i {
  <b>initial</b> .acc = xs;
  <b>while</b> i &lt; n;
  acc' = acc.push(i * SCALE_FACTOR);
}.acc;

<i>// Call site 1: `[]` is statically Unique -&gt; routed to certified `Unique` clone</i>
<i>// (zero `rc == 1` load, zero CoW branch inside the loop).</i>
fresh_run(n: <b>int</b>) -&gt; [<b>int</b>] = push_scaled([], n);

<i>// Call site 2: `base` is returned alongside the result -&gt; routed to safe `Dynamic` clone.</i>
shared_run(base: [<b>int</b>], n: <b>int</b>) -&gt; ([<b>int</b>], [<b>int</b>]) = (base, push_scaled(base, n));</code></pre>

Inside the specialized `Unique` clone, `plan_static_memory_with_seeds` seeds `xs` as `StaticCard::Unique`, verifies inductive invariance across recursive and loop back-edges (`verify_param_seeds_inductive`), and strips the CoW slow path completely — while `shared_run` continues to invoke the original `Dynamic` function safely.

---

## Part II — Inter-Procedural Placement Collapse (`UMP-3A`, `UMP-3B`)

Values that do not vanish through stream fusion descend down `StaticPlacement` (`crates/zed-zir/src/memory_plan.rs`):

```text
Register  -->  StackLocal { enclosing_region }  -->  RegionArena { enclosing_region }  -->  Heap
```

1. **Inter-Procedural Scalar Replacement of Aggregates (`UMP-3A`, `Elided::Scalarized`):**
   Small non-escaping structs, tuples, records, and closures whose field sets are statically fixed across direct call boundaries are flattened into unboxed scalar SSA parameters and return values (`crates/zed-opt/src/loop_record_sroa.rs`, `crates/zed-opt/src/certify_inline_sroa.rs`).

<pre><code><b>struct</b> PairStats { total: <b>int</b>, count: <b>int</b> }

<i>// Non-escaping struct threaded across a direct helper call inside a loop:</i>
<i>// Inter-procedural SROA flattens `PairStats` into two integer registers (0 B heap, 0 RC).</i>
step_stats(s: PairStats, v: <b>int</b>) -&gt; PairStats =
  PairStats(total: s.total + v, count: s.count + 1);

summarize(xs: [<b>int</b>]) -&gt; PairStats = <b>loop</b> i {
  <b>initial</b> .st = PairStats(total: 0, count: 0);
  <b>while</b> i &lt; xs.len;
  v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
  st' = step_stats(st, v);
}.st;</code></pre>

2. **Stack-Local Placement (`Placed::StackLocal`):**
   Non-escaping aggregates whose lifetime is strictly enclosed within a function or loop region allocate on the stack frame with zero RC header word, zero `malloc`/`free`, and zero Perceus operations.

3. **Scoped Zero-RC Bump Arenas (`UMP-3B`, `Placed::RegionArena`):**
   When a loop wave or request handler constructs a connected component of dynamic collections that never escapes the enclosing region, allocations route into a scoped bump arena (`RegionArena`). On region exit, the entire arena resets in $`O(1)`$ with zero per-object RC traffic — formally proved in Lean 4 (`region_arena_bulk_drop_preserves_external`) to leave all external heap objects untouched.

---

## Part III — Cross-Function Algebraic Allocation Elision (Laws M1–M4: `UMP-4`, `UMP-5`)

Unlike `ArrayPush` (which appends strictly in index order), `Map.set(k, v)` can **overwrite** an earlier binding for `k`, and `Set.insert(x)` **deduplicates** equal elements. Eliding an intermediate map, set, or producer buffer across function boundaries is sound **only** when an independently checkable algebraic law guarantees exact equivalence.

### Law M1 — Injective-Key Map Elimination (`0 B` heap)

**Precondition:** Producer $`A`$ proves all emitted keys $`k_0, k_1, \dots`$ are pairwise distinct (e.g., affine monotone counter $`k = a \cdot i + b`$ with $`a \neq 0`$ and no modular wraparound, distinct literal tags, or a `zed-domains` injectivity witness) **and** consumer $`B`$ folds entries with a commutative, associative operator (or in emission order).

**Before (clean modular producer + consumer):**

<pre><code>KEY_STRIDE = 4;
KEY_OFFSET = 1;
SCALE_FACTOR = 3;
EMPTY_TOTAL = 0;

build_indexed_scores(n: <b>int</b>) -&gt; <b>Map</b>(<b>int</b>, <b>int</b>) = <b>loop</b> i {
  <b>initial</b> .m = <b>Map</b>();
  <b>while</b> i &lt; n;
  k = i * KEY_STRIDE + KEY_OFFSET;
  m' = m.set(k, i * SCALE_FACTOR);
}.m;

sum_scores(n: <b>int</b>) -&gt; <b>int</b> {
  scores = build_indexed_scores(n);
  (scores.values &gt;&lt; (+)) <b>else</b> <b>#empty</b> -&gt; EMPTY_TOTAL
}</code></pre>

**After (certified Law M1 fusion — `0 B` map allocation):**

<pre><code>sum_scores_fused(n: <b>int</b>) -&gt; <b>int</b> = <b>loop</b> i {
  <b>initial</b> .acc = EMPTY_TOTAL;
  <b>while</b> i &lt; n;
  acc' = acc + i * SCALE_FACTOR;
}.acc;</code></pre>

### Law M2a — General-Key Point-Query / Last-Write-Wins (`0 B` heap)

**Precondition:** Consumer $`B`$ observes map $`m`$ only via bounded loop-invariant point lookups $`m[q_1], \dots, m[q_r]`$ ($`r \le 8`$) — **even when producer $`A`$ emits colliding keys!**

**Before (colliding keys `i mod BUCKET_COUNT` queried at `q`):**

<pre><code>BUCKET_COUNT = 8;
MISSING_VAL = -1;

build_latest(xs: [<b>int</b>]) -&gt; <b>Map</b>(<b>int</b>, <b>int</b>) = <b>loop</b> i {
  <b>initial</b> .m = <b>Map</b>();
  <b>while</b> i &lt; xs.len;
  v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
  m' = m.set(i <b>mod</b> BUCKET_COUNT, v);
}.m;

latest_bucket(xs: [<b>int</b>], q: <b>int</b>) -&gt; <b>int</b> {
  m = build_latest(xs);
  m[q] <b>else</b> <b>#notFound</b> -&gt; MISSING_VAL
}</code></pre>

**After (certified Law M2a fusion — exact last-write-wins in one register, `0 B` heap):**

<pre><code>latest_bucket_fused(xs: [<b>int</b>], q: <b>int</b>) -&gt; <b>int</b> = <b>loop</b> i {
  <b>initial</b> .found = MISSING_VAL;
  <b>while</b> i &lt; xs.len;
  v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
  found' = <b>if</b> i <b>mod</b> BUCKET_COUNT == q <b>then</b> v <b>else</b> found;
}.found;</code></pre>

### Laws M2b & M2c — Homomorphic Map-Reduce & Key-Preserving Pipeline Fusion

- **Law M2b (Homomorphic Aggregation Deforestation):** When producer $`A`$ accumulates `m[k] = (m[k] else #notFound -> z) ⊕ delta` and consumer $`B`$ reduces all values via a homomorphism $`h`$ satisfying $`h(a \oplus b) = h(a) \otimes h(b)`$ and $`h(z) = e_\otimes`$, the entire map collapses to direct scalar accumulation `acc = acc ⊗ h(delta)` (`0 B` heap).
- **Law M2c (Key-Preserving Pipeline Fusion):** When consumer $`B`$ applies key-preserving transforms (`.where`, value mapping, or injective rekeying) between producer $`A`$ and downstream consumer $`C`$, intermediate maps vanish into a single fused pass:

<pre><code>BUCKET_COUNT = 8;
EMPTY_TOTAL = 0;
MIN_WEIGHT = 10;

build_histogram(xs: [<b>int</b>]) -&gt; <b>Map</b>(<b>int</b>, <b>int</b>) = <b>loop</b> i {
  <b>initial</b> .m = <b>Map</b>();
  <b>while</b> i &lt; xs.len;
  v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
  k = v <b>mod</b> BUCKET_COUNT;
  prev = m[k] <b>else</b> <b>#notFound</b> -&gt; EMPTY_TOTAL;
  m' = m.set(k, prev + v);
}.m;

total_heavy_buckets(xs: [<b>int</b>]) -&gt; <b>int</b> {
  h = build_histogram(xs);
  (h.values.where(v -&gt; v &gt;= MIN_WEIGHT) &gt;&lt; (+)) <b>else</b> <b>#empty</b> -&gt; EMPTY_TOTAL
}</code></pre>

### Law M3 — Set Idempotent-Monoid Reduction (`0 B` heap)

**Precondition:** Producer $`A`$ builds `Set(T)` via `SetInsert` and consumer $`B`$ folds with a **commutative, associative, idempotent** operator $`(\oplus, e)`$ (`min`, `max`, `|`, `&`, `||`, `&&`, `.any`, `.all`, `.contains(q)`). Because $`x \oplus x = x`$, duplicate insertions are algebraically invisible.

**Before:**

<pre><code>BUCKET_COUNT = 8;
EMPTY_TOTAL = 0;

collect_buckets(xs: [<b>int</b>]) -&gt; <b>Set</b>(<b>int</b>) = <b>loop</b> i {
  <b>initial</b> .s = <b>Set</b>();
  <b>while</b> i &lt; xs.len;
  v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
  s' = s.insert(v <b>mod</b> BUCKET_COUNT);
}.s;

max_bucket(xs: [<b>int</b>]) -&gt; <b>int</b> {
  s = collect_buckets(xs);
  (s &gt;&lt; ((a, b) -&gt; <b>if</b> a &gt; b <b>then</b> a <b>else</b> b)) <b>else</b> <b>#empty</b> -&gt; EMPTY_TOTAL
}</code></pre>

**After (certified Law M3 fusion — `0 B` set allocation):**

<pre><code>max_bucket_fused(xs: [<b>int</b>]) -&gt; <b>int</b> = <b>loop</b> i {
  <b>initial</b> .best = EMPTY_TOTAL;
  <b>while</b> i &lt; xs.len;
  v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
  b = v <b>mod</b> BUCKET_COUNT;
  best' = <b>if</b> b &gt; best <b>then</b> b <b>else</b> best;
}.best;</code></pre>

### Law M4 — Cross-Function State-Machine Product Fusion (`0 B` buffer + Early Exit)

**Precondition:** Pure producer $`A`$ is a bounded-state push automaton $`(S_A, \text{init}_A, \text{step}_A)`$ and consumer $`B`$ is a consume automaton $`(S_B, \text{init}_B, \text{feed}_B, \text{finish}_B)`$ that may emit `EarlyStop(r)`. Co-specializing their product $`S_A \times S_B`$ into a single flat `Theta` loop eliminates the intermediate buffer **and** stops the producer immediately on `EarlyStop`.

**Before (modular generator feeding an early-exit search):**

<pre><code>SCALE_FACTOR = 3;
KEY_OFFSET = 1;
MISSING_VAL = -1;

gen_candidates(n: <b>int</b>) -&gt; [<b>int</b>] = <b>loop</b> i {
  <b>initial</b> .out = [];
  <b>while</b> i &lt; n;
  out' = out.push(i * SCALE_FACTOR + KEY_OFFSET);
}.out;

first_over(xs: [<b>int</b>], limit: <b>int</b>) -&gt; <b>int</b> = <b>loop</b> i {
  <b>initial</b> .found = MISSING_VAL;
  <b>while</b> i &lt; xs.len &amp;&amp; found == MISSING_VAL;
  v = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;
  found' = <b>if</b> v &gt; limit <b>then</b> v <b>else</b> found;
}.found;

find_first_candidate(n: <b>int</b>, limit: <b>int</b>) -&gt; <b>int</b> = first_over(gen_candidates(n), limit);</code></pre>

**After (certified Law M4 product `Theta` — `0 B` buffer, terminates on first hit):**

<pre><code>find_first_candidate_fused(n: <b>int</b>, limit: <b>int</b>) -&gt; <b>int</b> = <b>loop</b> i {
  <b>initial</b> .found = MISSING_VAL;
  <b>while</b> i &lt; n &amp;&amp; found == MISSING_VAL;
  cand = i * SCALE_FACTOR + KEY_OFFSET;
  found' = <b>if</b> cand &gt; limit <b>then</b> cand <b>else</b> found;
}.found;</code></pre>

### Why Modular Zed Beats Idiomatic C Without Manual Memory Management

In C, separating `build_indexed_scores` from `sum_scores` or `gen_candidates` from `first_over` forces heap allocation (`malloc`/hash-table buckets or a temporary array) unless the programmer manually fuses both functions into a single monolithic loop. Under the UMP, authors keep clean, composable, independently testable functions while the compiler certifies and lowers the cross-function boundary into register-only loops (`0 B` heap) or unconditional `rc == 1` in-place reuse.

---

## Part IV — Zero-Trust Certification, Formal Proofs, Poisoned-Heap Oracle & SMT Fuzzing (`UMP-6A/B/C`)

An unsound uniqueness claim causes use-after-free or silent aliased mutation; an unsound map-fusion claim silently drops or double-counts colliding keys. Every UMP transformation is therefore **strictly fail-closed** behind four independent defense layers:

### 4.1 Tiny-TCB Layer-1 Verifiers (`zed-verify` + Selfhost Mirrors)

`zed-verify` has **zero dependency** on `zed-opt`, `zed-stage`, or `zed-codegen`. It independently re-verifies framed BLAKE3 certificates (`MEMORY_PLAN_HASH_TAG = "zed.zir.memory_plan.v1"`) in $`O(V + E)`$ linear time and returns `Grade::Proved` only when every invariant holds:

- `crates/zed-verify/src/memory_plan_check.rs` (`build_memory_plan_cert`, `verify_memory_plan_cert`) — mirrored in `zed/selfhost/verify/memory_plan_check.zed`. Re-checks linear ownership credit `1`, absence of unguarded `Dup` prior to unique consumption, `Gamma`/`Theta` join soundness, and non-escaping `StackLocal`/`RegionArena` bounds.
- `crates/zed-verify/src/rc_spec_check.rs` & `crates/zed-verify/src/rc_spec_iso.rs` (`build_rc_spec_cert`, `verify_rc_spec_cert`) — mirrored in `zed/selfhost/verify/rc_spec_check.zed`. Verifies structural clone isomorphism, call-site ownership seeding, and inductive invariance of every `UMP-2` clone.
- `zed/selfhost/verify/sroa_check.zed` & `sroa_check_codec.zed` — verifies inter-procedural SROA field flattening certificates.

### 4.2 40 Machine-Checked UMP Theorems in Lean 4 (`422` Total Kernel Theorems)

`verify/lean/ZedVerify.lean` (`Lean 4.36.0`, `--trust=0`, `422` theorems, `422` `#print axioms` guards, `0` `sorry`/`admit`, gated by `xtask check-lean-gate`) includes **40 dedicated UMP theorems** across two namespaces:

- **`ZedVerify.UnifiedMemoryPlan` (25 theorems):** `StaticCard` semilattice laws (`join_comm`, `join_assoc`, `join_idem`), non-forgery (`unique_not_forged_from_dynamic`, `unique_not_forged_from_knownShared`, `borrowed_forbids_mutation`), elision soundness (`unique_cow_elision_eq`, `unique_drop_elision_eq`, `unique_reuse_elision_eq`, `knownShared_drop_preserves_live`), polyvariant specialization (`polyvariant_spec_preserves_eval`), Law M1 (`map_distinct_keys_stream_fold_eq`), Law M2a (`map_last_write_wins_query_eq`), Law M3 (`set_idempotent_fold_eq`), and `RegionArena` bulk-drop isolation (`region_arena_bulk_drop_preserves_external`).
- **`ZedVerify.UnifiedMemoryPlanPart2` (15 theorems):** Law M2b homomorphic aggregation (`map_homomorphic_agg_eq`), Law M2c key-preserving pipeline fusion (`map_to_map_pipeline_eq`), Law M4 state-machine product fusion (`state_machine_product_fusion_eq`), inter-procedural SROA flattening (`interproc_sroa_field_flatten_eq`), and poisoned-heap oracle soundness (`poison_oracle_accepts_unique`, `poison_oracle_rejects_aliased`).

### 4.3 Poisoned-Heap `rc == 1` Runtime Oracle (`ZED_RT_ASSERT_UNIQUE=1`)

In `crates/zed-rt/src/heap_unique_drop.rs`, enabling `ZED_RT_ASSERT_UNIQUE=1` (or `RtHeap::set_assert_unique_poison(true)`) activates a runtime uniqueness oracle on every elided site (`zed_rt_drop_unique`, `zed_rt_assert_unique`, and all 6 `UMP-1B-SHIMS`). Every supposedly `Unique` object is dynamically checked for `rc == 1 && !atomic`: any aliased (`rc >= 2`) or atomically promoted (`RC_ATOMIC_BIT`) header deterministically increments `unique_poison_trips()` (`zed_rt_unique_poison_trips`) and rejects the operation instead of silently corrupting memory.

### 4.4 Adversarial SMT Concolic + Differential + Forgery Fuzzing (`UMP-6A`)

`crates/zed-opt/tests/ump_adversarial_fuzz.rs` and the pure-Zed mirror `zed/selfhost/tests/ump_smt_fuzz_test.zed` (plus Core-0 PMU scaling benches `ump_smt_fuzz_pmu_bench.zed` and `ump_smt_fuzz_pmu_neg_bench.zed`) stress the UMP continuously:

- **2-Adic `QF_BV` / `QF_LIA` Key-Collision Witnesses:** Synthesizes modular wraparound and colliding-key counterexamples ($`f(i_1) = f(i_2)`$ with $`i_1 \neq i_2`$) to verify Laws M1, M2a, and M3 never miscompile colliding keys.
- **512-Module 4-Way Differential Parity:** Compares `zed-kernel` (unoptimized semantic oracle) == Pre-UMP JIT == Post-UMP JIT == Stripped AOT ELF with `live_objects() == 0` and `unique_poison_trips() == 0`.
- **730-Forgery Certificate Fuzzing:** Mutates `StaticCard`, elision bitmasks, clone entries, and BLAKE3 digests to verify `zed-verify` rejects 100% of forged certificates fail-closed.

### 4.5 Strict Isolation Guarantees

The UMP enforces hard non-interference boundaries where elision or specialization is forbidden:

- **`@cryptosafe` (DOIT / DIT / `Zkt`):** Zero secret-dependent specialization or elision; `drop_unique` preserves constant-time secret zeroization before freeing (formally proved in `ZedVerify.MOpCryptosafe`, 8 theorems).
- **`@fuel(n)` Determinism:** State-machine early-stop fusion (Law M4) never alters exact fuel accounting.
- **`@memoized`:** Memoized values remain conservatively shared across cache boundaries.
- **Atomic `SharePlan` (`RC_ATOMIC_BIT`):** Values promoted for cross-thread sharing never receive non-atomic `Unique` elision.
- **Stack-Resident Synthetic RC Slots:** Non-escaping stack `FrameCallable` closures (`RC_FRAME_IMMORTAL = u64::MAX` in `ssa_lower_frame.rs`) and stack-resident fast-loop buffers (`STACK_UNIQ_RC = 1 << 30` in `ssa_fast_loop_stack.rs`) are explicitly excluded from heap `drop_unique` / `free` paths.

---

## Part V — Architecture & Implementation Map

| Phase | Spec Section | Rust Implementation (`ZedPL/zedc`) | Selfhost Mirror (`zed/selfhost/`) | Verifier & Lean 4 Proof | Benchmarks / Tests |
| --- | --- | --- | --- | --- | --- |
| **UMP-1A** | §4.1 | `crates/zed-zir/src/memory_plan{,_eval,_ops,_rc,_ctrl}.rs` | `zir/memory_plan.zed` | `zed-verify::memory_plan_check` (`verify/memory_plan_check.zed`), `UnifiedMemoryPlan` | `ump_memory_plan_cert_{soundness,pmu}.rs` |
| **UMP-1B / RT** | §4.3 | `crates/zed-rt/src/heap_unique_drop.rs` | Runtime C-ABI (`zed_rt_drop_unique`, `zed_rt_assert_unique`) | `UnifiedMemoryPlan` (`unique_*_elision_eq`), `UnifiedMemoryPlanPart2` (`poison_oracle_*`) | Poisoned-heap `ZED_RT_ASSERT_UNIQUE=1` suite |
| **UMP-1B-SHIMS** | §4.3 | `crates/zed-codegen/src/rt_ump_fast{,_shims}.rs`, `rt_symbols.rs`, `rt_archive_src.rs` | `codegen/rt_ump_fast.zed` | `UmpRtSymbols` + poisoned-heap oracle | `ump_fast_shims_{soundness,pmu}.rs` (Core-0 PMU, `0 B` heap) |
| **UMP-2** | §4.2 | `crates/zed-opt/src/rc_specialize/{mod,analyze,clone,profit}.rs` | `verify/rc_spec_check.zed` | `zed-verify::{rc_spec_check, rc_spec_iso}`, `polyvariant_spec_preserves_eval` | `ump_rc_specialize_{soundness,pmu,cov*}.rs` |
| **UMP-3A / 3B** | §3.3 | `crates/zed-opt/src/{loop_record_sroa,certify_inline_sroa}.rs`, `ssa_fast_loop_stack.rs`, `ssa_lower_frame.rs` | `opt/{loop_record_sroa,certify_inline_sroa}.zed`, `verify/sroa_check*.zed` | `interproc_sroa_field_flatten_eq`, `region_arena_bulk_drop_preserves_external` | SROA & stack-escape soundness/PMU tests |
| **UMP-4 / 5** | §3.1–§3.2 | `crates/zed-opt/src/cross_fn_fuse/{role_scan,hoist*,lower,simplify}.rs` | `opt/fuse/guards_region.zed`, `opt/hoist/region.zed` | `UnifiedMemoryPlan` (M1/M2a/M3), `UnifiedMemoryPlanPart2` (M2b/M2c/M4) | Cross-function fusion & state-machine product suites |
| **UMP-6A/B/C** | §5 | `crates/zed-opt/tests/ump_adversarial_fuzz.rs`, `verify/lean/ZedVerify.lean` | `tests/ump_smt_fuzz_{test,pmu_bench,pmu_neg_bench}.zed` | 40 UMP Lean 4 theorems (`422` total, `--trust=0`) + 512-mod diff + 730 forgeries | Core-0 `ZED_BENCH_REQUIRE_PMU=1` gate |
| **UMP-7** | §5.3 | End-to-end AOT & JIT verification (`ZedPL/zed-benchmarks`) | Pure-Zed benchmark drivers | 4-way differential parity + `BytesExpectation::ExpectZero` | 14 C11-baseline benchmarks in [`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks) |
