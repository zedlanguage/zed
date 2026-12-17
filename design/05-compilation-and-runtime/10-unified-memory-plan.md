# 5.10 The Unified Memory Plan: Algebraic Allocation Elision, State-Machine Co-Specialization & Static Perceus Partial Evaluation

## 1. Grand Unifying Principle — Allocation as Residualized Demand

In a pure, acyclic-DAG functional language like Zed, **every runtime heap allocation and every runtime Perceus reference-count check exists for at most two structural reasons**:

1. **Temporal Bridging (Lifetime Exceeds Producer Step):** A value produced at step $`t_1`$ is observed at step $`t_2 \gt t_1`$ in an order, multiplicity, or random-access pattern that cannot be co-scheduled directly in SSA registers.
2. **Unresolved Dynamic Sharing (Multiplicity Unknown at Compile Time):** A materialized heap value may have more than one live consumer whose relative lifetimes or mutation order are not statically decided.

**Unifying Theorem (Residualized-Demand Principle).** *Collection/map deforestation, consumer hoisting, producer–consumer state-machine fusion, inter-procedural SROA, stack/region placement, Perceus borrow inference, static uniqueness (`rc == 1`) elision, CoW dead-path removal, unconditional in-place reuse, and zero-RC static deallocation are not disparate compiler passes — they are all projections of one single compile-time **Unified Memory Plan (UMP)** solving the joint binding-time, data-dependency, algebraic-key-order, and ownership-cardinality problem via partial evaluation.*

Every SSA value $`v`$ in ZIR is assigned a certified memory plan triple:

```text
MemoryPlan(v) = (Materialization(v), Ownership(v), Algebra(v))
```

where the compiler drives every value as far **downward** in cost as it can **formally certify** in `zed-verify` (fail-closed to general dynamic Perceus on any unproven edge):

```text
  Cost Tier  Materialization(v)          Ownership(v)       Runtime Cost (Heap / RC)
  ---------  --------------------------  -----------------  --------------------------------
  Tier 0     Elided::FusedStream         None (vanished)    0 B heap, 0 B stack, 0 RC ops
  Tier 1     Elided::Scalarized (SROA)   None (registers)   0 B heap, 0 B stack, 0 RC ops
  Tier 2     Placed::StackLocal          Unique (scoped)    0 B heap, 0 RC header, 0 free()
  Tier 3     Placed::RegionArena(r)      RegionScoped(r)    bump alloc, O(1) bulk drop, 0 RC
  Tier 4a    Placed::Heap                Borrowed           existing heap, 0 Dup, 0 Drop
  Tier 4b    Placed::Heap                Unique (rc == 1)   0 rc-checks, 0 CoW, static free
  Tier 4c    Placed::Heap                KnownShared(>= 2)  bare rc -= 1 (0 free branch)
  Tier 4d    Placed::Heap                Dynamic (rc >= 1)  standard Perceus RC / CoW
```

---

## 2. Ground-Truth Audit of Prior Implementation Gaps

Before unification, `zedc` suffered two systemic architectural disconnects:

1. **Perceus Static Uniqueness Was Computed, Verified — Then Ignored by Codegen:**
   - `zed-zir` (`AliasClass::Unique`), `zed-opt::reuse` (`static_unique_reuses`), and `zed-verify::find_multi_use_unique_values` computed and checked uniqueness facts, **yet `crates/zed-codegen/src/` never read `AliasClass::Unique`**.
   - `zed-stage` (`S0` PE) executed strictly *before* `zed-zir::plan_rc`, so `S0` never partially evaluated Perceus checks (`rc == 1`, `TryReuse`, `DismantleTake`, `DropResidual`, `Drop`).
   - `rc_borrow.rs` computed a single **monomorphic** `Borrowed | Owned` signature per function, forcing shared-caller defensive `rc == 1` + CoW slow paths even on hot loops calling with freshly allocated `rc == 1` values.
2. **Cross-Function Fusion (`cross_fn_fuse/`) Recognized Maps Only to Inline — Then Bailed Out:**
   - `cross_fn_fuse/role_scan.rs` recognized `MapMake`/`MapSet`/`MapKeys`/`MapValues`/`MapGet`, but `hoist.rs` and `hoist_consumer.rs` **only fused `ArrayPush` streams into counted `0..mid.len` `ArrayGet` loops**.
   - Producer `A() -> Map(K, V)` piped into Consumer `B(m)` still materialized the entire intermediate hash map, allocated buckets, inserted every entry, iterated keys/values or probed `m[q]`, and immediately freed the map.

---

## 3. Axis I — Algebraic Allocation Elision & State-Machine Co-Specialization

Given an intermediate collection/aggregate $`m`$ produced by region/function $`A`$ and exclusively consumed (non-escaping) by region/function $`B`$ (or multi-consumer fan-out $`B_1, \dots, B_k`$):

### 3.1 Algebraic Soundness Laws for Maps (`K -> V`) and Sets (`Set(T)`)

Unlike `ArrayPush` (which appends in strict index order without overwriting prior elements), `MapSet(m, k, v)` can **overwrite** an earlier binding for the same key $`k`$, and `SetInsert(s, x)` **deduplicates** equal elements. Eliding $`m`$ **MUST** preserve exact last-write-wins / deduplicated semantics under one of four independently checkable algebraic laws:

| Law ID | Precondition Checked by `zed-verify::MapFuseCert` | Fused Zero-Allocation Code |
|---|---|---|
| **M1 — Injective / Distinct Keys** | Producer $`A`$ proves all emitted keys $`k_0, k_1, \dots`$ are pairwise distinct (monotone counter $`k = a \cdot i + b`$ with $`a \neq 0`$, distinct literal tags/atoms, or `zed-domains` bijective/injective witness) **and** $`B`$ consumes entries in an order-independent commutative/associative fold (or emission-order matches canonical key order). | Hoist $`B`$'s per-entry body directly into every `MapSet(m, k, v)` site of $`A`$; delete `MapMake`, `MapSet`, and $`B`$'s iteration loop. **0 B heap.** |
| **M2a — Overwrite-Exact Point-Query Inversion** | $`B`$ only observes $`m`$ via point lookup(s) `m[q_1], ..., m[q_r]` (`MapGet` for small bounded $`r \le 8`$, loop-invariant query keys $`q_j`$) — **even when $`A`$ emits duplicate keys!** | Hoist scalar slot(s) `found_j = #notFound` into $`A`$; each `MapSet(m, k, v)` compiles to `if k == q_j { found_j = #some(v) }`. Preserves exact last-write-wins semantics even under arbitrary key collisions. **0 B heap.** |
| **M2b — Homomorphic Aggregation Deforestation** | $`A`$ builds an accumulation map `m[k] = (m[k] else #notFound -> z) (+) delta` and $`B`$ reduces all values via a homomorphism $`h`$ satisfying $`h(a \oplus b) = h(a) \otimes h(b)`$ and $`h(z) = e_\otimes`$ (e.g., sum of counts, total weighted sum, max over monotone positive updates). | Replace map update + final fold with direct scalar reduction `acc = acc (x) h(delta)` inside $`A`$. **0 B heap.** |
| **M2c — Map-to-Map Pipeline Fusion** | $`A`$ produces $`m`$, $`B`$ applies key-preserving or filtering per-entry transform (`mapValues`, `where`, `revalue`, or injective `rekey`) yielding $`m_2`$ consumed by $`C`$. | Fuse $`B`$ into $`A`$'s emission sites (and recursively apply M1/M2a/M2b/M3 to $`m_2 \to C`$); intermediate $`m`$ vanishes completely. |
| **M3 — Idempotent Set Elision** | $`A`$ produces `Set(T)` via `SetInsert(s, x)` and $`B`$ folds with a **commutative, associative, idempotent** operator (`max`, `min`, boolean OR, boolean AND, `.any`, `.all`, `.contains(q)`), OR $`A`$ proves distinct elements. | Hoist $`B`$ directly into `SetInsert(s, x)`; duplicates are algebraically invisible. **0 B heap.** |

### 3.2 Producer–Consumer State-Machine Product & Co-Specialization (`M4`)

When $`A`$ has multiple yield points (branches, nested loops, mutually tail-recursive SCCs from `contify_scc`) and $`B`$ has its own stateful automaton (e.g., zip, merge-join, sliding window, early-exit search `find`/`takeWhile`, lexer→parser, protocol framer→handler):

1. Represent $`A`$ as a bounded-state **push automaton** $`(S_A, \text{init}_A, \text{step}_A : S_A \to \text{Yield}(e, S_A') \mid \text{Done}(r_A))`$ and $`B`$ as a **consume automaton** $`(S_B, \text{init}_B, \text{feed}_B : (S_B, e) \to \text{Continue}(S_B') \mid \text{EarlyStop}(r_B), \text{finish}_B : S_B \to r_B)`$.
2. Form the **co-specialized product state machine** over $`S_A \times S_B`$ inside a single flat `Theta` loop:
   - Every `Yield(e, s_a')` transition in $`A`$ invokes `feed_B(s_b, e)` inline in registers.
   - An `EarlyStop(r_B)` transition in $`B`$ immediately terminates the fused `Theta` loop (eliminating wasted producer iterations as well as the entire buffer!).
   - When $`B`$ is pure and terminates early on `EarlyStop`, $`A`$ **MUST** be pure (no external ports, no `@fuel` drift, no observable failure atoms skipped unless statically proven unreachable).

### 3.3 Inter-Procedural SROA, Stack-Local & Region-Arena Placement

Values that cannot vanish by stream/state-machine fusion descend to the tightest provable non-heap placement:

1. **Inter-Procedural SROA (`Elided::Scalarized`):** Records, tuples, closures, and fixed-key small maps whose field/key set is statically known across direct call boundaries are exploded into unboxed scalar parameters/returns (eliminating heap wrappers and `RecordGet`/`TupleGet` loads).
2. **Generalized Stack-Local (`Placed::StackLocal`):** Any non-escaping array, record, tuple, closure, or small fixed-capacity map whose lifetime is strictly enclosed within a function/loop frame (generalizing `ssa_fast_loop_stack_escape`) allocates on the stack frame with **zero RC header word, zero `malloc`/`free`, and zero Perceus ops**.
3. **Scoped Bump Region Arena (`Placed::RegionArena`):** Multi-object allocations built inside a single loop/request wave (e.g., HTTP request parsing/routing) whose entire connected component dies at wave exit allocate from a bump arena and release in $`O(1)`$ with zero per-object RC traffic.

### 3.4 Universal Multi-Carrier UMP Fusion (Laws M5 & M6)

The Residualized-Demand Principle applies uniformly across **all** Zed sequence, text, binary, and streaming carriers — not only arrays and hash maps:

| Law ID | Carrier & Precondition Checked by `zed-verify` | Fused Zero-Allocation Code |
|---|---|---|
| **M5 — Universal Multi-Carrier Stream Deforestation** | Intermediate **Lists / Arrays / Seqs** (`[T]`), **Strings / Ropes** (`Utf8String`, `::chars`, `::nfc`/`::nfd`/`::nfkc`/`::nfkd`), **Binary Buffers** (`Bytes`, `::bytes`), and **`StreamPlan` / generators / facets** produced by $`A`$ and consumed linearly (non-escaping) by $`B`$ with provable order/boundary equivalence and no observable port/fuel reorder. | Lower the producer carrier into an unboxed register-carried push cursor (`(ptr, idx, len)` or scalar char/byte/state tuple) feeding $`B`$ inline; elide intermediate rope/byte/list/facet materialization. **0 B intermediate heap.** |
| **M6 — Multi-Stage Allocation-Less Push-Automaton Codec Composition** | A $`k`$-stage pipeline $`\text{Stage}_1 \triangleright \text{Stage}_2 \triangleright \dots \triangleright \text{Stage}_k \triangleright \text{Sink}`$ (e.g. `Bytes` framer → UTF-8/UTF-16 decoder → CSV/JSON/wire tokenizer → record parser → aggregator/encoder) where every intermediate stage is a bounded-state push automaton whose emitted records/tokens are consumed linearly by the next stage. | Compose all $`k`$ automata into a single flat `Theta` state-machine product; apply **`UMP-3A` inter-procedural SROA** so every emitted structured record, tagged union, or slice span is scalarized directly into SSA registers with **0 B intermediate heap** and immediate `EarlyStop` propagation on failure atoms. |

```text
  Stage_1 (Bytes) |> Stage_2 (UTF-8) |> ... |> Stage_k (Parser) |> Sink
        |                  |                         |              |
        +---- all k stages co-specialized into one flat Theta ------+
              (UMP-3A SROA scalarizes emitted records -> 0 B heap)
```

### 3.5 Normative Max-Opt Default & Opt-Off Debug Contract

Zed's compilation and execution pipeline enforces a single, unambiguous optimization policy across every CLI command and library API:

1. **Maximum Optimization Is Always the Default:** Every user-facing entry point (`zedc run`, `zedc build`, `zedc test`, and library configs `CompileConfig::default()`, `PackageConfig::default()`, `AotConfig::default()`, `BuildConfig::new()`, `OracleConfig::default()`, `RunConfig::default()`, and `JitConfig::default()`) **MUST** default to maximum optimization: `MiddleEndLevel::Release`, `OptLevel::Speed`, `enable_proof_opts: true`, full algebraic reasoning, static verification, Perceus `rc == 1` elision, `UMP-3A` SROA, and UMP allocation elision.
2. **Opt-Off Is Strictly Explicit (Debugging & Differential Baselines Only):** UMP allocation elision, stack-local elision, and proof-driven lowering **MUST** be disabled **only** when the caller explicitly requests optimization-off mode (`--opt off`, `MiddleEndLevel::Off`, or `OptLevel::Fast` with `enable_proof_opts: false` / `!opt.enabled`).
3. **Exact Semantic Invariance Under Opt-Off:** Disabling optimization (`--opt off` / `MiddleEndLevel::Off` + `enable_proof_opts: false`) **MUST** suppress UMP allocation elision (`opt.enabled == false`, elision counters `== 0`) for step-level debugging and differential oracle baselines while producing the **exact same canonical semantic result** and `live_objects() == 0` as default maximum-optimization execution.

---

## 4. Axis II — Static Perceus Partial Evaluation & Polyvariant Ownership Specialization

For values that **must** materialize on the heap (`Placed::Heap`), the UMP compiles away as much Perceus runtime work as statically provable.

### 4.1 Static Ownership-Cardinality Lattice

Every heap-typed SSA value $`v`$ is assigned a static cardinality in the bounded lattice:

```text
           Dynamic (rc >= 1)
           /       |       \
   Unique(rc=1) Borrowed  KnownShared(rc >= 2)
           \       |       /
               Bottom (unreachable)
```

Join rules (monotone, finite height 2, guaranteed $`O(V + E)`$ convergence):
- Fresh allocation (`ArrayMake`, `MapMake`, `SetMake`, `RecordMake`, `TupleMake`, `ClosureMake`, `RopeConcat`, unique-producing prims) starts at **`Unique`**.
- `RcOp::Dup(v)` transitions both the original alias and duplicate to **`KnownShared`** (or `Dynamic` across joins) — **except** when a subsequent `Drop` kills all other aliases before a point that is proven single-owner.
- Consuming an owned `Unique` value through a linear in-place mutator (`ArrayPush`, `ArraySet`, `MapSet`, `RecordWith`, `TryReuse`) produces a **`Unique`** output with zero runtime check.
- `Gamma` joins take the lattice join (`Unique ⊔ Unique = Unique`; `Unique ⊔ KnownShared = Dynamic`).
- `Theta` loop-carried values iterate to fixed point (at most 2 iterations per slot): a loop-carried accumulator initialized from a `Unique` allocation and linearly threaded through the body with zero `Dup` remains **`Unique`** across every iteration!

### 4.2 Polyvariant Perceus Ownership Specialization (PE over Ownership Modes)

Instead of `rc_borrow.rs`'s single monomorphic signature per function:
1. For each direct call site `f(a_1, ..., a_k)` inside a hot loop or small/medium function, compute the static ownership signature $`\sigma = (\text{Card}(a_1), \dots, \text{Card}(a_k))`$.
2. If $`\sigma`$ contains at least one `Unique` or `Borrowed` argument where the base function $`f`$ conservatively assumes `Dynamic` (and $`f`$ performs at least one RC check, CoW mutation, `TryReuse`, `DismantleTake`, or `Drop` on that parameter), specialize $`f_\sigma`$ (bounded by clone budget $`K_{\text{spec\_rc}} = 4`$ per function and binary-size profitability check — specialization is accepted only when dead slow-path pruning keeps code growth within budget or shrinks the binary).
3. Inside $`f_\sigma`$, re-run the static ownership analysis with the specialized parameter cards seeded at function entry, propagating `Unique` transitively through callees and loops!

### 4.3 Post-Perceus Partial Evaluation Rules (Codegen Lowering)

Once `zed-verify::verify_memory_plan_cert` returns `Grade::Proved` for `StaticMemoryPlan`:

| Perceus / Collection Operation | Standard `Dynamic` Lowering | Certified `Unique` (`rc == 1`) Lowering | Certified `KnownShared` (`rc >= 2`) |
|---|---|---|---|
| `ArrayPush` / `ArraySet` / `MapSet` / `RecordWith` | Load `FLAT_RC_OFF`, `cmp rc, 1`, cold CoW slow block + C-ABI clone shim | **Elide `rc` load, branch, AND CoW slow block completely** — direct in-place mutation (capacity grow only when `len == cap`) | Skip `rc == 1` branch; go straight to allocate-new |
| `RcOp::TryReuse { from, target_node }` | Runtime `if rc(from) == 1 { reuse } else { dec; alloc }` | **Unconditional in-place overwrite** of `from`'s block (zero `rc` check, zero `alloc`/`free` fallback) | Direct `dec_rc(from)` + `alloc` |
| `RcOp::DismantleTake { agg, field_index }` | Runtime `if rc(agg) == 1 { move } else { inc_rc(field) }` via `rt_restitute` | **Bare field word load** (zero `rc` check, zero `inc_rc`, zero C-ABI call) | Direct load + `inc_rc(field)` |
| `RcOp::DropResidual { agg, remaining_mask }` | Runtime `if rc(agg) == 1 { drop remaining + free } else { dec_rc(agg) }` | **Unconditional drop of remaining slots + direct free** (zero `rc` branch) | Bare `rc -= 1` |
| `RcOp::Drop(v)` | Load `rc`, `rc -= 1`, `if rc == 0 { drop children + free }` | **Unconditional direct `drop_unique(v)`** (zero `rc` load/store/compare branch!) | Bare non-branching `rc -= 1` (never calls `free`!) |
| `RcOp::Dup(v)` | Load `rc`, guard overflow/atomic, `rc += 1` | Only emitted if `v` transitions out of `Unique`; **never emitted on `Borrowed`** | Non-branching `rc += 1` (when proven non-atomic & bounded) |

**`@cryptosafe` & `@fuel` Isolation Invariant (Normative).**
- Inside any `@cryptosafe` function or secret-tainted region, specialization **MUST NOT** introduce secret-dependent branches or timing variation; all `@cryptosafe` functions preserve constant-time control flow and secret zeroization on drop (`drop_unique` still invokes constant-time wipe before freeing).
- Inside `@fuel(n)`-bounded definitions, state-machine early-stop fusion **MUST NOT** alter exact step accounting.

---

## 5. Tiny-TCB Certification (`zed-verify`) & SMT Concolic Fuzzing Contract

Because an unsound uniqueness proof causes use-after-free or silent aliasing mutation, and an unsound map-fusion proof breaks duplicate-key semantics, **every UMP optimization is strictly fail-closed behind independent verification and adversarial fuzzing**:

1. **Independent Tiny-TCB Certificates in `zed-verify` (Zero Dependency on `zed-opt`/`zed-stage`/`zed-codegen`):**
   - `verify_memory_plan_cert(module, rc_plan, mem_plan) -> Result<MemoryPlanAudit, MemoryPlanCertError>`:
     - Re-verifies in $`O(V + E)`$ linear time that every value certified `Unique` has **exact linear ownership credit `1`** at every unique-consuming node, zero unguarded `Dup` prior to consumption, no shared incoming `Gamma`/`Theta` edge, and no multi-use `AliasClass::Unique` conflict.
     - Re-verifies every `StackLocal` / `RegionArena` value has zero escape paths through returns, closures, heap stores, or foreign ports.
     - On ANY failure: **fail closed** (demote to `Dynamic` / `Placed::Heap` or reject the certificate with `Grade::Rejected`).
   - `verify_map_fuse_cert(before, after, cert) -> Result<MapFuseAudit, MapFuseCertError>`:
     - Independently checks the algebraic precondition (Law M1 key injectivity, Law M2a query-key invariance, Law M2b homomorphism witness, Law M3 set idempotence, Law M4 pure state-machine transition preservation) and structural ZIR validity.
2. **Adversarial SMT Concolic Fuzzing (`libzed.fuzz_smt`) + Differential Oracle:**
   - Generate adversarial ZIR and surface Zed programs specifically hunting for:
     - **Key-collision bugs** in Map fusion (QF_LIA/QF_BV constraints solving $`f(i_1) = f(i_2)`$ with $`i_1 \neq i_2`$, overflow wrap-around at `i64::MIN`/`i64::MAX`, empty maps, `#notFound` arms),
     - **Aliasing / UAF / double-free bugs** in Static Perceus (aliasing across `Gamma` arms, `Theta` back-edges, `ElseHandle` error restitution, closures, nested tuples/records, mutual recursion, multi-caller `Unique`+`Shared` mix),
     - **State-machine early-exit bugs** (`find`/`takeWhile`/error-arm termination preserving exact observable side effects and `live_objects() == 0`).
   - Every generated program runs a **4-way differential + poisoned-heap check**:
     - `zed-kernel` (unoptimized semantic oracle) **==** Pre-UMP JIT **==** Post-UMP JIT **==** Stripped AOT ELF (`< 1 MB`, `0` compiler symbols, `live_objects() == 0`, debug-poisoned `RtHeap` asserting every `Unique`-marked header actually has runtime `rc == 1`!).
3. **Mandatory Hardware-PMU Scaling & Equivalence Gate:**
   - Every UMP pass and generated binary must satisfy $`\le O(n \log n)`$ Core-0 `ZED_BENCH_REQUIRE_PMU=1` `1x -> 8x` scaling (`<= 9.0x` preferred / `< 10.5x` hard cap / `<= 1.5x` `O(1)`), `BytesExpectation::ExpectZero` on all `Elided::FusedStream` / `Elided::Scalarized` benchmarks, fail-closed negative controls, and verified wall/instruction speedups vs. idiomatic naive C baselines.
