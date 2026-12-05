# 5.5 Runtime System, Parallelism, Memoization, Incremental Waves, and Robustness

This chapter specifies the **minimal standalone Zed runtime** (`zed-rt`), its **6 compiler-chosen execution strategies**, **deterministic placement and cost models**, **memoization and arena taxonomy**, **incremental DBSP/Adapton execution and live program edits**, and **declarative fault tolerance and robustness primitives**.

---

## 1. Standalone Minimal Runtime ABI (`zed-rt`)

**Normative:** `zed-rt` is a standalone execution crate (isolated in Layer 4 with **zero workspace dependencies** on any compiler, type-checker, solver, kernel, or codegen crate).

### 1.1 The 16-Byte Tagged `Word` ABI

Values crossing between generated native machine code (`zed-codegen`) and unmangled `extern "C" fn zed_rt_*` runtime entrypoints use a fixed 16-byte `#[repr(C)]` `Word` (alignment 8):

```text
  offset 0                offset 8                offset 16
  ┌───────────────────────┬───────────────────────┐
  │       tag: u64        │     payload: u64      │
  └───────────────────────┴───────────────────────┘
```

| `tag` Constant | Value | `payload` Representation | RC Traffic |
|---|---|---|---|
| `tag::UNIT` | `0` | `0` | None (`UnboxedScalar`) |
| `tag::BOOL` | `1` | `0` (`false`) or `1` (`true`) | None (`UnboxedScalar`) |
| `tag::INT` | `2` | Inline signed 64-bit integer (`i64` bitcast) | None (`UnboxedScalar`) |
| `tag::F64` | `3` | IEEE 754 `f64` bits; all NaNs canonicalized to `0x7ff8_0000_0000_0000` (`CANON_NAN_BITS`) | None (`UnboxedScalar`) |
| `tag::HEAP_PTR` | `4` | Non-null pointer to single-allocation `[RcHeader \| payload]` on `RtHeap` | Exact Perceus RC |
| `tag::ATOM` | `5` | Inline bare atom ID (`u32`) for status/failure sentinels (`#divByZero`, `#ok`, …) | None (`UnboxedScalar`) |

Unboxed scalar ZIR edges (`ValueRepr::UnboxedScalar`) stay directly in native 64-bit registers (`i64`/`f64`/`i8`) inside compiled code and only pack into `Word` when crossing polymorphic or `Mixed` union boundaries.

### 1.2 Built-In Runtime Atoms (`builtin_atom`)

| ID | Constant | Zed Atom | Meaning |
|---|---|---|---|
| `1` | `DIV_BY_ZERO` | `#divByZero` | Division or modulo by zero |
| `2` | `INT_OVERFLOW` | `#intOverflow` | Fixed-width integer overflow |
| `3` | `OUT_OF_BOUNDS` | `#outOfBounds` | Sequence/array index out of bounds |
| `4` | `NOT_FOUND` | `#notFound` | Missing key or element |
| `5` | `STACK_OVERFLOW` | `#stackOverflow` | Guarded recursion/stack limit exceeded |
| `6` | `TYPE_MISMATCH` | `#typeMismatch` | Dynamic tag mismatch at foreign/ABI boundary |
| `7` | `ALLOC_FAILED` | `#allocFailed` / `#outOfMemory` | Memory budget (`MainLimits`) or OS allocation failure |
| `8` | `INVALID_UTF8` | `#invalidUtf8` | Malformed UTF-8 or non-character split boundary |
| `9` | `ARITY_MISMATCH` | `#arityMismatch` | Closure invoked with wrong argument count |
| `10` | `TIMEOUT` | `#timeout` | Wall-clock or step budget exceeded |
| `11` | `PERMISSION_DENIED` | `#permissionDenied` | Capability port invoked without grant |
| `12` | `IO_ERROR` | `#ioError` | Underlying OS or virtual port I/O error |
| `13` | `REPLAY_MISMATCH` | `#replayMismatch` | Replay execution diverged from recorded log |
| `14` | `INVALID_LIMIT` | `#invalidLimit` | Negative or malformed resource limit |
| `15` | `OK` | `#ok` | Canonical success status |

### 1.3 Core Runtime Heap Objects, Limits, and Deterministic Replay

- **Heap objects (`ObjTag`):** `BigInt` (exact arbitrary-precision integer when overflowing inline `i64`), AVL-balanced immutable UTF-8 `Rope` (`O(1)` amortized concatenation, `O(log N)` byte/char indexing and boundary-checked splitting), `Tuple`, `Array`, `Record`, `AtomPayload` (tagged union payloads), and `Closure`.
- **RC header discipline, `REFCOUNT_FRAME`, and zero-allocation intrusive `DropQueue`:**
  - Non-escaping closures allocated on the caller's stack frame carry sentinel refcount `REFCOUNT_FRAME = isize::MIN`, making `Dup`/`Drop` no-ops and `TryReuse` (`rc == 1`) false while sharing the exact heap `Closure` ABI ([ZIR and Memory §2.4.3](./01-zir-and-memory.md#243-value-hole-trmc-and-frame-callables-refcount_frame)).
  - For shared/atomic heap objects (`Shareable`), teardown decisions MUST observe the return value of the `AcqRel` atomic decrement (`fetch_sub(1, AcqRel) == 1`) — runtime code MUST NEVER pre-read `rc == 1` non-atomically before decrementing.
  - Recursive/cyclic layouts (`layoutOnCycle == true`) drain in `O(1)` stack via a **zero-allocation intrusive `DropQueue`** that reuses the dead `rc == 0` header word directly as the intrusive next-object pointer (100% OOM-safe, including Step 2 stop-release walks); acyclic layouts bypass the queue completely with zero overhead.
- **Resource accounting (`MainLimits`, `LimitTracker`, `StackGuard`):** Enforces declared memory, CPU/step, and stack limits cleanly, returning typed failure atoms or entering the stop-release protocol ([06-ffi-and-interoperability.md](./06-ffi-and-interoperability.md)).
- **Capability ports and lossless replay (`RtPortHost`, `ReplayLog`):** `StdPortHost` binds live OS capabilities (`stdio`, `fs`, `clock`, `net`, `process`); `MemoryPortHost` provides deterministic in-memory test doubles; `RecordingHost` and `ReplayHost` capture and replay every external port event losslessly in binary form.

---

## 2. Six Compiler-Chosen Execution Strategies

**Normative:** Parallelism in Zed is declarative (expressed via pure DAGs, `Fam`, `Fold`, `Scan`, and streams). The compiler chooses among **six execution strategies** statically (or via calibrated size switches) with zero user-managed locks or data races:

| # | Strategy | Target Regime | Mechanism & Key Guarantee |
|---|---|---|---|
| **1** | **Static HEFT List Schedule** | Known-size task DAGs with low runtime variance | Compiler computes an exact static worker assignment and synchronization plan; **zero runtime scheduler overhead**. |
| **2** | **Heartbeat Work-Stealing + Bounded Unfolding `k`** | Dynamic, irregular, or recursive fork-join parallelism (`Scheduler::join`) | Tasks execute inline sequentially on the local stack at zero fork cost until a per-worker **~100 µs heartbeat pulse** promotes an eligible continuation to a stealable deque entry; bounded unfolding factor `k` caps speculative task fanout and preserves the Blumofe-Leiserson `p · S_1` stack bound. |
| **3** | **Canonical-Tree Vectorization** | Dense inner loops and reductions | Maps lanes across SIMD registers (AVX2/AVX-512/NEON/SVE/RVV/SIMD128) using a canonical balanced-tree reduction order so `f64` reductions remain **bit-identical** across vector widths and core counts. |
| **4** | **GPU Segmented Flattening** | High-throughput regular and nested `Fam`/`Fold` | Multi-versioned NESL/Futhark incremental flattening choosing warp, workgroup, or multi-kernel segmented scan by runtime size ([04-codegen-and-targets.md](./04-codegen-and-targets.md)). |
| **5** | **SDF Derived-Size Stream Pipelines** | Continuous streaming stages with static/rational production-consumption ratios | Compiler derives exact deadlock-free ring-buffer sizes statically; stages communicate over lock-free SPSC rings with zero heap allocation per item. |
| **6** | **Keypath Partition** | Multi-core NUMA or `#cluster` keyed aggregations and joins | Partitions collections deterministically by keypath hash across workers/nodes so all joins and group-bys on the same key remain local. |

### 2.1 Fairness and Single-Thread Cooperative Execution

1. **Round-robin anti-starvation fairness:** Concurrent independent streams, timers, and peer channels are polled in bounded round-robin slices so a saturated hot stream cannot starve control or low-rate ports.
2. **Single-thread cooperative execution:** On single-core, `#wasm` (non-threaded), or `#mcu` targets, the runtime executes cooperatively on one thread (`SerialScheduler` + cooperative yield at port boundaries), reserving a dedicated pre-allocated stop stack so stack-overflow handling and DAG-postorder releases still operate without a second OS thread.

---

## 3. Placement, Cost Models, and Deterministic Parallel Primitives

### 3.1 Deterministic Polynomial Placement Approximation

When mapping ZIR subgraphs across cores, NUMA domains, accelerators (`#cpu` + `#gpu`), or cluster nodes, the compiler uses **strictly deterministic polynomial-time approximation algorithms** (never non-deterministic simulated annealing or exponential ILP):

| Problem Shape | Algorithm | Approximation / Complexity Guarantee |
|---|---|---|
| Heterogeneous DAG task scheduling | **HEFT** (Heterogeneous Earliest Finish Time, upward-rank priority) | `O(E · P)` polynomial time; strong practical makespan bound |
| Identical-machine independent tasks | **Graham List Scheduling** (LPT) | Guaranteed `<= (2 - 1/m)` (and `4/3 - 1/(3m)` sorted) makespan ratio |
| Linear pipeline / tree placement with communication costs | **Exact Dynamic Programming** | Globally optimal placement in `O(V · P^2)` |
| Quadratic graph partitioning with edge communication weights | **QHLP** (`Q(Q + 1)` quadratic layout approximation) | Deterministic polynomial-time placement with bounded cut ratio |

### 3.2 Two-Tier Cost Model, Cost Facets, and `@cost` Assertions

**Normative:**

1. **Tier 1 (Symbolic Complexity):** Every checked ZIR definition carries symbolic work (`f::cost`) and parallel span/depth (`f::depth`) expressions inferred from the termination/recurrence analyzer ([02-interleaved-check-pe-dag.md](./02-interleaved-check-pe-dag.md)).
2. **Tier 2 (Calibrated Multipliers):** Target profiles supply calibrated hardware instruction, cache-miss, transfer, and launch multipliers (`f::costWithMultipliers`, `f::depthWithMultipliers`). The compiler solves symbolic **cost-curve crossings** (e.g., `n_0` where GPU launch latency amortizes, or where PAM join-tree beats flat array copy) to emit automatic branch-by-size dispatchers.
3. **Compile-time `@cost` contracts:**
   - `@cost(O(e))`, `@cost(o(e))`, and `@cost(atMost(e))` verify statically that a definition's asymptotic or concrete cost satisfies the stated bound.
   - **Super-`O(n log n)` safeguard:** Any definition whose inferred work exceeds `O(n log n)` (e.g., `O(n^2)` or `O(n^3)`) is rejected unless explicitly annotated `@cost(#required, reason: "...")`—preventing accidental quadratic algorithms from slipping silently into libraries or compiler passes.
4. **Amdahl / Brent speedup accounting:** Using work `W` and span `D` on `p` cores, the compiler and profiler report Brent's exact parallel speedup envelope:
   `W / (W / p + D) <= Speedup(p) <= min(p, W / D)`.

### 3.3 `@equivalent(inputs: gen)` Verified Algorithm Switches

Authors may supply multiple implementations of the same specification (for example, a simple `O(n^2)` matrix kernel for small `n` and a blocked/Strassen or GPU kernel for large `n`) linked by `@equivalent(inputs: gen)`:
- The compiler verifies equivalence (via `zed-verify` proof or differential checking over generator `gen`) and benchmarks/models both cost curves to synthesize an automatic size-switched dispatcher.

### 3.4 PAM Augmented Balanced Trees, Inspector-Executor, and Pure Speculation

1. **PAM (Parallel Augmented Maps):** Persistent balanced binary trees augmented with associative monoidal summaries support parallel `union`, `intersect`, `diff`, `filter`, `range`, and batched `splice` in `O(m log(n/m + 1))` work and `O(log n · log m)` span.
2. **Inspector-Executor & Deterministic Reservations (BFGS):** Irregular sparse updates and parallel graph algorithms execute deterministically via **Blelloch–Fineman–Gibbons–Shun (BFGS) deterministic reservations**: conflicting parallel writers atomically reserve target indices by deterministic priority (lowest index wins), then commit winners in parallel—guaranteeing bit-identical outputs across any core count or thread schedule.
3. **Pure speculation:** The runtime may speculatively evaluate a pure branch in parallel with its condition **only if** the branch is pure (zero ports, zero `@cryptosafe` secret access), bounded by the process memory limit, and cancellable cleanly at heartbeat pulses if the branch is discarded or a stop begins.
4. **Parallel temporal short-circuit cancellation groups (`&&&` and `|||`):** A flat N-ary `ParBool` (`&&&` / `|||`) launches its `k` operand tasks under a structured scoped `CancelGroup` tracked by the Heartbeat Work-Stealing scheduler (`zed-rt/src/heartbeat.rs`), recording the task handle assigned to each operand `0..k`. All outer values shared across sibling branches are marked `Shareable` by `zed-zir/src/share.rs` (atomic `AcqRel` RC) and duplicated once per branch. The first operand in wall-clock time to reach the absorbing Boolean (`false` for `&&&`, `true` for `|||`, or a bubbling failure atom) atomically claims the winning outcome (`compare_exchange(PENDING -> WON, AcqRel)`) and sets `cancelled.store(true, Release)`. All sibling tasks (and recursively any nested `CancelGroup`s they spawned) observe cancellation at their next heartbeat/safepoint check, unwind cleanly through their normal Perceus cleanup path (`live_objects() == 0`), and join before the enclosing `ParBool` returns — guaranteeing structured concurrency, zero dangling tasks, and zero leaks. On single-core / `#wasm` / `#mcu` targets, `SerialScheduler` executes the operands cooperatively without OS threads.

### 3.5 Static Operand-Level Fork-Point Planning and Coarsened Sub-DAG Chunk Scheduling

**Normative.** Beyond data-parallel collections (`Fam`/`Fold`/`Scan`) and explicit `&&&`/`|||`, Zed automatically exploits **operand-level and sub-DAG parallelism** across any multi-operand operator (`f(a) + g(b)`), function call (`combine(x, y, z)`), constructor (`(e1, e2)`, `{ a: e1, b: e2 }`), or independent block bindings — strictly guarded by static cost proofs so tiny work units are never forked.

#### 1. Post-Fusion / Post-Vectorization Work-Quantum Admission ($\tau_{\text{fork}}$)

The static execution planner (`zed-opt` / `zed-zir`) runs **after** algebraic fusion (`R7-02a`) and loop/SLP vectorization (`simd-vec`), so cost estimates reflect actual lowered work rather than unoptimized loops. Using each subgraph's symbolic Big-O lower/upper work bounds `(W_lb, W_ub)` and span `D` (`EdgeFact.cost`, `R6-03/cost-plan`), domain-bounded size parameters (`xs::len`, `m::card`, `n::min`), and calibrated target multipliers (`TargetProfile`, `R7-00`), the planner compares each candidate concurrent operand or coarsened sub-DAG chunk $C_i$ against the target's minimum fork quantum $\tau_{\text{fork}}$ (default **`>= 30 µs`** calibrated CPU work, amortizing heartbeat promotion and synchronization overhead by `>= 100x`):

| Admission Class | Static Cost Condition | ZIR Representation & Runtime Behavior |
|---|---|---|
| **`ForkMode::Always`** | At least two independent chunks $C_i, C_j$ satisfy proved lower bound $W_{\text{lb}}(C_i) \ge \tau_{\text{fork}}$ and $W_{\text{lb}}(C_j) \ge \tau_{\text{fork}}$ | Emits unconditional ZIR fork-point (`ParFork`) or static coarsened chunk schedule (`DagSchedule`). |
| **`ForkMode::Guarded(cost_pred)`** | At least two independent chunks have super-constant Big-O work ($O(n)$, $O(n \log n)$, $O(n^2)$, …) whose runtime input sizes are dynamic | Solves the symbolic cost-curve crossing $W(C_i, \vec{n}) \ge \tau_{\text{fork}}$ at compile time and attaches an `O(1)` runtime predicate `cost_pred` (e.g. `xs::len >= 4096 && ys::len >= 4096`) to the ZIR `ParFork`. Inputs below threshold execute inline with zero fork overhead; nontrivial inputs expose parallel splitting. |
| **`ForkMode::Inline`** | Fewer than two chunks can reach $\tau_{\text{fork}}$ ($W_{\text{ub}} < \tau_{\text{fork}}$, e.g. scalar arithmetic, short loops, constant lookups) | Emits **no** fork node; executes sequentially inline with zero scheduler traffic and non-atomic Perceus RC. |

#### 2. Explicit ZIR Handoff: `ParFork` and Coarsened Static `DagSchedule`

The static planner records all admitted work-splitting options directly in Mid/Low ZIR using two structured node kinds so the runtime never has to rediscover parallelism dynamically:

1. **Structured Dynamic Fork-Join (`NodeKind::ParFork`):** Encodes `k >= 2` independent coarsened operand/sub-DAG regions (`branches: Vec<RegionId>`), per-branch `WorkQuantum` estimates, optional `ForkGuard(ValueId)`, and `JoinMode` (`All`, `CancelOnFalse`, `CancelOnTrue`). At runtime, `zed-rt`'s Heartbeat Work-Stealing scheduler (`heartbeat.rs`) decides work splitting dynamically — running sequentially inline when all workers are saturated, and promoting sibling sub-DAG chunks onto stealable deques at heartbeat pulses when cores are idle.
2. **Statically Carved Sub-DAG Chunk Schedule (`NodeKind::DagSchedule`):** When a region contains a multi-level task DAG with nontrivial parallel width (`>= 2` independent nontrivial chunks across levels, such as diamond/fork-join numerical graphs or multi-stage pipelines) and statically bounded chunk costs:
   - The planner **coarsens** fine-grained nodes bottom-up along the critical path into maximal nontrivial sub-DAG chunks (each $\ge \tau_{\text{fork}}$) so runtime dispatch granularity is bounded.
   - It computes the minimal **transitive-reduced partial-order chunk DAG** (explicit chunk-to-chunk readiness edges) annotated with deterministic static HEFT / LPT priority ranks (`§3.1`) and writes that `DagSchedule` directly into ZIR.
   - The runtime executes the pre-carved partial-order chunk DAG using zero-allocation readiness counters (`remaining_preds: AtomicU32`), releasing each chunk the instant its last predecessor finishes and reclaiming consumed chunk outputs in exact DAG postorder (`01-zir-and-memory.md §2.2–§2.3`) — either dispatching directly to HEFT-assigned worker lanes (for low-variance static DAGs) or feeding ready chunks into the heartbeat work-stealing pool.

#### 3. Certification Invariants

Every emitted `ParFork` and `DagSchedule` MUST satisfy four static invariants verified before codegen:
1. **Effect independence (`R6-00b`):** Concurrent chunks have zero unordered `writesExternal` or `readsOrderDependentExternal` conflicts (`E_CONCURRENT_EXTERNAL_EFFECT`).
2. **Order & determinism (`R5-03`):** All inter-chunk edges preserve acyclic `VersionRank` / `TraceOrderCert` order; executing with `1` worker or `N` workers yields **bit-for-bit identical** results (and 4-way differential parity against `zed-kernel`).
3. **RC & share soundness (`R3-04` / `R1-06b`):** Every value crossing an admitted `ParFork` or `DagSchedule` boundary is marked `Shareable` (`verify_share_plan` PASS) with exact Perceus balance (`verify_rc_balance` PASS, `live_objects() == 0`).
4. **`@cryptosafe` safety:** Secret-dependent runtime values may never enter a `ForkGuard` predicate (preventing secret-dependent fork/timing leakage).

---

## 4. Memoization, `@memoized`, and Unified Arena Taxonomy

### 4.1 `@memoized` Functions and Family Bindings

**Normative:** Both pure functions and collection family bindings may carry `@memoized`:

```zed
@memoized
fib: (n: i64[0..]) -> Int = match n {
  0 -> 0,
  1 -> 1,
  k -> fib(k - 1) + fib(k - 2),
};

table = @memoized [i in 0..N -> expensive(i)];
```

1. **Key equality and hashing:**
   - Float keys are **bit-exact** (canonical quiet NaN; distinct bit patterns never collide silently; `-0.0` and `+0.0` follow canonical key normalization).
   - Structural values cache per-cell content hashes (`O(1)` lookup and re-hash during table growth); sequence/origin-derived values rebuild stable `Seq` keys so structural identity survives incremental edits.
2. **Automatic SCC-invariant recursive parameter factoring:**
   - **Normative optimization:** When a `@memoized` recursive function (or mutually recursive SCC) threads read-only parameters unchanged across every recursive self-call in the SCC (such as an input array `xs`, a graph `g`, or a configuration record `cfg`), the compiler **automatically factors those invariant parameters out of the memoization key** into the enclosing arena frame.
   - Only the varying recursion parameters (e.g., indices `(i, j)`) enter the hash-table key—shrinking memo-key comparison and hashing from `O(|input|)` to `O(1)` while remaining 100% semantically transparent.
3. **Interning tables:** `@interned` / hash-consed structural tables deduplicate identical immutable values on construction, enabling `O(1)` pointer-equality fast paths for structural equality (`==`).
4. **Admission rules:** Only pure functions (no external port writes, no unhandled foreign release-bearing tokens) are admissible to `@memoized`. Memoized functions respect memory limits and timeouts; diagnostic logging distinguishes **precise** (semantics-preserving, replays on cache hit) from **as-observed** (diagnostic trace firing only on cache miss).

### 4.2 `@memoizationArena` Lifetime, Context Passing, and Lock-Free Growth

1. **Single free point:** Every `@memoized` cache lives inside a `@memoizationArena`, which provides add-only zero-copy sharing during its lifetime and reclaims its entire storage in a single `O(1)`/`O(chunks)` free at the arena boundary. When no explicit boundary is written, the default boundary is the run of `main`.
2. **`O(V + E)` coeffect context-record passing:** The compiler automatically synthesizes an implicit read/write arena context parameter along pure call chains reaching `@memoized` definitions in `O(V + E)` call-graph time—callers never manually thread cache handles.
3. **Lock-free CAS growing hash tables (`ConcurrentHashGrow`) & single-thread downgrade:**
   - Shared parallel arenas use lock-free compare-and-swap (CAS) growing hash tables where workers cooperate in migrating buckets on resize without global stop-the-world table locks.
   - Whenever an `O(V + E)` topological-chain analysis proves all accesses to a `@memoizationArena` occur strictly sequentially (zero concurrent fork paths), the compiler automatically **downgrades** the table to a plain non-atomic single-threaded hash table.

### 4.3 Lazy, Fused, and Memoized Family Bindings

| Binding Mode | Annotation | Storage | Re-access Cost | Best Regime |
|---|---|---|---|---|
| **Fused (Zero-Storage)** | `@fused` (default for single-consumer pipelines) | `O(1)` | Recomputed if consumed twice | Streaming pipelines, single-use transforms |
| **Memoized (Lazy On-Demand)** | `@memoized` | `O(accessed cells)` | `O(1)` after first access | Sparse DP tables, repeated random lookups |
| **Materialized (Eager Dense)** | Default when densely read multiple times | `O(n)` contiguous | `O(1)` unindexed/SIMD | Dense numeric arrays, multi-pass reductions |

### 4.4 Unified 18-Row Arena and Storage Taxonomy

| # | Arena / Region Kind | Allocation Pattern | Free Trigger | Parallel Sync |
|---|---|---|---|---|
| 1 | Static `RO-data` | Compile-time constants | Never (immortal sentinel) | Zero (read-only) |
| 2 | Ephemeral Bump Region | Linear pointer bump | Region exit (`O(1)`) | Thread-local |
| 3 | Perceus Exact-RC Slab | Power-of-two packed slab | `rc == 0` / in-place `TryReuse` | Non-atomic local; atomic/remote-free if shared |
| 4 | `@memoizationArena` | Add-only growable table + value slab | Enclosing arena boundary / `main` end | Lock-free CAS (`ConcurrentHashGrow`) or downgraded local |
| 5 | Interning / Hash-Cons Table | Deduplicated add-only slab | Enclosing arena boundary | Lock-free CAS or downgraded local |
| 6 | `@preallocated` Fixed Slab | Pre-reserved exact static size | Function / phase exit | Pre-partitioned per worker |
| 7 | Generation History Ring (`w::frames[-k..]`) | Fixed `k + 1` circular slot ring | Oldest slot overwritten on wave advance | Wave barrier |
| 8 | `@cryptosafe` Locked Slab | `mlock` + `MADV_DONTDUMP` + `MADV_WIPEONFORK` | `zed_wipe` + unlock on drop | Thread-local / explicit lock |
| 9 | `@cryptosafe` Trampoline Stack | `mincore`-verified locked stack | Full `zed_wipe` + register scrub on return | Per-thread dedicated |
| 10 | Intrusive `DropQueue` & Heartbeat Retire Queue | Zero-alloc intrusive next pointer in dead `rc == 0` word (cyclic layouts) + deferred large-drop worklist | Immediate `O(1)` stack drain (OOM-safe) + amortized ~100 µs heartbeat / budget pressure | Per-worker local |
| 11 | PAM Augmented Join-Tree Slab | Persistent balanced tree nodes | Exact RC on unshared nodes | Atomic/deferred RC across parallel join |
| 12 | SDF Stream Ring Buffer | Statically derived power-of-two FIFO | Pipeline shutdown | Lock-free SPSC head/tail atomics |
| 13 | DBSP Weighted Delta Table | Signed-multiplicity Z-set map | Wave commit / compaction | Partitioned per keypath |
| 14 | Adapton / BSalaC Fact Cache | Content-addressed `FactAddress` memo store | Unreferenced fact eviction / wave GC | Per-partition / lock-free CAS |
| 15 | C-Export Contiguous Result Arena (`--c-library`) | Single `malloc()` block packing entire DAG | Caller calls `<prefix>_free()` once (`O(1)`) | Immutable read-only after return |
| 16 | Foreign `held(by: p, aligned: a)` Buffer | Aligned pinning slab owned by holder `p` | `handedBack()` -> Zed RC or `p` release/`dropsHeld()` | Owned by holder's thread/stop protocol |
| 17 | GPU Device Buffer Pool | Page-locked host + device VRAM slabs | Explicit transfer / kernel graph completion | Device stream fences |
| 18 | Test Leak-Tracking Heap (`zedc test`) | Instrumented `RtHeap` (`RtStats`) | Full walk + `live == 0` check at test end | Atomic counters |

---

## 5. Incremental and Reactive Execution Engine

### 5.1 Dual Incremental Paths

**Normative:** Streaming and reactive Zed programs maintain live outputs under input edits via two jointly integrated incremental engines:

1. **Algebraic DBSP Path (Collections & Relations):** Collections are represented as weighted Z-sets (`Map(K, i64)` multiplicities; see [05-streams-waves-and-dbsp.md](../03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md)).
   - Linear operators (`map`, `filter`, `union`, `groupSum`) differentiate to themselves (`O(|Δ|)`).
   - Bilinear joins differentiate via `Δ(A ⋈ B) = (ΔA ⋈ B) + (A ⋈ ΔB) + (ΔA ⋈ ΔB)` (`O(|ΔA| + |ΔB|)` indexed lookups).
   - Abelian-group aggregates (`sum`, `count`) update in **`O(1)` per delta**, nonzero-product updates in `O(1)`, and order-statistic / `min` / `max` aggregates via augmented trees in **`O(log n)` per delta**.
2. **General Adapton / BSalaC Fact-Address Path (Arbitrary Pure DAGs):**
   - Arbitrary recursive and structured computations memoize sub-results keyed by stable `FactAddress` and stable `Seq` element keys (which do not renumber surviving elements on insert/delete).
   - Handles N-shaped shared DAGs cleanly via **confluence** (each dirty node recomputes at most once in topological wave order).

### 5.2 Glitch-Free Wave Propagation and Authoritative Equivalence

1. **Dirty-cone wave evaluation:** Incoming port events commit into a discrete wave with monotonic timestamp `t`. The runtime marks the reverse-dependency dirty cone, schedules dirty nodes in topological order with CALM barriers strictly at non-monotone operators, and publishes the updated outputs atomically—guaranteeing **strict glitch freedom** (no observer ever witnesses half-updated derived state).
2. **Authoritative recompute contract:** For every input sequence `I_0, Δ_1, …, Δ_k`, the incremental fast path **must** produce a value bit-for-bit identical to running the pure program from scratch on `I_0 ⊕ Δ_1 ⊕ … ⊕ Δ_k`.

### 5.3 Live Program Edits (`Replay` vs. `Continue`), State Reuse, and `--migrate`

When a developer or operator deploys an edited version of a running reactive program:
- **`Replay` mode:** Re-runs the new program from initial state against the recorded binary `ReplayLog` to reconstruct exact state deterministically.
- **`Continue` mode (3-tier upstream-hash state reuse):** Compares α-invariant BLAKE3 hashes of every node's upstream definition cone:
  - **Tier 1 (Exact hash match):** Upstream cone and node definition unchanged -> reuse live cached state verbatim (`O(1)`).
  - **Tier 2 (Upstream unchanged, downstream changed):** Preserve upstream state and recompute only downstream derived outputs for the current wave.
  - **Tier 3 (State schema changed):** Execute an explicit atomic frame migration function supplied via **`--migrate`** at the next wave boundary (refusing silent schema truncation).
- **Exactly-once fault tolerance:** Wave lineage tracks `(wave_id, fact_addr)` and external side-effecting port writes tagged with **`#idempotent(key)`** deduplicate automatically across crash recovery and retries.

---

## 6. Robustness, Failure Combinators, and Elastic Scaling

### 6.1 Internal Edges vs. Port Edges and Per-Edge CAP

1. **Internal edges** connect pure Zed computations inside one process: they never suffer network partitions or silent node death.
2. **Port edges** (external I/O, isolated foreign libraries, cross-node `#cluster` channels) explicitly declare failure atoms (`#timeout`, `#lost`, `#ioError`, `#contractMismatch`) and allow **per-edge CAP choices** (wait for strong consistency vs. degrade to cached/local availability on partition).

### 6.2 Declarative Resilience Combinators

| Combinator | Scope | Normative Behavior |
|---|---|---|
| `@timeout(d)` | Port edges & whole process | Races **port operations only** (never corrupts pure invariants mid-execution); returns `#timeout` if the port does not answer within duration `d`, cancelling the in-flight wait cleanly. Process `@timeout` triggers the DAG-postorder stop protocol. |
| `retry(n, backoff:)` | Port operations | Retries up to `n` times on retryable failure atoms with deterministic/bounded backoff schedule (requires idempotent read or `#idempotent(key)` write). |
| `hedge(timeout:)` | Idempotent read ports | Launches a secondary duplicate read if the primary exceeds tail-latency threshold `timeout:`; returns first valid answer and cancels the loser. |
| **In-flight request coalescing** | Concurrent identical reads | Automatically collapses concurrent identical pure/read port calls into a single upstream request and fans the result out to all waiters. |
| `breaker(failures:, open:)` | Port edges | Circuit breaker transitions to open state returning `#breakerOpen` immediately after `failures:` consecutive failures, probing again after `open:` duration. |
| `rate(n, per:)` / `bound(n)` | Port edges & stages | Enforces token-bucket rate limit (`n` calls per duration) and bounded in-flight concurrency (`<= n` simultaneous operations) with explicit backpressure. |
| `peers(list, assign:)` | Cluster / multi-endpoint ports | Distributes work across explicit peer list via consistent hashing or user `assign:` key function. |

### 6.3 Elastic Scaling, Recovery Modes, and Contract Handshakes

1. **Elastic scaling (`target` / `@require`):** Changes to core count or cluster node membership take effect atomically at **wave boundaries**, re-partitioning keypath state without breaking glitch freedom.
2. **Explicit recovery (`recovery(#recompute | #snapshot | #replicate)`):**
   - `#recompute`: rebuild lost partition state from upstream lineage/inputs.
   - `#snapshot`: restore from periodic consistent wave snapshots and replay trailing delta log.
   - `#replicate`: fail over immediately to a hot standby replica.
   - **Foreign call replay safety:** Non-idempotent foreign calls are **never** silently replayed on failover; stale foreign handles/tokens from a failed node surface deterministically as `#lost`.
3. **Boundary schema handshake (`#contractMismatch`):** Every cross-process, cluster, or auto-RPC boundary exchanges content-addressed ABI/type digests on connect; incompatible versions fail cleanly with `#contractMismatch` before transferring payload bytes.

### 6.4 Semantic Facets vs. Hint Facets

| Category | Examples | Normative Rule |
|---|---|---|
| **Semantic Facets** | `@timeout`, `retry`, `breaker`, `recovery`, `#secret`, `@cryptosafe`, `@approx`, units, taint, ownership (`keeps`, `consumes`, `release`) | Part of the program's formal type and observable contract; preserved across all optimization levels and targets. |
| **Hint Facets** | `@fused`, `@memoized` (on pure total code), placement hints, `::cost`, `::plan` | Govern performance/layout only; **must never** change observable non-hint return values and obey the compile-time hint ceiling ([02-interleaved-check-pe-dag.md](./02-interleaved-check-pe-dag.md)). |
