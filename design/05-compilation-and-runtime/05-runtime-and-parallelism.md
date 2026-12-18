# 5.5 Runtime System, Parallelism, Memoization, Incremental Waves, and Robustness

This chapter specifies the **minimal standalone Zed runtime** (`zed-rt`), its **6 compiler-chosen execution strategies**, **deterministic placement and cost models**, **memoization and arena taxonomy**, **incremental DBSP/Adapton execution and live program edits**, and **declarative fault tolerance and robustness primitives**.

---

## 1. Standalone Minimal Runtime ABI (`zed-rt`) and Target-Specialized Pure-Zed Runtime

**Normative:** In the Rust bootstrap toolchain, `zed-rt` is a standalone execution crate isolated in Layer 4 with **zero workspace dependencies** on any compiler, type-checker, solver, kernel, or codegen crate. In the self-hosted architecture, Zed eliminates the traditional monolithic runtime archive entirely through **Universal Partial Evaluation over `TargetSpec`** (§1.4).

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
| `16` | `FULL` | `#full` | Bounded port buffer full under `#full` overflow policy |
| `17` | `BREAKER_OPEN` | `#breakerOpen` | Circuit breaker open (fast-failed port call) |
| `18` | `CONTRACT_MISMATCH` | `#contractMismatch` | Port resilience policy, store catalog, or RPC ABI mismatch |
| `19` | `COLLISION` | `#collision` | Transactional store write or rekey uniqueness collision |
| `20`–`35` | `IO_NOT_A_FILE` .. `IO_OTHER` | `#notAFile`, `#notADirectory`, `#denied`, `#exists`, `#busy`, `#noSpace`, `#limit`, `#tooLarge`, `#badName`, `#notExecutable`, `#refused`, `#unreachable`, `#lost`, `#deviceError`, `#unsupported`, `#other` | Canonical `IoReason` OS error atoms (`IO_NOT_FOUND` aliases ID `4`) |
| `36` | `NOT_FINITE` | `#notFinite` | Non-finite IEEE float (`NaN`/`±Inf`) passed to `int(x)` |
| `37` | `EMPTY` | `#empty` | Empty stream or queue |
| `38` | `RATE_LIMITED` | `#rateLimited` | Token-bucket rate limiter rejected call |
| `39` | `PMU_UNAVAILABLE` | `#pmuUnavailable` | Hardware PMU counter unavailable, ungranted, or invalid handle |
| `40` | `PMU_MULTIPLEXED` | `#pmuMultiplexed` | Hardware PMU counter was kernel-multiplexed (`time_running != time_enabled`) |

### 1.3 Core Runtime Heap Objects, Limits, and Deterministic Replay

- **Inline & heap value carriers (`ObjTag`):** `SmallString` / `SmallBytes` (`0..=20` inline bytes with zero heap allocation or RC traffic), `FlatI64` / `FlatF64` / `FlatMap` / `PMap` / `PVec` / `PAM` (contiguous unboxed numeric arrays and persistent maps/vectors/join-trees with `RC == 1` unique-owner in-place fast paths, `#142`), `BigInt` (exact arbitrary-precision integer when overflowing inline `i64`), AVL-balanced immutable UTF-8 `Rope` (`O(1)` amortized concatenation, `O(log N)` byte/char indexing and boundary-checked splitting), `Tuple`, `Array`, `Record`, `AtomPayload` (tagged union payloads), and `Closure`.
- **RC header discipline, `REFCOUNT_FRAME`, and zero-allocation intrusive `DropQueue`:**
  - Non-escaping closures allocated on the caller's stack frame carry sentinel refcount `REFCOUNT_FRAME = -1` (`u64::MAX`, excluded from the `RC_ATOMIC_BIT` atomic check), making `Dup`/`Drop` no-ops and `TryReuse` (`rc == 1`) false while sharing the exact heap `Closure` ABI ([ZIR and Memory §2.4.3](./01-zir-and-memory.md#243-value-hole-trmc-and-frame-callables-refcount_frame)).
  - For shared/atomic heap objects (`Shareable`), teardown decisions MUST observe the return value of the `AcqRel` atomic decrement (`fetch_sub(1, AcqRel) == 1`) — runtime code MUST NEVER pre-read `rc == 1` non-atomically before decrementing.
  - Recursive/cyclic layouts (`layoutOnCycle == true`) drain in `O(1)` stack via a **zero-allocation intrusive `DropQueue`** that reuses the dead `rc == 0` header word directly as the intrusive next-object pointer (100% OOM-safe, including Step 2 stop-release walks); acyclic layouts bypass the queue completely with zero overhead.
- **Resource accounting (`MainLimits`, `LimitTracker`, `StackGuard`):** Enforces declared memory, CPU/step, and stack limits cleanly, returning typed failure atoms or entering the stop-release protocol ([06-ffi-and-interoperability.md](./06-ffi-and-interoperability.md)).
- **Capability ports, hardware PMU registry, and lossless replay (`RtPortHost`, `PmuRegistry`, `ReplayLog`):** `StdPortHost` binds live OS capabilities (`stdio`, `fs`, `clock`, `net`, `process`); `PmuRegistry` (bounded at `MAX_OPEN_PMU_HANDLES = 64`, with deterministic `ScriptedPmuPlan` test double) manages capability-gated Linux `perf_event_open` retired-instruction handles and `RtHeap` allocation counters (`pmu_open`..`heap_live_objects`), closing all open FDs on `RtContext` drop; `MemoryPortHost` provides deterministic in-memory test doubles; `RecordingHost` and `ReplayHost` capture and replay every external port event losslessly in binary form.

### 1.4 Runtime-as-Specialized-Zed (Zero Monolithic Runtime Archive)

**Normative:** Unlike languages that link a fixed monolithic runtime archive (`libc`/`libpthread`, tracing GC, or scheduler) into every executable — or require a fractured `no_std` sub-language for WebAssembly, microcontrollers, and OS kernels — Zed's self-hosted runtime (`zed/selfhost/rt/` + `libzed.sys.arch`) is ordinary pure Zed parameterized by an **`S0` `TargetSpec` record** (`os`, `arch`, `cores`, `threads_allowed`, `freestanding`, `has_fpu`, `has_pmu`, `simd_width`, `allocator`):

1. **Universal PE Slim Runtime tree-shaking (zero-byte elimination):** When compiling with `--single-core`, `--no-threads`, or `--freestanding` (or targeting `wasm32-wasip1` / `wasm32-wasi`, embedded `#mcu`, or freestanding kernel modules), `zed-stage` folds `target.threads_allowed && target.cores > 1` to `false` at `S0`. Post-specialization interprocedural tree-shaking ([01-zir-and-memory.md §1.11](./01-zir-and-memory.md#111-post-specialization-ir-tree-shaking-zed-zirtree_shake); `crates/zed-codegen/src/tree_shake_cg.rs`, `tree_shake_with_rc`) shakes from `TreeShakeRoots::EntryAndExported` and eliminates the work-stealing deque pool, heartbeat timer threads, `pthread` / Win32 thread imports, and unused runtime domains (`BigInt`, `Map`, DBSP, PMU, sockets) down to **`0` bytes**.
2. **Automatic single-thread RC specialization:** Whenever `TargetSpec` proves `threads_allowed == false || cores == 1` (or `zed-zir::share` proves a value never crosses a parallel fork), Perceus reference counting specializes automatically from atomic (`lock xadd` / `ldaddal`) to plain non-atomic integer increments/decrements without a separate runtime build or `#ifdef` fork.
3. **Inlined hot runtime fast paths (zero `extern "C"` boundary):** Because runtime collections (`FlatVec` indexing, Perceus `rc == 1` in-place reuse checks, slab allocator fast paths, `CancelGroup` inline short-circuits) compile as ordinary ZIR alongside user code, `zed-opt` and `zed-stage` inline hot runtime paths directly into user loops while preserving the 16-byte `Word` ABI at polymorphic and `@export("c")` boundaries.
4. **Zero-tax EOP & middleware devirtualization:** Capability ports, `Schedule` retry policies, `WireGraph`/`Layer` middleware stacks, `TestClock`/`TestRandom` doubles, and `trace_enabled`/`log_level` flags are ordinary typed values. Specializing at `S0`/`I1` devirtualizes production middleware completely and compiles disabled tracing or debug logging to zero emitted instructions (not even a runtime branch).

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
2. **Inspector-Executor, Deterministic Reservations (BFGS), & Tiled Anti-Diagonal Wavefronts (`ZED_THREADS`):** Irregular sparse updates and parallel graph algorithms execute deterministically via **Blelloch–Fineman–Gibbons–Shun (BFGS) deterministic reservations**: conflicting parallel writers atomically reserve target indices by deterministic priority (lowest index wins), then commit winners in parallel. Two-dimensional DP recurrences auto-parallelize via **2D skewed & tiled anti-diagonal wavefront schedules** with `O(min(m, n))` ring-buffer retention and worker-pool concurrency bounded by `ZED_THREADS` (defaulting to available physical cores), gated on a calibrated **minimum work-unit quantum (`>= 65,536` cells)** with automatic **serial fallback** whenever `m * n < 65,536` (or on single-core / `--no-threads` targets), guaranteeing bit-identical outputs across any core count or thread schedule.
3. **Unified `CancelGroup`, per-lane cancellation tokens, and task priorities (`zed-rt/src/heartbeat.rs`):** Both temporal short-circuiting (`&&&` / `|||`) and speculative branch execution (`if` / `match`) share one structured concurrency primitive: a scoped `CancelGroup` tracking per-lane child `CancelToken`s over the Heartbeat Work-Stealing scheduler, with two strict task priorities — **`TaskPriority::Mandatory`** (normal required work) and **`TaskPriority::Speculative`** (speculative branch arms that may be discarded once the condition resolves).
   - **Temporal short-circuiting (`&&&` / `|||`):** When static cost planning admits `>= 2` nontrivial operands (`§3.5`), all outer values shared across sibling branches are marked `Shareable` by `zed-zir/src/share.rs` (atomic `AcqRel` RC) and duplicated once per branch. The first operand in wall-clock time to reach the absorbing Boolean (`false` for `&&&`, `true` for `|||`, or a bubbling failure atom) atomically claims the winning outcome (`compare_exchange(PENDING -> WON, AcqRel)`) and sets `cancelled.store(true, Release)`. All sibling tasks (and recursively any nested `CancelGroup`s they spawned) observe cancellation at their next heartbeat/safepoint check, unwind cleanly through their normal Perceus cleanup path (`live_objects() == 0`), and join before the enclosing expression returns.
   - **Idle-core speculative branching (`if` / `match`):** When static planning admits a `SpeculativeSelect` fork (`§3.5(3)`), the condition executes on the primary `Mandatory` lane while eligible nontrivial branch arm(s) are exposed as `TaskPriority::Speculative` tasks with individual child `CancelToken`s. Speculative tasks are stolen **only when spare idle cores exist** (`idle_workers() >= 1`, never preempting or delaying `Mandatory` work) and within a bounded speculative memory headroom cap (`TargetProfile::spec_mem_headroom_pct`). The instant the condition resolves, the scheduler immediately cancels every non-taken arm's `CancelToken`, **promotes** the taken arm from `Speculative` to `Mandatory` (preserving any head-start computation already completed on another core, or running it inline immediately if not yet stolen), discards any buffered failure atom or `PortTxMark` state from cancelled arms, and drains cancelled arms cleanly (`live_objects() == 0`). On single-core / `#wasm` / `#mcu` targets — or whenever all workers are already saturated (`idle_workers() == 0`) — speculative enqueue is an `O(1)` no-op and `SerialScheduler` executes strictly sequentially with zero wasted work.
4. **Effect-Oriented Programming (EOP) Concurrency & Testing Primitives (`crates/zed-rt/src/cancel_group/`):** Built directly atop `CancelGroup` / `CancelToken` without adding global mutable state or untyped exceptions:
   - **Structured cancellation hooks, delays, & N-way `race` (`eop_ops.rs`, `eop_race.rs`):** `CancelToken::on_interrupt` registers guaranteed strictly-once finalizer hooks (disarmable before firing); `delay_virtual` and `delay_monotonic` wake immediately with `#cancelled` (`DelayOutcome::Cancelled`) upon cancellation; and `race_serial`, `race_virtual`, `race_parallel`, and `race_owned_words` race N branches deterministically, cancelling all losing branches and draining Perceus RC cleanly (`live_objects() == 0`).
   - **Capability-scoped `SyncRefHandle<T>` (`sync_ref.rs`, `sync_ref_handle.rs`):** Supports `O(1)` lock-free `get_snapshot()` reads, optimistic pure CAS updates (`update_pure`/`modify_pure`) gated strictly on `!readsExternal && !writesExternal` (`UpdaterEffectContract`), and strictly serialized single-execution `FnOnce` effectful updates (`update_effect`/`modify_effect`) that never re-execute side effects under contention.
   - **Deterministic virtual `TestClock` & `TestAspectRunner` (`test_clock_rt.rs`, `test_aspect_rt.rs`):** Schedules timers in an `O(log T)` min-heap ordered strictly by `(fire_at_ms, timer_id)`, cancels timers cooperatively through attached `CancelToken`s, fails closed with `#clockHang` when consecutive idle polls stall without virtual time progress, and composes deterministic `timeout`, `repeat`, and SplitMix64 `seeded` test aspects.
   - **Durable WAL journaling & `libzed.sys.eop` workflows:** Persistent transactional journaling lives in `crates/zed-rt/src/persist_store/` (`PersistStore`, `PersistTxn`, `MemoryJournal`/`FileJournal`), while pure-Zed EOP workflow combinators (`libzed.sys.eop`) provide `Schedule`, `WorkflowThunk`/`AttemptThunk`/`EffectContract`/`WorkflowRun`, `RateLimiter`/`Bulkhead`/`CircuitBreaker`, `SingleflightCache`, `WireGraph`/`BoundConfig`, and `TestClock`/`TestRandom`/`TestAspect` directly atop `@idempotentWrite` (`E_EOP_NON_IDEMPOTENT_COMBINATOR`).

### 3.5 Static Operand-Level Fork-Point Planning, Speculative Branching, and Coarsened Sub-DAG Chunk Scheduling

**Normative.** Parallelism in Zed obeys one unified **Permission vs. Obligation** principle: language constructs (`&&&`/`|||`, multi-operand operators `f(a) + g(b)`, multi-argument function calls `combine(f(x), g(y), h(z))`, constructors `(e1, e2)`/`{ a: e1, b: e2 }`, independent block bindings, and pure `if`/`match` branches) **authorize** concurrent or speculative execution where semantically safe, while **two layered cost/capacity checks** — static work-quantum planning (`zed-opt` / `zed-zir`) and runtime idle-core heartbeat admission (`zed-rt`) — ensure tiny work units are never forked and speculative work never steals cycles from mandatory work.

#### 1. Post-Fusion / Post-Vectorization Work-Quantum Admission ($`\tau_{\text{fork}}`$)

The static execution planner (`zed-opt` / `zed-zir`) runs **after** algebraic fusion and loop/SLP vectorization (`simd-vec`), so cost estimates reflect actual lowered work rather than unoptimized loops. Using each subgraph's symbolic Big-O lower/upper work bounds `(W_lb, W_ub)` and span `D` (`EdgeFact.cost`), domain-bounded size parameters (`xs::len`, `m::card`, `n::min`), and calibrated target multipliers (`TargetProfile`), the planner compares each candidate concurrent operand, call argument, branch arm, or coarsened sub-DAG chunk $`C_i`$ against the target's minimum fork quantum $`\tau_{\text{fork}}`$ (default **`>= 30 µs`** calibrated CPU work, amortizing heartbeat promotion and synchronization overhead by `>= 100x`):

| Admission Class | Static Cost Condition | ZIR Representation & Runtime Behavior |
|---|---|---|
| **`ForkMode::Always`** | At least two independent chunks $`C_i, C_j`$ satisfy proved lower bound $`W_{\text{lb}}(C_i) \ge \tau_{\text{fork}}`$ and $`W_{\text{lb}}(C_j) \ge \tau_{\text{fork}}`$ | Emits unconditional ZIR fork-point (`ParFork`) or static coarsened chunk schedule (`DagSchedule`). |
| **`ForkMode::Guarded(cost_pred)`** | At least two independent chunks have super-constant Big-O work ($`O(n)`$, $O(n \log n)$, $O(n^2)$, …) whose runtime input sizes are dynamic | Solves the symbolic cost-curve crossing $`W(C_i, \vec{n}) \ge \tau_{\text{fork}}`$ at compile time and attaches an `O(1)` runtime predicate `cost_pred` (e.g. `xs::len >= 4096 && ys::len >= 4096`) to the ZIR `ParFork`. Inputs below threshold execute inline with zero fork overhead; nontrivial inputs expose parallel splitting. |
| **`ForkMode::Inline`** | Fewer than two chunks can reach $`\tau_{\text{fork}}`$ ($`W_{\text{ub}} \lt \tau_{\text{fork}}`$, e.g. scalar arithmetic, short loops, constant lookups) | Emits **no** fork node or `CancelGroup`; executes sequentially inline with zero scheduler traffic and non-atomic Perceus RC. |

**Calibrated sub-quantum fork & parallel-fold fast path (`crates/zed-codegen/src/par_fork/admit.rs`, `rt_par_fold.rs`):** Compile-time fork admission (`admits_parallel` / `admit_par_node`) lowers a `ParFork` or `DagSchedule` onto the scheduler only when the work that can leave the critical lane ($`\sum_i W_{\text{ub}}(C_i) - \max_i W_{\text{ub}}(C_i)`$) meets the calibrated `min_fork_us` quantum (`MIN_TAU_FORK_US = 30` in `strategy/targets.rs`), or when any lane has super-constant work; proven-smaller forks and every fork on `SchedulerModel::SerialCooperative` targets lower inline with zero thunks, zero environment packing, and zero runtime calls. Similarly, `PrimOp::ParFold` (`zed_jit_par_fold_bigint_fallback`) evaluates its canonical binary-decomposition tree inline below the calibrated work quantum and dispatches to the heartbeat pool above it, while `SerialCooperative` targets bind `zed_jit_fold_bigint_fallback_serial` (zero scheduler/thread-pool code, bit-identical canonical-tree result).

**Cheap-first inline filtering for `&&&` / `|||`:** Because `&&&` and `|||` permit unordered evaluation without requiring threads, the planner partitions their flattened N-ary operands into **cheap** ($`W_{\text{ub}} \lt \tau_{\text{fork}}`$) and **nontrivial** ($`\ge \tau_{\text{fork}}`$ or dynamically guarded):
- Cheap operands execute inline first in ascending $`W_{\text{ub}}`$ order as a zero-overhead sequential fast filter (short-circuiting immediately before allocating any `CancelGroup` or waking any worker!).
- If `<= 1` nontrivial operand remains after cheap operands, the entire `&&&`/`|||` lowers to `ForkMode::Inline` (zero `CancelGroup`, zero atomic RC).
- Only when `>= 2` nontrivial operands remain does the planner emit `ParFork { join_mode: CancelOnFalse | CancelOnTrue }` (unconditional `Always` or size-gated `Guarded`).

#### 2. Explicit ZIR Handoff: `ParFork` and Coarsened Static `DagSchedule`

The static planner records all admitted work-splitting and speculative options directly in Mid/Low ZIR using two structured node kinds so the runtime never has to rediscover parallelism dynamically:

1. **Structured Dynamic Fork-Join & Speculative Select (`NodeKind::ParFork`):** Encodes `k >= 2` independent coarsened operand/call/branch regions (`branches: Vec<RegionId>`), per-branch `WorkQuantum` estimates, optional `ForkGuard(ValueId)`, optional `SpeculativeArmMask` (identifying which arms may speculate), and `JoinMode`:
   - `JoinMode::All`: mandatory independent operands across operators (`f(a) + g(b)`), function calls (`combine(f(x), g(y), h(z))`), constructors, or independent block bindings.
   - `JoinMode::CancelOnFalse` / `JoinMode::CancelOnTrue`: temporal short-circuit `&&&` / `|||` over nontrivial operands.
   - `JoinMode::SpeculativeSelect`: condition-plus-speculative-arms lowering for eligible `if` / bounded `match` expressions (`§3.5(3)`).
   At runtime, `zed-rt`'s Heartbeat Work-Stealing scheduler (`heartbeat.rs`) decides work splitting dynamically — running sequentially inline when workers are saturated, promoting `Mandatory` sibling chunks at heartbeat pulses when cores are free, and stealing `Speculative` branch arms strictly when spare idle cores exist.
2. **Statically Carved Sub-DAG Chunk Schedule (`NodeKind::DagSchedule`):** When a region contains a multi-level task DAG with nontrivial parallel width (`>= 2` independent nontrivial chunks across levels, such as diamond/fork-join numerical graphs or multi-stage pipelines) and statically bounded chunk costs:
   - The planner **coarsens** fine-grained nodes bottom-up along the critical path into maximal nontrivial sub-DAG chunks (each $`\ge \tau_{\text{fork}}`$) so runtime dispatch granularity is bounded.
   - It computes the minimal **transitive-reduced partial-order chunk DAG** (explicit chunk-to-chunk readiness edges) annotated with deterministic static HEFT / LPT priority ranks (`§3.1`) and writes that `DagSchedule` directly into ZIR.
   - The runtime executes the pre-carved partial-order chunk DAG using zero-allocation readiness counters (`remaining_preds: AtomicU32`), releasing each chunk the instant its last predecessor finishes and reclaiming consumed chunk outputs in exact DAG postorder (`01-zir-and-memory.md §2.2–§2.3`) — either dispatching directly to HEFT-assigned worker lanes (for low-variance static DAGs) or feeding ready chunks into the heartbeat work-stealing pool.

#### 3. Four-Condition Admission Policy for Speculative `if` / `match` (`JoinMode::SpeculativeSelect`)

The static planner may lower an `if (cond) { then_arm } else { else_arm }` (or bounded `k`-arm `match`, `k <= TargetProfile::max_spec_arms`, default `2`) into `ParFork { join_mode: SpeculativeSelect }` **if and only if ALL FOUR conditions hold** (otherwise it stays an ordinary sequential `Gamma` with zero overhead):

1. **Strict Effect, Security, and Guard-Independent Trap Safety (Compile-Time, Fail-Closed):**
   - Every speculated arm $`B_i`$ has **zero `writesExternal`** and **zero `readsOrderDependentExternal`** anywhere in its unforced backward demand cone (`DemandCone(B_i)`). Any `orderIndependentRead` in $`B_i`$ that touches replay logging runs under a speculative `PortTxMark` that commits only if $`B_i`$ is taken and rolls back silently if cancelled.
   - Neither `cond` nor any speculated arm sits inside `@cryptosafe` or touches `#secret` values (preventing speculative timing/cache side channels).
   - **Guard-independent trap freedom:** Every unchecked trap-elision, bounds-check-elision, or niche-unboxing assumption inside speculated arm $`B_i`$ MUST hold unconditionally *without* relying on narrowing facts implied by `cond` (e.g. `if (x != 0) { heavy(10 / x) }` MUST retain a safe failure-atom zero-check in the speculative clone so speculating with `x == 0` can never hardware-trap!).
   - **Non-taken failure suppression:** Any failure atom (`#divByZero`, `#outOfBounds`, `#stackOverflow`, etc.) or speculative memory-cap abort produced inside a speculated arm is **buffered**, NEVER bubbled until `cond` confirms that arm is taken. If `cond` selects another arm (or `cond` itself fails), all buffered failures and RC allocations from non-taken arms are silently discarded (`live_objects() == 0`).
2. **Nontrivial Condition Work:** The condition satisfies $`W_{\text{lb}}(\text{cond}) \ge \tau_{\text{spec\_cond}}`$ (`Always`) or has dynamic Big-O work solved into `ForkGuard` $`W(\text{cond}, \vec{n}) \ge \tau_{\text{spec\_cond}}`$ (`Guarded`, default $`\tau_{\text{spec\_cond}} \ge \tau_{\text{fork}} \approx 30\,\mu\text{s}`$). Cheap conditions (`x < 10`) NEVER speculate.
3. **Nontrivial Branch Work (Symmetric or One-Sided):** At least one eligible arm $`B_i`$ (or both arms for symmetric two-branch speculation) satisfies $`W_{\text{lb}}(B_i) \ge \tau_{\text{spec\_arm}}`$ or dynamic `ForkGuard` $`W(B_i, \vec{n}) \ge \tau_{\text{spec\_arm}}`$ (default $`\tau_{\text{spec\_arm}} \ge \tau_{\text{fork}} \approx 30\,\mu\text{s}`$), so the head start strictly dominates task dispatch and teardown overhead. Trivial arms (`W_ub < tau_spec_arm`) are left out of `SpeculativeArmMask` and execute inline only if chosen.
4. **Runtime Spare-Core & Resource Headroom (`zed-rt`):** Speculated arms enqueue at `TaskPriority::Speculative` strictly gated on spare idle cores (`idle_workers() >= 1`), speculative concurrency cap, and speculative heap headroom (`<= TargetProfile::spec_mem_headroom_pct` of remaining `MainLimits` budget; hitting the speculative cap cleanly aborts speculation and falls back to normal lazy execution if chosen — never triggering a spurious `#outOfMemory`). `@hint(speculate: #off)` (and planned post-`v0.0.1` build flag `--no-speculate`) disables speculative emission/dispatch per expression or globally for power-constrained deployments.

#### 4. Certification Invariants

Every emitted `ParFork` and `DagSchedule` MUST satisfy five static invariants verified before codegen:
1. **Effect independence:** Concurrent chunks have zero unordered `writesExternal` or `readsOrderDependentExternal` conflicts (`E_CONCURRENT_EXTERNAL_EFFECT`), and every cancellable (`&&&`/`|||`) or speculative (`SpeculativeSelect`) branch carries zero unforced `writesExternal` or `readsOrderDependentExternal` in its demand cone.
2. **Guard-independent trap & failure soundness:** Speculated arms never execute guard-dependent hardware traps and never bubble failures or leak replay-log entries from non-taken arms.
3. **Order & determinism:** All inter-chunk edges preserve acyclic `VersionRank` / `TraceOrderCert` order; executing with `1` worker or `N` workers (with or without speculation enabled) yields **bit-for-bit identical** results (and 4-way differential parity against `zed-kernel`).
4. **RC & share soundness:** Every value crossing an admitted `ParFork` or `DagSchedule` boundary is marked `Shareable` (`verify_share_plan` PASS) with exact Perceus balance (`verify_rc_balance` PASS, `live_objects() == 0` including on immediate cancellation).
5. **`@cryptosafe` safety:** Secret-dependent runtime values may never enter a `ForkGuard` predicate or trigger speculative branch execution (preventing secret-dependent fork/timing leakage).

---

## 4. Memoization, `@memoized`, and Unified Arena Taxonomy

### 4.1 `@memoized` Functions and Family Bindings

**Normative:** Both pure functions and collection family bindings may carry `@memoized`:

<pre><code><b><i>@memoized</i></b>
fib: (n: <b>i64</b>[0..]) -&gt; <b>int</b> = <b>match</b> n { 0 -&gt; 0, 1 -&gt; 1, k -&gt; fib(k - 1) + fib(k - 2) };

table = <b><i>@memoized</i></b> <b>for</b> i <b>in</b> 0..&lt;N { expensive(i) };</code></pre>

1. **Key equality and hashing:**
   - Float keys follow IEEE 754 `totalOrder` with **canonical quiet NaN** (`{NaN -> 1} == {NaN -> 1}` is `true`; `-0.0 < +0.0` remain distinct keys so `{-0.0 -> 1} == {0.0 -> 1}` is `false`).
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
| 14 | Adapton / BSalaC Fact Cache | Content-addressed `FactAddress` memo store | Unreferenced fact eviction / wave-end refcount eviction | Per-partition / lock-free CAS |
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
| `retry(n, backoff:)` / `repeat` | Port & EOP operations | Retries/repeats up to `n` times on retryable failure atoms with deterministic/bounded backoff schedule; statically requires operations proved pure or carrying `@idempotentWrite` (`idempotentWrite == true`) / `#idempotent(key)`, rejecting non-idempotent external writes fail-closed (`E_EOP_NON_IDEMPOTENT_COMBINATOR` / `E_NON_IDEMPOTENT_RETRY`; see [Chapter 5.9](./09-perceus-resources-and-idempotency.md#4-where-zed-exploits-idempotentwrite-safely-because-1-equiv-2)). |
| `hedge(timeout:)` | Idempotent read/write ports | Launches a secondary backup request if the primary exceeds tail-latency threshold `timeout:`; returns first valid answer and cancels the loser via `CancelGroup` (statically requires pure or `@idempotentWrite`, else `E_EOP_NON_IDEMPOTENT_COMBINATOR` / `E_NON_IDEMPOTENT_HEDGE`). |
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
