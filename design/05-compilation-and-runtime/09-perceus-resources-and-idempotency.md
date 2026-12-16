# Chapter 5.9: Perceus-Managed Resource Lifecycles and the `idempotentWrite` Effect Trait

This chapter unifies external resource management with Zed's exact Perceus reference counting so that **any** built-in or user-defined resource (file descriptors, VFS slices, temporary spill files, sockets, database transactions, retained GPU/DOM/SQL handles, FFI handles, leases) is managed purely by Perceus—eliminating `try-with-resources`, `finally`, and manual `close()` boilerplate—and introduces the first-class **`idempotentWrite`** effect trait for `writesExternal` operations, specifying exactly where idempotency enables sound retries, recovery, live-patch rewinding, and optimization and where it must still be rejected.

---

## 1. Universal Perceus Resource Protocol (`PerceusResource`)

In tracing-GC languages, deterministic release of OS descriptors and external handles requires syntactic scoping constructs (`try-with-resources`, `with`, `using`, `finally`) that break down whenever handles are shared across nested views (such as a `VfsSlice` referencing an inner archive inside an outer open file) or stored in persistent collections. Because Zed uses **exact Perceus reference counting** (`ObjHeader`, borrow/last-use drop insertion, and constant-stack iterative `DropQueue` teardown; [01-zir-and-memory.md](./01-zir-and-memory.md)), resource lifetimes are first-class values governed directly by reference count.

### 1.1 Extensible Three-Hook Lifecycle Contract

Any built-in or user-defined resource type `R` participates in Perceus resource management by supplying a **`ResourceSpec(R, Cfg, E)`**:

<pre><code>interface ResourceSpec(R, Cfg, E) {
  init: (cfg: Cfg) -&gt; R | E,
  <i>// optional (`@borrowed` r); default: no-op (does NOT close!)</i>
  onError: (r: R, err: FailureAtom) -&gt; (),
  close: (r: R) -&gt; (),  <i>// idempotentWrite: true by default!</i>
}</code></pre>

### Normative Rule 1 — Perceus-Owned Deterministic `close` & Non-Closing Default `onError`

1. **Single Deterministic Owner of `close`:** Acquiring a resource via `init(cfg)` allocates an immutable Perceus-counted resource box (`ManagedResource(R)`) carrying an internal `closed: bool` latch and reference count `rc = 1`. Cloning/sharing references (including child `VfsSlice` views, closures, or collection elements) increments `rc`. The exact instant the final reference reaches `rc == 0`—whether at the last use in normal execution (often earlier than block exit!) or during failure-atom unwinding—Perceus invokes `close_once(r)`.
2. **Default `onError` Does NOT Close:** By default, `onError(r, err)` performs error-path cleanup or state annotation (such as rolling back an uncommitted transaction, recording diagnostic context, or marking a buffer aborted) and **does not close `r`**. Leaving closure solely to Perceus `rc == 0` guarantees that other live owners of `r` (such as a parent pool, a surviving nested `VfsSlice`, or a retry handler) never experience use-after-close.
3. **Idempotent `close` Default (`close_once` Latch):** Every resource's `close` hook is treated as **`idempotentWrite == true` by default** and wrapped in the box's `closed` latch:
   - Calling explicit early `close(r)` marks `closed = true` and runs the physical release once; subsequent `close(r)` calls and the final Perceus `rc == 0` drop become guaranteed no-ops.
   - If a user supplies a custom `onError` that explicitly calls `close(r)` early, the later Perceus `rc == 0` drop still executes cleanly with zero double-free or double-close.
4. **Constant-Stack Teardown & Zero-Leak Conservation:** Chains of deeply nested managed resources (e.g., `SpillFileSlice -> NestedMount -> SharedFd`) release in reverse dependency order through Zed's iterative `DropQueue` with $O(1)$ stack space, preserving `live_objects() == 0 && open_resources() == 0`.
5. **Unification with `mustConsume` & `RetainedPort`:**
   - Standard resources (`TrackedFd`, `TrackedSpillFd`, `VfsSlice`, `RetainedHandle`, `FfiHandle`, user resources) need zero `mustConsume` boilerplate—Perceus closes them automatically at `rc == 0`.
   - Linear protocol resources that require an explicit semantic choice before release (such as `StoreTxn` with `mustConsume(by: [commit, rollback])`) combine compile-time choice checking with Perceus `rc == 0` + `onError` rollback as the deterministic cleanup backstop.

---

## 2. The `idempotentWrite` Effect Trait on `writesExternal`

### 2.1 Algebraic Distinction: `0 != 1` vs. `1 == 2`

Every external write operation (`writesExternal == true`) carries an explicit boolean effect fact **`idempotentWrite: bool`** (registered as both a prelude facet and a language-defined fact `@idempotentWrite` in `zed-types`, default `false` unless proved or declared via `@idempotentWrite` / `@idempotent`, `@foreign(writesExternal: true, idempotentWrite: true)`, or `with idempotentWrite(#holds)`; `ResourceSpec::close` defaults to `idempotentWrite: true`):

| Effect Class | Algebraic Law (Identical Inputs, No Intervening Conflicting Write) | Examples |
|---|---|---|
| **Pure** (`writesExternal = false`) | $0 \equiv 1 \equiv 2 \equiv k$ calls | Pure arithmetic, persistent collections, `VfsSlice::read_at` |
| **Idempotent External Write** (`writesExternal = true, idempotentWrite = true`) | **$0 \not\equiv 1$**, but **$1 \equiv 2 \equiv k$ ($`k \ge 1`$)** | `ResourceSpec::close`, `kv.put(k, v)`, `fs.writeAtomic(p, b)`, `fs.mkdirAll(p)`, `fs.removeIfExists(p)`, HTTP `PUT`/`DELETE`, `RetainedPort::patch`/`release`, SQL `UPSERT` |
| **Non-Idempotent External Write** (`writesExternal = true, idempotentWrite = false`) | **$0 \not\equiv 1 \not\equiv 2$** | `log.append(msg)`, `tcp.send(bytes)`, `ledger.debit(id, amt)`, `counter.increment()`, HTTP `POST` without idempotency key |

### 2.2 Sound Composition Law (Fail-Closed)

Sequential composition of two individually idempotent writes is **not** automatically idempotent:
- *Self-interference counterexample:* `x = kv.get(k); kv.put(k, x + 1)` calls an idempotent `put`, yet repeating the pair increments `k` twice because `put`'s argument depends on a read invalidated by `put`.
- *Ordering/transient-state counterexample:* `kv.put(k, 1); kv.put(k, 2)` repeated executes `put(k, 1)` again after `k` became `2`, exposing a transient state change (`2 -> 1 -> 2`) and failing idempotency under external observation.

**Normative Rule 2 — Static `idempotentWrite` Inference:**
A composite expression or function `f(args)` is inferred `idempotentWrite == true` **if and only if**:
1. `writesExternal == false` (vacuously pure), **OR**
2. Every reachable `writesExternal` call inside `f` has `idempotentWrite == true`, **AND**
3. No argument to any `writesExternal` call depends on a non-`orderIndependentRead` `readsExternal` that may be affected by `f`'s own writes, **AND**
4. Either `f` performs at most one `writesExternal` call with deterministic arguments, **or** all `writesExternal` calls in `f` target statically disjoint keys/ports (`#distinctKeys`) so repeating the whole sequence is observationally indistinguishable from a single execution (or the operation carries an explicit verified `@idempotentWrite` / `@idempotent` port contract).

In all other cases, `idempotentWrite` fails closed to **`false`**.

---

## 3. Where Zed Must Reject `idempotentWrite` (Because $`0 \not\equiv 1`$)

Because an idempotent write still mutates external state on its **first** execution ($`0 \not\equiv 1`$), Zed **must continue to reject** `idempotentWrite == true` writes in every context that could turn $0$ executions into $1$ (or $1$ into $`0`$):

1. **Speculative Execution (`SpeculativeSelect`, `&&&`, `|||`, speculative `ParFork`):**
   - **MUST REJECT!** A speculative branch or losing short-circuit sibling must not execute even an idempotent write, because sequential semantics executes it `0` times while speculative execution could execute it `1` time ($`0 \not\equiv 1`$).
2. **Dead-Code Elimination & Form-0 Empty Blocks (`E_DEAD_EFFECTLESS_BLOCK`):**
   - **MUST NOT ELIDE!** An idempotent write cannot be dropped (`1 -> 0` is unsound), and a Form-0 block performing an idempotent write is genuinely effectful.
3. **Unguarded Hoisting out of Potentially 0-Trip Loops (`Theta` with $`t_{\min} = 0`$):**
   - **MUST REJECT unguarded hoisting!** Moving an idempotent write before a `0`-trip loop turns `0` calls into `1` call.
4. **Unordered Concurrent Execution on Overlapping Keys (`E_CONCURRENT_EXTERNAL_EFFECT`):**
   - Idempotency ($`f(x); f(x) \equiv f(x)`$) does **not** imply commutativity ($`f(x); f(y) \equiv f(y); f(x)`$). Concurrent writes still require `#distinctKeys` or proved commutativity.

---

## 4. Where Zed Exploits `idempotentWrite` Safely (Because $`1 \equiv 2`$)

Wherever an operation is guaranteed to execute **at least once** (or has already started executing once) and might safely execute a second time with identical arguments, `idempotentWrite == true` unlocks eight sound compiler and runtime capabilities:

1. **Error Handling, EOP Workflows & Resilience Policies (`retry`, `repeat`, `hedge`, Fallback Recovery):**
   - `retry(...)`, `repeat(...)`, and `hedge(...)` (backed by `CancelGroup`, `SyncRefHandle`, `TestClockRt`, and `PersistStore`/`MemoryJournal`/`FileJournal` in `crates/zed-rt/`, alongside `libzed.sys.eop` `Schedule`, `WorkflowThunk`/`WorkflowRun`/`EffectContract`, `RateLimiter`/`Bulkhead`/`CircuitBreaker`, and `SingleflightCache` in [Runtime and Parallelism §3.4](./05-runtime-and-parallelism.md#34-pam-augmented-balanced-trees-inspector-executor-and-pure-speculation)) are **statically proved safe** on operations proved pure or `idempotentWrite == true` (retrying after an ambiguous timeout cannot duplicate side effects).
   - Applying `retry`, `repeat`, or `hedge` to a `writesExternal && !idempotentWrite` operation without an explicit idempotency-key witness fails closed at compile time (**`E_EOP_NON_IDEMPOTENT_COMBINATOR`** for EOP combinators, alongside `E_NON_IDEMPOTENT_RETRY` / `E_NON_IDEMPOTENT_HEDGE` for port resilience policies) with verified repair options. Similarly, claiming `@idempotentWrite` on a declaration or block performing a non-idempotent external write fails closed (`E_IDEMPOTENT_WRITE_CONTRACT`).
   - Explicit single-`else` multi-arm fallback error arms (`op(x) else #timeout -> op(x), #connReset -> op(x)`) and multi-path `onError` + `close` cleanup sequences are statically certified duplicate-safe.
2. **Perceus Resource Teardown (`close` Idempotency):**
   - Because `ResourceSpec::close` is `idempotentWrite == true` by default, explicit early `close`, custom `onError` hooks, and final Perceus `rc == 0` drops compose without double-close failures or exception-masking hazards.
3. **Live Runtime Evolution — Expanded Tier-2 Rewind & Replay (Chapter 5.8 §4.3):**
   - When a live edit overlaps an active frame $`k^*`$ that has already performed **only** `idempotentWrite == true` calls (no non-idempotent writes), and the new version $f'$ still invokes those same idempotent calls with unchanged arguments (never dropping a `1`-executed call down to `0`), `LivePatchEngine` safely promotes recovery from **Tier 3 (`EffectBoundaryDefer`)** to **Tier 2 (`PureEntryRewindAndReplay`)**—re-running from $`k^*`$'s entry without duplicating observable side effects!
   - Conversely, if the edit removes a previously executed idempotent write (turning `1` into `0`) or if any non-idempotent write executed, `LivePatchEngine` fails closed to **Tier 3**.
4. **Distributed Execution & Auto-RPC At-Least-Once Recovery:**
   - Remote RPC endpoints and distributed wave operators proved `idempotentWrite == true` run with lightweight **at-least-once crash/timeout retry** (zero two-phase deduplication journal overhead) while maintaining exact-once observable semantics; non-idempotent endpoints require an explicit deduplication key or fail-closed abort.
5. **Cross-Port Retained-Mode Recovery (Chapter 5.7 §8):**
   - `RetainedPort::patch` and `RetainedPort::release` marked `idempotentWrite == true` permit safe wave-boundary re-synchronization after transient port disconnects without tearing down healthy retained state.
6. **Reactive / DBSP Sink Replay & Duplicate-Wave Write Coalescing:**
   - Idempotent external sinks (DOM attribute setters, KV puts, atomic snapshot writers) support deterministic checkpoint replay and automatic coalescing when consecutive waves emit identical `(sink, args)` pairs.
7. **Compiler Write-Coalescing Optimization (`zed-opt`):**
   - Adjacent identical calls `w(x); w(x)` with pure arguments and no intervening conflicting external effect collapse cleanly to `w(x)`.
   - Inside a loop proved non-empty ($`t_{\min} \ge 1`$) with loop-invariant arguments and no intervening conflicting writes on the same port, $N \ge 1$ identical writes coalesce to a single write (never hoisting unconditionally out of a $`t_{\min} = 0`$ loop).
8. **Zero-Cost Auditability & Remarks (`--remarks=effects`):**
   - The compiler publishes `idempotentWrite` alongside `readsExternal`/`writesExternal` in `EffectSummary`, `DiagDoc` JSON, LSP hover cards, and `LivePatchReport` telemetry so users and tooling see immediately why a retry, hedge, loop coalesce, or Tier-2 live rewind was accepted or refused.
