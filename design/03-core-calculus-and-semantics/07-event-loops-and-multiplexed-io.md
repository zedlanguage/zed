# 7. Event Loops, Multiplexed I/O, Supervision, and Backpressure

> **Implementation Status (Post-`v0.0.1` — Planned):** `EventLoop`, `LoopGroup`, `Channel`, `BiChannel`, `libzed.sys.event_loop`, and the `E_EVENT_LOOP_*` diagnostics specified in this chapter are planned post-`v0.0.1` features and are not yet implemented in `crates/` or `zed/selfhost/`.

**Related chapters:** [Kernel Calculus](./01-kernel-calculus.md) · [Streams, Waves & DBSP](./05-streams-waves-and-dbsp.md) · [Ports, Capabilities & Units](./06-ports-capabilities-and-units.md) · [Perceus Resources & `idempotentWrite`](../05-compilation-and-runtime/09-perceus-resources-and-idempotency.md) · [Code Generation & Targets](../05-compilation-and-runtime/04-codegen-and-targets.md) · [Runtime & Parallelism](../05-compilation-and-runtime/05-runtime-and-parallelism.md)

This chapter specifies Zed's first-class **Event Loop** (`EventLoop`) and **Multi-Loop Network** (`LoopGroup` + typed `Channel(T)` / `BiChannel(A, B)`) architecture for multiplexing heterogeneous I/O ports, file watchers, timers, OS signals, sockets, and Zed `Stream(T)` pipelines across one or many concurrently running reactors with isolated lifecycles, bounded backpressure, and zero shared mutable state. It serves as the normative foundation for `libzed.sys.event_loop` and Zed's production HTTP/1.1, HTTP/2, HTTP/3 (QUIC), gRPC, and WebSocket server engine ([`docs/TODO.md` §5](../../docs/TODO.md#5-event-loop-reactor-production-web-server-stack--httparena-benchmarks)).

---

## 7.1 Design Philosophy and Kernel Unification

**Normative.** An `EventLoop` is **not** an untyped, ambient callback runtime bolted onto Zed; it reduces cleanly to Zed's existing seven-generator semantics, exact Perceus memory management, static effect checking, and Universal Partial Evaluation (`S0 mix`):

1. **Ports and Streams share one unified ingestion model:** Any port (TCP/TLS/Unix socket, listener, UDP/QUIC endpoint, file/directory watcher, child process pipe, OS signal stream, `@foreign` handle) or derived Zed `Stream(T)` (including `p::bytes.via(codec)` and DBSP incremental delta outputs) attaches to an `EventLoop` as a typed `SourceSpec`.
2. **Pure transition function + explicit effect commands:** Each chronologically sequenced event is delivered to a handler returning declarative `LoopAction` values (state transitions, outbound port pushes, dynamic `#attach` / `#detach` commands, or `#stop`), preserving Zed's structural purity, exhaustive `#atom` error handling, and `ZEDRLOG3` replay fidelity.
3. **Compile-time static safety (`O(V + E)`):** Wait-mode compatibility (`@nonblocking` vs `#blocking`/`#poll`), keep-alive probe idempotency (`idempotentWrite`), concurrent handler data-race freedom (`readsExternal`/`writesExternal`/`commutes`), non-pausing source overflow policies, and backoff/water-mark domain invariants (`0 <= lowWater < highWater`, `initialDelay > 0`, `factor >= 1.0`) are all verified at compile time with zero NP-complete search.
4. **Universal Partial Evaluation (`S0 mix` + `TargetSpec`):**
   - Static source topologies specialize into flat monomorphic jump tables with zero heap allocation per event.
   - Under `#serial` dispatch (or `--no-threads` / `wasm32`), `S0` strips the work-stealing `HeartbeatPool` to **`0 B`** (`SchedulerModel::SerialCooperative`).
   - Unused features (e.g., `liveness: #none`, unused TLS/watcher/reopen hooks) tree-shake to `0 B` / `0` instructions.
   - `TargetSpec` selects the optimal native multiplexer in `libzed.sys.arch`: Linux `io_uring` (with automatic `epoll` fallback), macOS `kqueue`, Windows IOCP / Winsock2 `WSAPoll`, and WASI `poll_oneoff`.
5. **Exact Perceus zero-leak teardown:** Every attached port, accepted connection, watcher descriptor, and receive buffer is Perceus-managed (`ResourceSpec`, [Chapter V.9](../05-compilation-and-runtime/09-perceus-resources-and-idempotency.md)). Detaching a port or stopping the loop cancels in-flight handlers via `CancelGroup`, closes descriptors once at `rc == 0`, reuses `rc == 1` I/O buffers in place, and guarantees `live_objects() == 0 && open_resources() == 0`.

---

## 7.2 Event Sources and Wait-Mode Annotations (`WaitMode`)

**Normative.** Every source attached to an `EventLoop` specifies **how** the reactor waits for incoming events via a `WaitMode` facet (written inline with `with wait(...)` on a port/stream binding or via the `wait:` field of a `SourceSpec`):

<pre><code><b>type</b> WaitTrigger = <b>#level</b> | <b>#edge</b>;

<b>type</b> PollAlign = <b>#monotonic</b> | <b>#drift</b>;

<b>type</b> WaitMode = <b>#registered</b>(trigger: WaitTrigger)
  | <b>#poll</b>(interval: Duration, jitter: Duration, align: PollAlign)
  | <b>#blocking</b>(workers: <b>int</b>[1..=256], readTimeout: Duration | <b>#none</b>);</code></pre>

### Wait-Mode Semantics and Compile-Time Verification

| Wait Mode | OS / Runtime Lowering | Permitted Sources | Compile-Time Invariants |
|---|---|---|---|
| `#registered(trigger: #level)` *(default for push ports & streams)* | `epoll` (`EPOLLIN`), `io_uring` (`IORING_OP_POLL_ADD` / multishot `RECV`), `kqueue` (`EVFILT_READ` / `EVFILT_VNODE`), IOCP completion, WASI `poll_oneoff`, or Zed `Stream(T)` push hook | Multiplexable push ports (TCP/TLS/Unix sockets & listeners, UDP/QUIC sockets, pipes, `m.signals`, `clock`, `watchFile`/`watchDir` on native OS, `Process` stdio, `Stream(T)`) | **MUST** reject blocking pull-only ports and non-`@nonblocking` `@foreign` ports (`E_EVENT_LOOP_BLOCKING_SOURCE_NEEDS_MODE`) |
| `#registered(trigger: #edge)` | Edge-triggered `EPOLLET` / `EV_CLEAR` / `io_uring` multishot ring drain | High-throughput non-blocking sockets & pipes | Runtime drains until `#wouldBlock` bounded by `maxBatchPerTick`; statically requires non-blocking read contract |
| `#poll(interval:, jitter:, align:)` | Reactor hierarchical timer wheel (`CLOCK_MONOTONIC`, `EINTR`-safe) invoking pull/poll read | Any pull port, remote HTTP/DB poll endpoint, NFS/WASI file watcher, non-multiplexable device, or push port with explicit polling | Statically requires `interval > 0 s` and `0 s <= jitter <= interval` (`E_EVENT_LOOP_INVALID_WAIT_MODE`) |
| `#blocking(workers:, readTimeout:)` | Bounded dedicated reader pool (`workers` OS threads, isolated from reactor core) posting completed frames into the source's bounded queue | Blocking OS/FFI ports (blocking pipes, serial/TTY devices, blocking `@foreign` libraries, synchronous disk/SQL drivers) | Statically requires `1 <= workers <= 256`; rejected under `--no-threads` / `wasm32` (`E_EVENT_LOOP_BLOCKING_REQUIRES_THREADS`) with repair suggesting `#poll(...)` or `#registered` |

### Supported Built-In Source Kinds

Every capability-gated I/O primitive in Zed integrates directly into `EventLoop`:

| Source Constructor | Capability Grant | Default `WaitMode` | Pausable (`#block` Backpressure)? | Native Backend (`libzed.sys.arch`) |
|---|---|---|---|---|
| `listen(addr, reusePort:)` | `port(Socket)` | `#registered(#level)` | Yes (stops `accept`) | `io_uring` multishot accept / `epoll` / `kqueue` / `AcceptEx` |
| `connect(addr)` / accepted `Socket` | `port(Socket)` | `#registered(#level)` | Yes (disarms `EPOLLIN` -> TCP zero-window) | `io_uring` / `epoll` / `kqueue` / IOCP |
| `bindUdp(addr)` (incl. QUIC / HTTP/3) | `port(Socket)` | `#registered(#level)` | **No** (must specify `#dropOldest` \| `#dropNewest` \| `coalesce`) | `recvmmsg` / `io_uring` / `kqueue` / `WSARecvFrom` |
| `watchFile(path)` / `watchDir(path, recursive:, events:)` | `port(Files)` | `#registered(#level)` (auto-degrades to `#poll` on WASI/NFS via `TargetSpec`) | **No** (kernel overflow emits `#watcherOverflow`, triggering resync) | Linux `inotify`/`fanotify`, macOS `kqueue`/`FSEvents`, Windows `ReadDirectoryChangesW`, WASI `#poll` |
| `Stream(T)` (incl. `p::bytes.via(codec)` & DBSP deltas) | Inherited from upstream | `#registered(#level)` | Yes (demand-driven pull pause) | Zero-copy push-pull stream continuation |
| `clock(period:)` / `after(d)` | `port(Clock)` | `#registered(#level)` | **No** (must specify `#dropOldest` \| `#dropNewest` \| `coalesce(#latest)`) | Reactor hierarchical timer wheel (`CLOCK_MONOTONIC`) |
| `m.signals` (`with handles(...)`) | `handles(...)` | `#registered(#level)` | Fixed 1 unread slot/signal (§6.4) | Async-signal-safe self-pipe / `signalfd` / `EVFILT_SIGNAL` |
| `Process` (`p.stdout`, `p.stderr`, `p.status`) | `port(Process)` | `#registered(#level)` | Yes (pauses pipe reads) | `pidfd` + non-blocking pipes / `kqueue` `EVFILT_PROC` / Win32 IOCP |
| `@foreign` handle source | `foreign(lib)` | `#blocking(1)` unless `@nonblocking` | Declared on foreign spec | Dedicated worker handoff or FD registration |

### Inline Port Wait Annotations

Wait, keep-alive, supervision, and queue bounds may be attached either as `with ...` port facets on a binding or inside a `SourceSpec` record:

<pre><code><i>// Facet syntax (statically specialized by S0 mix)</i>
cfg_watch = watchFile("config/routes.toml") <b>with</b> wait(<b>#registered</b>(trigger: <b>#level</b>)) <b>with</b> liveness(
  <b>#all</b>,
) <b>with</b> onClose(
  <b>#reopen</b>(ReopenPolicy.exponential(initialDelay: 100 <b>with</b> <b>units</b>("ms"), maxDelay: 10 <b>with</b> <b>units</b>("s"))),
);

legacy_dev = openSerial("/dev/ttyUSB0") <b>with</b> wait(
  <b>#blocking</b>(workers: 1, readTimeout: 5 <b>with</b> <b>units</b>("s")),
) <b>with</b> queue(highWater: 256, lowWater: 128, maxBytes: 1 <b>with</b> <b>units</b>("MiB"), overflow: <b>#block</b>);</code></pre>

---

## 7.3 Multi-Port Multiplexing and Strict Chronological Sequencing

**Normative.** A single `EventLoop` accepts arbitrarily many static and dynamically attached sources (heterogeneous payloads unified by a closed `#atom` tag union `Tag` or tagged `EventEnvelope`).

### Canonical Arrival Envelope and Total Order

Every event ingested from any source receives an immutable `ArrivalStamp` assigned at the instant the reactor reads or receives the completion:

<pre><code><b>struct</b> SourceId { raw: <b>int</b>[0..] }

<b>struct</b> ArrivalStamp {
  at: Instant,  <i>// monotonic CLOCK_BOOTTIME / CLOCK_MONOTONIC timestamp</i>
  seq: <b>int</b>[0..],  <i>// strictly increasing reactor-assigned sequence number (fail-closed on overflow)</i>
  priority: <b>int</b>,  <i>// source priority class (higher dispatches first on equal (at, seq))</i>
  source: SourceId,  <i>// deterministic registration order tie-breaker</i>
}

<b>struct</b> EventEnvelope(E) { stamp: ArrivalStamp, event: E }</code></pre>

### Chronological Sequencing Law

**Normative.** The reactor **MUST** deliver events to the loop handler in strict total chronological order $`\prec_{\text{chrono}}`$:

```math
(t_1, s_1, p_1, i_1) \prec_{\text{chrono}} (t_2, s_2, p_2, i_2) \iff (t_1 < t_2) \lor (t_1 = t_2 \land s_1 < s_2)
```

When multiple kernel completions or ready streams arrive within a single OS wait batch (sharing the batch acquisition timestamp $`t`$):

1. Ready sources are ordered deterministically by **(priority descending, source registration index ascending)** before assigning sequential `seq` numbers, ensuring critical sources (such as `m.signals` or shutdown/admin ports) precede lower-priority data traffic on identical arrival timestamps.
2. Across multiple buffered source queues (including completions posted from `#blocking` workers and timer-wheel ticks), the reactor merges heads through an **$`O(\log S)`$ binary min-heap** keyed by `(stamp.at, stamp.seq)`, where $`S`$ is the number of non-empty ready sources.
3. **Per-source fairness quantum (`maxBatchPerTick`, default `64`):** A single syscall batch drains at most `maxBatchPerTick` items per ready source before re-polling the multiplexer, preventing one saturated socket from starving sibling ports while keeping every drained item strictly ordered by `(at, seq)`.
4. **Deterministic Replay (`ZEDRLOG3`):** Every delivered `ArrivalStamp` and event provenance is recorded in the replay log so `zedc replay` replays the exact chronological interleaving bit-for-bit across runs and architectures.

### Dynamic Port Attachment and Detachment

Web servers, protocol gateways, and supervision trees must add and remove ports dynamically (e.g., attaching every accepted client socket from `listen(addr)`). Handlers control loop topology purely via returned `LoopAction` commands:

<pre><code><b>type</b> LoopAction(State, Tag, E) = <b>#continue</b>(state: State)
  | <b>#batch</b>(state: State, cmds: [LoopCmd(Tag, E)])
  | <b>#stop</b>(exit: <b>int</b>, drainGrace: Duration);

<b>type</b> LoopCmd(Tag, E) = <b>#attach</b>(spec: SourceSpec(Tag, E))
  | <b>#detach</b>(source: SourceId, drain: <b>bool</b>)
  | <b>#reopenNow</b>(source: SourceId)
  | <b>#send</b>(<b>port</b>: OutputPort, data: <b>Bytes</b>)
  | <b>#after</b>(id: <b>int</b>, delay: Duration, payload: E)
  | <b>#cancelTimer</b>(id: <b>int</b>);</code></pre>

All `#attach` / `#detach` commands commit atomically in `cmds` order at the handler transition boundary (`epoll_ctl` / `io_uring` SQE / `kevent` / IOCP bind in $`O(1)`$ amortized time), with zero shared locks.

---

## 7.4 Keep-Alive Requests on Ports (`KeepAlivePolicy`)

**Normative.** Any port attached to an `EventLoop` MAY declare a `KeepAlivePolicy` to detect silent peer death, half-open TCP connections, NAT idle timeouts, or stalled application streams:

<pre><code><i>// Modes: #transport (OS SO_KEEPALIVE), #protocol (app-level PING), or #emit (#keepAliveDue).</i>
<b>type</b> KeepAliveMode(P) = <b>#transport</b>
  | <b>#protocol</b>(probe: (<b>port</b>: P) -&gt; <b>#ok</b> | FailureAtom, timeout: Duration)
  | <b>#emit</b>;

<b>struct</b> KeepAlivePolicy(P) {
  idle: Duration,  <i>// start probing after this much inbound silence (MUST be &gt; 0 s)</i>
  interval: Duration,  <i>// cadence between consecutive probes (MUST be &gt; 0 s)</i>
  maxMissed: <b>int</b>[1..=1024],  <i>// consecutive misses before closing port with #keepAliveTimeout</i>
  mode: KeepAliveMode(P),
}</code></pre>

### Keep-Alive Rules

1. **Activity reset:** Any valid inbound event (data frame, pong, or ack) resets the port's `idle` timer and sets `missed = 0`.
2. **Idempotency proof on `#protocol` probes:** Because a probe timeout is ambiguous (the peer may have received the probe just as the timer fired), the static checker **MUST** verify that `probe` is either pure or satisfies **`idempotentWrite == true`** ([Chapter V.9 §2](../05-compilation-and-runtime/09-perceus-resources-and-idempotency.md#2-the-idempotentwrite-effect-trait-on-writesexternal)); otherwise compilation fails closed with `E_EVENT_LOOP_NON_IDEMPOTENT_KEEPALIVE`.
3. **Degraded state & timeout closure:** After the first missed probe (`1 <= missed < maxMissed`), the port transitions to `#degraded(missed)` (emitting `#portStateChanged` if subscribed). Upon reaching `missed == maxMissed`, the reactor closes the port with reason `#keepAliveTimeout` and executes its `onClose` supervision policy (§7.5).
4. **Transport lowering (`#transport`):** On sockets, `#transport` programs OS-level `SO_KEEPALIVE` (`TCP_KEEPIDLE` / `TCP_KEEPALIVE`, `TCP_KEEPINTVL`, `TCP_KEEPCNT`, Windows `SIO_KEEPALIVE_VALS`) so idle healthy connections cause **zero** userspace wakeups.

---

## 7.5 Port Closure, Supervision, and Reopen / Backoff Policies

**Normative.** Every source in an `EventLoop` declares an explicit `onClose: ClosePolicy` governing what happens when that port closes cleanly (`#eof` / `#peerClosed`), times out (`#keepAliveTimeout`), or fails (`#ioError(...)`):

<pre><code><b>type</b> CloseReason = <b>#eof</b>
  | <b>#peerClosed</b>
  | <b>#keepAliveTimeout</b>
  | <b>#watcherOverflow</b>
  | <b>#detached</b>
  | <b>#ioError</b>(op: <b>Utf8String</b>, path: <b>Utf8String</b>, why: IoReason, text: <b>Utf8String</b>);

<b>type</b> JitterKind = <b>#none</b> | <b>#full</b> | <b>#equal</b> | <b>#decorrelated</b>;

<b>type</b> BackoffPolicy = <b>#fixed</b>(delay: Duration)
  | <b>#linear</b>(initialDelay: Duration, step: Duration, maxDelay: Duration)
  | <b>#exponential</b>(initialDelay: Duration, factor: <b>f64</b>, maxDelay: Duration, jitter: JitterKind);

<b>struct</b> ReopenFrequencyCap {
  maxReopens: <b>int</b>[1..],
  window: Duration,  <i>// sliding window duration (MUST be &gt; 0 s)</i>
}

<i>// On #emit, the port stays in #exhausted state until a handler issues #reopenNow.</i>
<b>type</b> ExhaustedAction = <b>#removePort</b> | <b>#terminateLoop</b>(exit: <b>int</b>) | <b>#emit</b>;

<i>// #transientOnly retries #busy, #limit, #refused, #unreachable, #lost, and #keepAliveTimeout.</i>
<b>type</b> RetryFilter = <b>#transientOnly</b> | <b>#all</b> | <b>#custom</b>(pred: (reason: CloseReason) -&gt; <b>bool</b>);

<b>struct</b> ReopenPolicy(P) {
  opener: () -&gt; P | <b>#ioError</b>(op: <b>Utf8String</b>, path: <b>Utf8String</b>, why: IoReason, text: <b>Utf8String</b>),
  maxAttempts: <b>int</b>[0..] | <b>#forever</b>,
  backoff: BackoffPolicy,
  frequencyCap: ReopenFrequencyCap | <b>#none</b>,
  resetAfter: Duration | <b>#none</b>,  <i>// healthy open duration that resets attempt counter to 0</i>
  retryOn: RetryFilter,
  onExhausted: ExhaustedAction,
}

<i>// Per-port closure supervision: stop the loop, detach just this port, or reopen with backoff.</i>
<b>type</b> ClosePolicy(P) = <b>#terminateLoop</b>(exit: <b>int</b>) | <b>#removePort</b> | <b>#reopen</b>(policy: ReopenPolicy(P));</code></pre>

### Supervision Semantics and Safety Guarantees

1. **Loop-level empty policy (`onEmpty`):** The `EventLoopConfig` declares `onEmpty: #terminate(exit: 0) | #wait`. When all attached sources have been removed (e.g., all listeners and connections closed under `#removePort`), `#terminate(0)` exits cleanly while `#wait` keeps the loop alive for pending timers/signals.
2. **Scoped fault isolation (`#reopen`):** When a single port closes under `#reopen(policy)`:
   - The failed descriptor is immediately closed via Perceus `close_once` (`rc == 0` — zero FD leaks).
   - **All sibling ports continue running uninterrupted.**
   - If `retryOn` does not match `reason`, the port skips retries and immediately executes `onExhausted`.
   - Otherwise, if `attempt < maxAttempts` (always true for `#forever`) and `frequencyCap` has budget in the trailing `window`, the reactor computes the next delay:
     - `#fixed(d)` → $`d`$
     - `#linear(d_0, \Delta, d_{\max})` → $`\min(d_{\max},\; d_0 + k \cdot \Delta)`$
     - `#exponential(d_0, r, d_{\max}, j)` → base $`b_k = \min(d_{\max},\; d_0 \cdot r^k)`$ with optional jitter (`#full`: $`U[0, b_k]`$; `#equal`: $`b_k/2 + U[0, b_k/2]`$; `#decorrelated`: $`\min(d_{\max}, U[d_0, 3 \cdot d_{k-1}])`$), using `seededRandom` under deterministic replay/tests and OS entropy in production.
   - The reopen timer is scheduled on the reactor's non-blocking `CLOCK_MONOTONIC` timer wheel (never blocking the reactor thread!). When `opener()` succeeds, the port re-registers with its original `SourceId`, `WaitMode`, `KeepAlivePolicy`, and `QueueBounds`, and if it remains `#open` continuously for `resetAfter`, `attempt` resets to `0`.
   - If `frequencyCap` is exceeded, the port either waits until the oldest timestamp in the sliding window expires (under `#forever`) or escalates to `onExhausted` when `maxAttempts` is finite, preventing infinite tight crash-loops.
3. **Compile-time policy validation (`O(1)`):** The checker statically verifies:
   - `delay > 0 s`, `initialDelay > 0`, `maxDelay >= initialDelay`, `step >= 0 s`, `window > 0 s`, `resetAfter > 0 s`,
   - `factor >= 1.0` and finite (non-`NaN`, non-`Inf`),
   - `opener` satisfies the unit's capability grants (`port(Socket)`, `port(Files)`, etc.).
   Violations fail closed at compile time (`E_EVENT_LOOP_INVALID_REOPEN_POLICY`).

---

## 7.6 Port Liveness and Lifecycle State-Change Events

**Normative.** Every attached port moves through an explicit, deterministic finite state machine:

```text
  #connecting ──▶ #open ◀──▶ #degraded(missed)
                    │               │
                    ▼               ▼
                #draining ──▶ #closed(reason)
                                    │
                       ┌────────────┴────────────┐
                       ▼                         ▼
             #reopening(attempt, at)       (removed / loop stop)
                  │            │
             (success)    (exhausted)
                  ▼            ▼
                #open      #exhausted(reason)
```

<pre><code><b>type</b> PortState = <b>#connecting</b>
  | <b>#open</b>
  | <b>#degraded</b>(missedProbes: <b>int</b>[1..])
  | <b>#draining</b>
  | <b>#closed</b>(reason: CloseReason)
  | <b>#reopening</b>(attempt: <b>int</b>[1..], nextRetryAt: Instant)
  | <b>#exhausted</b>(attempts: <b>int</b>[0..], lastReason: CloseReason);

<i>// Liveness filter (#none strips all liveness code to 0 B under S0 partial evaluation).</i>
<b>type</b> LivenessMask = <b>#none</b>
  | <b>#availability</b>
  | <b>#all</b>
  | <b>#custom</b>(availability: <b>bool</b>, transitions: <b>bool</b>, reopen: <b>bool</b>, backpressure: <b>bool</b>);

<b>type</b> LivenessEvent(Tag) = <b>#portAvailable</b>(source: SourceId, tag: Tag, reopenCount: <b>int</b>[0..])
  | <b>#portUnavailable</b>(source: SourceId, tag: Tag, reason: CloseReason)
  | <b>#portStateChanged</b>(source: SourceId, tag: Tag, from: PortState, to: PortState, reason: CloseReason | <b>#ok</b>)
  | <b>#portReopenScheduled</b>(source: SourceId, tag: Tag, attempt: <b>int</b>[1..], delay: Duration)
  | <b>#portReopenExhausted</b>(source: SourceId, tag: Tag, attempts: <b>int</b>[0..], lastReason: CloseReason)
  | <b>#portBackpressured</b>(source: SourceId, tag: Tag, depth: <b>int</b>[0..], highWater: <b>int</b>[1..])
  | <b>#portResumed</b>(source: SourceId, tag: Tag, depth: <b>int</b>[0..], lowWater: <b>int</b>[0..]);</code></pre>

### Liveness Delivery Rules

1. **Chronological integration:** Subscribed `LivenessEvent`s are stamped with `ArrivalStamp` and delivered in exact chronological order alongside data events (`LoopEvent(Tag, E) = #data(tag: Tag, source: SourceId, payload: E) | #liveness(LivenessEvent(Tag)) | #keepAliveDue(source: SourceId, tag: Tag, missed: int[0..]) | #timer(id: int, payload: E)`).
2. **Type-level narrowing via `S0`:** When a loop specifies `liveness: #none`, the event union narrows statically to omit `#liveness(...)` so handlers need no dead match arm and `S0` compiles zero liveness-allocation code.
3. **Health endpoints and service discovery:** Listening to `#portAvailable` / `#portUnavailable` lets web services maintain exact live `/healthz` / `/readyz` status, pause accepting traffic while a critical upstream DB is `#reopening`, and shed load automatically on `#portBackpressured`.

---

## 7.7 Sequential vs. Concurrent Event Processing (`DispatchMode`)

**Normative.** Every `EventLoop` declares an explicit `dispatch: DispatchMode` specifying whether each event must run to completion before the next begins, or whether events may execute concurrently across worker cores:

<pre><code><b>type</b> OutputOrder = <b>#arrival</b> | <b>#keypath</b> | <b>#wave</b>;

<i>// In #keyed dispatch, key: (ev: E) -&gt; K MUST be pure (@pure, !readsExternal &amp;&amp; !writesExternal).</i>
<b>type</b> DispatchMode(E, K) = <b>#serial</b>
  | <b>#concurrent</b>(maxInFlight: <b>int</b>[1..=1_048_576], outputOrder: OutputOrder)
  | <b>#keyed</b>(
    key: (ev: E) -&gt; K,
    maxInFlight: <b>int</b>[1..=1_048_576],
    perKeyMaxQueue: <b>int</b>[1..=65_536],
    outputOrder: OutputOrder,
  );</code></pre>

### Static Concurrency and Data-Race Rules (`O(V + E)`)

| `DispatchMode` | Execution Ordering | Shared Loop State `state'` | Port Write Checking (§6.1 & §6.6) | `S0` / `TargetSpec` Lowering |
|---|---|---|---|---|
| **`#serial`** *(default)* | Event $`k`$ **MUST** finish completely (state update + outbound pushes) before event $`k + 1`$ begins | Arbitrary carried state `state'` allowed with zero synchronization | All port ops valid (strict sequential order) | `S0` strips `HeartbeatPool` to **`0 B`**; emits bare single-threaded `io_uring`/`epoll`/`kqueue` loop |
| **`#concurrent(maxInFlight:, outputOrder:)`** | Up to `maxInFlight` events run simultaneously on `HeartbeatPool` inside one `CancelGroup` | Loop-wide mutable `state'` is **statically forbidden** (`E_EVENT_LOOP_CONCURRENT_STATE_MUTATION`); handlers receive immutable snapshot `env` (or read `store` / `s.latest`) | Every `writesExternal` / `readsOrderDependentExternal` **MUST** commute (`#all`, `#keypath`, or `#distinctKeys` such as writing to the event's own accepted socket); unsynchronized `#none` port writes fail at compile time (`E_CONCURRENT_EXTERNAL_EFFECT`) | Multi-core `HeartbeatPool` dispatch; under `--no-threads` / `wasm32`, specializes to cooperative single-threaded multiplexing (or fails closed under `--strict`) |
| **`#keyed(key:, maxInFlight:, perKeyMaxQueue:, outputOrder:)`** | Events with equal `key(ev)` execute **strictly serially in chronological order**; events with distinct keys execute **concurrently across cores** | Per-key carried state `keyState'` (e.g., per-connection HTTP/1.1 parser or WebSocket frame state) is **statically proved race-free** with zero locks! | Writes keyed by `key(ev)` (e.g., `conn.output`) are statically certified `#distinctKeys`! | Partitioned lock-free per-key mailboxes; ideal for HTTP/1.1 keep-alive pipelining, HTTP/2 stream multiplexing, WebSockets, and per-file watchers |

### Thread-Per-Core Web-Server Sharding (`reusePort: true`)

When an `EventLoop` attaches a listener with `reusePort: true` and `shards: #perCore | int[1..=256]` (and no cross-shard mutable loop state), `S0` specializes the loop into $`N`$ **share-nothing thread-per-core reactors** (one pinned core + one private `io_uring`/`epoll`/`kqueue` ring + local Perceus slabs per core, zero cross-core locks or atomic RC contention on connection-local buffers). Under `TargetSpec` single-core / WASI, `shards` specializes cleanly to `1`.

---

## 7.8 Bounded Queues, High/Low Water Marks, and Backpressure

**Normative.** Unbounded event queues cause memory exhaustion and DoS under bursty or adversarial traffic. Consistent with Zed's boundedness invariant ([Chapter 6 §6.9](./06-ports-capabilities-and-units-part2.md#69-boundedness-derived-queue-sizes-and-port-overflow-policies)), every `EventLoop` enforces **two-tier bounded capacity** (per-source AND global loop) with **generous, DoS-safe defaults** that remain fully configurable:

<pre><code><b>type</b> OverflowPolicy = <b>#block</b> | <b>#dropOldest</b> | <b>#dropNewest</b> | <b>#reject</b>;

<b>struct</b> QueueBounds {
  highWater: <b>int</b>[1..],  <i>// default: 4096 events</i>
  lowWater: <b>int</b>[0..],  <i>// default: highWater / 2 (2048 events — hysteresis)</i>
  maxBytes: <b>int</b>[1..] <b>with</b> <b>units</b>("B"),  <i>// default: 16 MiB (16_777_216 B)</i>
  lowWaterBytes: <b>int</b>[0..] <b>with</b> <b>units</b>("B"),  <i>// default: maxBytes / 2 (8 MiB)</i>
  overflow: OverflowPolicy,  <i>// default: #block on pausable sources</i>
}

<b>struct</b> LoopBounds {
  maxTotalEvents: <b>int</b>[1..],  <i>// default: 65_536 events across all sources</i>
  lowTotalEvents: <b>int</b>[0..],  <i>// default: 32_768 events</i>
  maxTotalBytes: <b>int</b>[1..] <b>with</b> <b>units</b>("B"),  <i>// default: 256 MiB across all sources</i>
  lowTotalBytes: <b>int</b>[0..] <b>with</b> <b>units</b>("B"),  <i>// default: 128 MiB</i>
  maxOpenPorts: <b>int</b>[1..],  <i>// default: 65_536 simultaneous attached ports</i>
  maxBatchPerTick: <b>int</b>[1..=4096],  <i>// default: 64 events/source/poll for fairness</i>
}</code></pre>

### Generous Defaults Summary

| Knob | Scope | Default Value | Purpose |
|---|---|---|---|
| `highWater` / `lowWater` | Per-source | `4_096` / `2_048` events | High-throughput buffering with 50% hysteresis so readiness flags never flap on single packets |
| `maxBytes` / `lowWaterBytes` | Per-source | `16 MiB` / `8 MiB` | Prevents OOM from large payloads even at low event count |
| `overflow` | Per-source | `#block` (pausable) / explicit required (non-pausing) | Threadless kernel-level backpressure by default |
| `maxTotalEvents` / `lowTotalEvents` | Global loop | `65_536` / `32_768` events | Caps aggregate queued events across thousands of connections |
| `maxTotalBytes` / `lowTotalBytes` | Global loop | `256 MiB` / `128 MiB` | Hard aggregate memory envelope across all attached ports |
| `maxOpenPorts` | Global loop | `65_536` ports | Prevents FD exhaustion and listener accept-flood DoS |
| `maxInFlight` | `#concurrent` / `#keyed` | `4_096` concurrent tasks | Bounds concurrent worker/stack pressure; excess events apply backpressure to ingress |
| `maxBatchPerTick` | Per-source fairness | `64` events/tick | Prevents one firehose port from starving sibling ports |

### Threadless Backpressure Protocol

1. **Per-source backpressure:** The instant a source reaches `depth >= highWater || queuedBytes >= maxBytes`:
   - Under `#block` (pausable sources): the reactor immediately **disarms OS ingress** (`epoll_ctl` removing `EPOLLIN`, halting `io_uring` `RECV`/`ACCEPT` submission, `kqueue` `EV_DISABLE`, IOCP deferred `WSARecv`, or pausing pull on `Stream(T)` / `#blocking` worker admission). For TCP sockets, the kernel receive buffer fills and advertises a TCP zero-window to the peer — applying end-to-end network backpressure with **zero blocked OS threads and zero heap growth**.
   - Once drained to `depth <= lowWater && queuedBytes <= lowWaterBytes`, the reactor re-arms ingress and emits `#portResumed` (if subscribed).
   - Under `#dropOldest` / `#dropNewest`: the bounded ring evicts deterministically without stalling.
   - Under `#reject`: rejects new ingress with `#full` (useful on `listen` / admission ports to emit HTTP `503 Service Unavailable` or `429 Too Many Requests` instead of silently stalling).
2. **Priority-tiered global backpressure (anti-starvation):** When global `totalEvents >= maxTotalEvents`, `totalBytes >= maxTotalBytes`, or `#concurrent`/`#keyed` `inFlight >= maxInFlight`, the reactor pauses pausable ingress sources starting from the **lowest `priority(n)` tier upward**. High-priority control sources (`m.signals`, health/admin listeners, shutdown triggers) remain responsive even under a volumetric traffic flood.
3. **Open-port cap (`maxOpenPorts`):** When `openPorts >= maxOpenPorts`, `listen` sources automatically pause `accept` (`#block`) until an existing port detaches and closes (`rc == 0`), preventing `EMFILE` spin loops.
4. **Compile-time checks:** Statically enforces `0 <= lowWater < highWater`, `0 B <= lowWaterBytes < maxBytes`, `highWater <= maxTotalEvents`, `maxBytes <= maxTotalBytes`, rejects `#block` on non-pausing sources (`E_EVENT_LOOP_BLOCK_ON_NONPAUSABLE`), and under `--strict` verifies `maxTotalBytes` fits inside `main`'s `@limits(memory: b)`.

---

## 7.9 Multi-Loop Concurrency, Typed Channels, and `LoopGroup` Networks

**Normative.** Programs are **not** restricted to a single monolithic `EventLoop` in `main`. Any number of independent `EventLoop` instances may run concurrently inside a structured **`LoopGroup`**, each with its own capability subset (`cap`), `DispatchMode`, `ClosePolicy`, `QueueBounds`, and `RestartPolicy`. Loops interact with the outside world through their own I/O ports and communicate with one another exclusively via **typed, bounded, Perceus-owned stream channels** — never via shared mutable memory.

### Unidirectional and Bidirectional Channel Primitives

Channels unify seamlessly with `EventLoop`: every channel read end **is** a first-class `Stream(T)` attachable via `SourceSpec.stream(...)` (participating in chronological `(at, seq)` merging, priority, backpressure, and `ZEDRLOG3` replay), and every write end is a typed `Sink(T)` driven via loop actions (`#send(tx, msg)`) or non-blocking/async send helpers.

<pre><code><i>// Topologies: #spsc (single-writer ring), #mpsc (cloneable Sinks), or #broadcast (1-to-N cursors).</i>
<b>type</b> ChannelTopology = <b>#spsc</b> | <b>#mpsc</b> | <b>#broadcast</b>(subscribers: <b>int</b>[1..=4096]);

<i>// Startup skew policy: buffer up to highWater before reader attaches, or hold until peer attaches.</i>
<b>type</b> StartPolicy = <b>#buffer</b>(connectTimeout: Duration | <b>#none</b>) | <b>#waitForPeer</b>(timeout: Duration | <b>#none</b>);

<i>// Teardown policy: deliver all buffered items before #eof (#drainBuffered) or drop on peer abort.</i>
<b>type</b> CloseDrainPolicy = <b>#drainBuffered</b> | <b>#discardOnAbort</b>;

<b>struct</b> ChannelPolicy {
  topology: ChannelTopology,  <i>// default: #spsc</i>
  queue: QueueBounds,  <i>// default: highWater=4096, lowWater=2048, maxBytes=16 MiB, overflow=#block</i>
  start: StartPolicy,  <i>// default: #buffer(connectTimeout: #none)</i>
  closeDrain: CloseDrainPolicy,  <i>// default: #drainBuffered</i>
  liveness: LivenessMask,  <i>// default: #availability</i>
}

<i>// Unidirectional channel: returns uniquely owned (write end, read end).</i>
channel: (policy: ChannelPolicy) -&gt; (Sink(T), Stream(T));

<i>// Bidirectional duplex channel: two independent bounded rings with independent half-close.</i>
<b>struct</b> Peer(A, B) { tx: Sink(A), rx: Stream(B) }

biChannel: (aToB: ChannelPolicy, bToA: ChannelPolicy) -&gt; (Peer(A, B), Peer(B, A));

<i>// Affine one-shot reply token: at most one send; dropping unsent delivers #peerClosed.</i>
<b>struct</b> ReplySink(R) { <b>local</b> token: <b>int</b> }</code></pre>

**Zero-copy cross-loop ownership transfer:** Because Zed values are immutable and Perceus-managed, sending a value `v` with `rc == 1` over `Sink(T)` transfers its pointer across the ring buffer in $`O(1)`$ with **zero deep copy** and **zero synchronization beyond the ring's release/acquire head-tail index**. Shared values (`rc > 1`) retain exact atomic-upgrade reference counts until consumed and dropped by the receiving loop.

### Channel Endpoint Lifecycle FSM (Solving Asymmetric Start & Shutdown Order)

When Loop A (writer) and Loop B (reader) are spawned concurrently, they may start, initialize, restart, or terminate at completely different times. Channels avoid both spurious early-EOF races and indefinite hangs through an explicit **6-state Channel Endpoint FSM** owned by the shared bounded ring control block:

```mermaid
stateDiagram-v2
    [*] --> Unbound : channel() / biChannel() creates both endpoints
    Unbound --> HalfAttached : one endpoint attached to a running loop
    Unbound --> Aborted : either endpoint dropped before attach (#neverStarted)
    HalfAttached --> Active : second endpoint attaches to its loop
    HalfAttached --> Aborted : unattached peer dropped (#neverStarted) or connectTimeout
    Active --> HalfClosed : all Sinks closed (closeWrite / normal loop exit)
    Active --> Aborted : Sink aborted or Reader closed/crashed (#peerClosed)
    HalfClosed --> Drained : Reader consumes final buffered item -> #eof
    HalfClosed --> Aborted : Reader closes early or #discardOnAbort triggered
    Drained --> [*] : rc == 0 ring freed
    Aborted --> [*] : rc == 0 ring freed
```

Every asymmetric lifecycle edge case has a single deterministic behavior:

| Lifecycle Scenario | Default Behavior (`#buffer` + `#drainBuffered`) | Configurable Override |
|---|---|---|
| **Writer starts before Reader** (`tx` active while `rx` is still `#unbound`) | `tx` enqueues immediately up to `highWater` / `maxBytes`; if the ring fills before `rx` attaches, `tx` enters `#backpressured` (pausing Loop A's own upstream ports via `#block` without blocking any OS thread). When Loop B attaches `rx`, all queued items drain in strict FIFO order and `tx` resumes at `lowWater`. | `#waitForPeer(timeout: 5 s)` holds `tx` paused until `rx` attaches, or emits `#peerStartTimeout` on expiry. |
| **Reader starts before Writer** (`rx` active while `tx` is still `#unbound`) | Because live `Sink` handle count $`W \gt 0`$, `rx` stays open in `#channelPending` (**never** firing a spurious `#eof`!) and waits cleanly for the first item. | If the creator drops `tx` without attaching it (e.g., Loop A fails initialization), $`W`$ drops to `0` and `rx` **immediately** receives `#portUnavailable(#neverStarted)` — zero hang. Optional `connectTimeout` bounds startup skew. |
| **Writer closes cleanly while Reader runs** (`tx.close()` or Loop A graceful stop) | Ring enters `#halfClosed`: Loop B receives **every** remaining buffered item in strict FIFO order, and **only after** the buffer empties receives `#eof` + liveness `#portUnavailable(#peerClosed)`. | `closeDrain: #discardOnAbort` discards buffered items on abnormal abort while still draining on clean `close()`. |
| **Reader closes or crashes while Writer runs** (`rx` dropped or Loop B stops) | Ring transitions immediately to `#aborted`: any backpressured `tx` wakes immediately, future sends return `#peerClosed`, and Loop A receives `#portUnavailable(#peerClosed)` on its sink liveness handle — preventing blocked-writer deadlock. | Loop A's handler decides via `LoopAction` whether to `#stop`, drop the peer, or await a supervised replacement. |
| **Bidirectional half-close** (`Peer(A, B)`) | `peer.tx.close()` sends EOF on `A -> B` while keeping `peer.rx` (`B -> A`) fully open to drain in-flight responses (identical to TCP `shutdown(SHUT_WR)`). | `peer.closeBoth()` closes `tx` and detaches `rx` atomically. |
| **Supervised loop restart** (`RestartPolicy` in `LoopGroup`) | When Loop B crashes under `RestartPolicy.restart(...)`, the `LoopGroup` supervisor **retains ownership** of `rx` / `Peer` across restarts (Erlang/OTP handover). Loop A's `tx` stays open (buffering or backpressuring cleanly) until Loop B reattaches! Only when `maxRestarts` is exhausted does the supervisor drop the endpoint and signal `#peerClosed` to Loop A. | `handover: #dropOnRestart` closes the old channel on crash so peers re-establish fresh sessions. |

### Structured `LoopGroup` Specification and Capability Partitioning

Concurrent event loops are declared inside a structured **`LoopGroup`** scope (never detached fire-and-forget daemon threads). Channels are created **before** loops start, and each `LoopSpec` receives **only** the channel endpoints and OS capabilities it explicitly needs:

<pre><code><i>// Group exit policy: wait for all loops, cancel siblings on error (default), or cancel on any exit.</i>
<b>type</b> GroupExitPolicy = <b>#waitAll</b> | <b>#cancelSiblingsOnError</b> | <b>#cancelAllOnAnyExit</b>;

<i>// Per-loop supervision inside LoopGroup (#never by default, or restart with channel handover).</i>
<b>type</b> RestartPolicy = <b>#never</b>
  | <b>#onError</b>(reopen: ReopenPolicy, handover: <b>#keepChannels</b> | <b>#dropOnRestart</b>)
  | <b>#always</b>(reopen: ReopenPolicy, handover: <b>#keepChannels</b> | <b>#dropOnRestart</b>);

<b>struct</b> LoopSpec(S) {
  name: <b>Utf8String</b>,
  config: LoopConfig,
  sources: [SourceSpec],  <i>// external ports + incoming Stream(T) / Peer.rx channels</i>
  sinks: [SinkRef],  <i>// outgoing Sink(T) / Peer.tx channels tracked for backpressure &amp; liveness</i>
  restart: RestartPolicy,
  drainGrace: Duration,  <i>// default: 5 s</i>
  init: () -&gt; S,
  step: (S, EventEnvelope) -&gt; LoopAction(S),
}</code></pre>

### Compile-Time Channel Deadlock Prevention (`S0` Static Topology Proof)

Bounded bidirectional channels (`BiChannel(A, B)`) and cyclic multi-loop graphs ($`A \to B \to C \to A`$) are a notorious source of deadlocks in Go/CSP systems when both sides fill their send buffers and block synchronously before reading. Zed eliminates this class of deadlocks **at compile time** in $`O(V + E)`$ graph traversal over the `LoopGroup`:

1. **Acyclic pipelines (`DeadlockFreeTopology` certificate):** When the directed channel graph `G = (Loops, Channels)` is a DAG, `#block` backpressure propagates strictly upstream from sinks to ingress ports with **provable deadlock freedom**.
2. **Cyclic & bidirectional topologies (`BiChannel` or loop cycles):**
   - `LoopAction.#send(tx, msg)` is **loop-integrated non-blocking**: when `tx` hits `highWater`, Loop A marks `tx` backpressured (pausing *upstream* external sources that feed `tx`), while **continuing to drain `rx` on every tick** — so two peers connected by `BiChannel(A, B)` never stall reading each other's traffic!
   - Synchronous blocking writes (`tx.sendBlocking(msg)`) are **statically forbidden** on any edge belonging to a cycle in `G` (`E_EVENT_LOOP_CHANNEL_DEADLOCK_CYCLE`), with a verified repair menu offering `#send` (loop-integrated), `#trySend`, or a non-blocking `overflow` policy (`#dropOldest` / `#dropNewest` / `coalesce`).

### Universal `S0` Partial Evaluation of `LoopGroup`

- **Multi-core native targets:** Each `LoopSpec` runs on its own OS thread (or `shards: #perCore` thread pool), communicating across lock-free cache-line-padded SPSC/MPSC rings with eventfd/`EVFILT_USER`/IOCP wakeup only on empty-to-nonempty and full-to-`lowWater` transitions (`0` syscalls on steady-state bursts).
- **Single-core / `--no-threads` / `wasm32` targets:** `S0 mix` automatically **fuses all loops in a `LoopGroup` onto one cooperative threadless reactor**, compiling cross-loop channels into plain non-atomic `FlatRing` buffers (`0` OS threads, `0` atomics, `0` futexes) while preserving identical chronological `(at, seq)` delivery, hysteresis backpressure, and `ZEDRLOG3` replay logs!

---

> **Continued in:** [Part 2 (§7.10–§7.11)](./07-event-loops-and-multiplexed-io-part2.md)
