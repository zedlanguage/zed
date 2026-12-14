# 7. Event Loops, Multiplexed I/O, Supervision, and Backpressure

**Related chapters:** [Kernel Calculus](./01-kernel-calculus.md) · [Streams, Waves & DBSP](./05-streams-waves-and-dbsp.md) · [Ports, Capabilities & Units](./06-ports-capabilities-and-units.md) · [Perceus Resources & `idempotentWrite`](../05-compilation-and-runtime/09-perceus-resources-and-idempotency.md) · [Code Generation & Targets](../05-compilation-and-runtime/04-codegen-and-targets.md) · [Runtime & Parallelism](../05-compilation-and-runtime/05-runtime-and-parallelism.md)

This chapter specifies Zed's first-class **Event Loop** (`EventLoop`) and **Multi-Loop Network** (`LoopGroup` + typed `Channel(T)` / `BiChannel(A, B)`) architecture for multiplexing heterogeneous I/O ports, file watchers, timers, OS signals, sockets, and Zed `Stream(T)` pipelines across one or many concurrently running reactors with isolated lifecycles, bounded backpressure, and zero shared mutable state. It serves as the normative foundation for `libzed.sys.event_loop` and Zed's production HTTP/1.1, HTTP/2, HTTP/3 (QUIC), gRPC, and WebSocket server engine ([`docs/TODO.md` §5](../../docs/TODO.md#5-event-loop-reactor-production-web-server-stack--httparena-benchmarks)).

---

## 7.1 Design Philosophy and Kernel Unification

**Normative.** An `EventLoop` is **not** an untyped, ambient callback runtime bolted onto Zed; it reduces cleanly to Zed's existing seven-generator semantics, exact Perceus memory management, static effect checking, and Universal Partial Evaluation (`S0 mix`):

1. **Ports and Streams share one unified ingestion model:** Any port (TCP/TLS/Unix socket, listener, UDP/QUIC endpoint, file/directory watcher, child process pipe, OS signal stream, `@foreign` handle) or derived Zed `Stream(T)` (including `p::bytes.via(codec)` and DBSP incremental delta outputs) attaches to an `EventLoop` as a typed `SourceSpec`.
2. **Pure transition function + explicit effect commands:** Each chronologically sequenced event is delivered to a handler returning declarative `LoopAction` values (state transitions, outbound port pushes, dynamic `#attach` / `#detach` commands, or `#stop`), preserving Zed's structural purity, exhaustive `#atom` error handling, and `ZEDRLOG3` replay fidelity.
3. **Compile-time static safety (`O(V + E)`):** Wait-mode compatibility (`@nonblocking` vs `#blocking`/`#poll`), keep-alive probe idempotency (`idempotentWrite`), concurrent handler data-race freedom (`readsExternal`/`writesExternal`/`commutes`), non-pausing source overflow policies, and backoff/water-mark domain invariants (`0 <= lowWater < highWater`, `initial > 0 s`, `factor >= 1.0`) are all verified at compile time with zero NP-complete search.
4. **Universal Partial Evaluation (`S0 mix` + `TargetSpec`):**
   - Static source topologies specialize into flat monomorphic jump tables with zero heap allocation per event.
   - Under `#serial` dispatch (or `--no-threads` / `wasm32`), `S0` strips the work-stealing `HeartbeatPool` to **`0 B`** (`SchedulerModel::SerialCooperative`).
   - Unused features (e.g., `liveness: #none`, unused TLS/watcher/reopen hooks) tree-shake to `0 B` / `0` instructions.
   - `TargetSpec` selects the optimal native multiplexer in `libzed.sys.arch`: Linux `io_uring` (with automatic `epoll` fallback), macOS `kqueue`, Windows IOCP / Winsock2 `WSAPoll`, and WASI `poll_oneoff`.
5. **Exact Perceus zero-leak teardown:** Every attached port, accepted connection, watcher descriptor, and receive buffer is Perceus-managed (`ResourceSpec`, [Chapter V.9](../05-compilation-and-runtime/09-perceus-resources-and-idempotency.md)). Detaching a port or stopping the loop cancels in-flight handlers via `CancelGroup`, closes descriptors once at `rc == 0`, reuses `rc == 1` I/O buffers in place, and guarantees `live_objects() == 0 && open_resources() == 0`.

---

## 7.2 Event Sources and Wait-Mode Annotations (`WaitMode`)

**Normative.** Every source attached to an `EventLoop` specifies **how** the reactor waits for incoming events via a `WaitMode` facet (written inline with `with wait(...)` on a port/stream binding or via the `wait:` field of a `SourceSpec`):

```zed
type WaitTrigger = #level | #edge;

type PollAlign = #monotonic | #drift;

type WaitMode =
  | #registered(trigger: WaitTrigger)
  | #poll(interval: Duration, jitter: Duration, align: PollAlign)
  | #blocking(workers: int[1..=256], readTimeout: Duration | #none);
```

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

```zed
// Facet syntax (statically specialized by S0 mix)
cfg_watch = watchFile("config/routes.toml")
  with wait(#registered(trigger: #level))
  with liveness(#all)
  with onClose(#reopen(ReopenPolicy.exponential(initial: 100 ms, maxDelay: 10 s)));

legacy_dev = openSerial("/dev/ttyUSB0")
  with wait(#blocking(workers: 1, readTimeout: 5 s))
  with queue(highWater: 256, lowWater: 128, maxBytes: 1 MiB, overflow: #block);
```

---

## 7.3 Multi-Port Multiplexing and Strict Chronological Sequencing

**Normative.** A single `EventLoop` accepts arbitrarily many static and dynamically attached sources (heterogeneous payloads unified by a closed `#atom` tag union `Tag` or tagged `EventEnvelope`).

### Canonical Arrival Envelope and Total Order

Every event ingested from any source receives an immutable `ArrivalStamp` assigned at the instant the reactor reads or receives the completion:

```zed
struct SourceId {
  raw: int[0..],
}

struct ArrivalStamp {
  at: Instant,        // monotonic CLOCK_BOOTTIME / CLOCK_MONOTONIC timestamp
  seq: int[0..],      // strictly increasing reactor-assigned sequence number (fail-closed on overflow)
  priority: int,      // source priority class (higher dispatches first on equal (at, seq))
  source: SourceId,   // deterministic registration order tie-breaker
}

struct EventEnvelope(E) {
  stamp: ArrivalStamp,
  event: E,
}
```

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

```zed
type LoopAction(State, Tag, E) =
  | #continue(state: State)
  | #batch(state: State, cmds: [LoopCmd(Tag, E)])
  | #stop(exit: int, drainGrace: Duration);

type LoopCmd(Tag, E) =
  | #attach(spec: SourceSpec(Tag, E))
  | #detach(source: SourceId, drain: bool)
  | #reopenNow(source: SourceId)
  | #send(port: OutputPort, data: Bytes)
  | #after(id: int, delay: Duration, payload: E)
  | #cancelTimer(id: int);
```

All `#attach` / `#detach` commands commit atomically in `cmds` order at the handler transition boundary (`epoll_ctl` / `io_uring` SQE / `kevent` / IOCP bind in $`O(1)`$ amortized time), with zero shared locks.

---

## 7.4 Keep-Alive Requests on Ports (`KeepAlivePolicy`)

**Normative.** Any port attached to an `EventLoop` MAY declare a `KeepAlivePolicy` to detect silent peer death, half-open TCP connections, NAT idle timeouts, or stalled application streams:

```zed
type KeepAliveMode(P) =
  | #transport                                                           // OS SO_KEEPALIVE / TCP_KEEPIDLE/INTVL/CNT
  | #protocol(probe: (p: P) -> #ok | FailureAtom, timeout: Duration)     // app-level PING (HTTP/2, WS, gRPC, DB)
  | #emit;                                                               // emit #keepAliveDue(id, missed) into loop

struct KeepAlivePolicy(P) {
  idle: Duration,           // start probing after this much inbound silence (MUST be > 0 s)
  interval: Duration,       // cadence between consecutive probes (MUST be > 0 s)
  maxMissed: int[1..=1024], // consecutive misses before closing port with #keepAliveTimeout
  mode: KeepAliveMode(P),
}
```

### Keep-Alive Rules

1. **Activity reset:** Any valid inbound event (data frame, pong, or ack) resets the port's `idle` timer and sets `missed = 0`.
2. **Idempotency proof on `#protocol` probes:** Because a probe timeout is ambiguous (the peer may have received the probe just as the timer fired), the static checker **MUST** verify that `probe` is either pure or satisfies **`idempotentWrite == true`** ([Chapter V.9 §2](../05-compilation-and-runtime/09-perceus-resources-and-idempotency.md#2-the-idempotentwrite-effect-trait-on-writesexternal)); otherwise compilation fails closed with `E_EVENT_LOOP_NON_IDEMPOTENT_KEEPALIVE`.
3. **Degraded state & timeout closure:** After the first missed probe (`1 <= missed < maxMissed`), the port transitions to `#degraded(missed)` (emitting `#portStateChanged` if subscribed). Upon reaching `missed == maxMissed`, the reactor closes the port with reason `#keepAliveTimeout` and executes its `onClose` supervision policy (§7.5).
4. **Transport lowering (`#transport`):** On sockets, `#transport` programs OS-level `SO_KEEPALIVE` (`TCP_KEEPIDLE` / `TCP_KEEPALIVE`, `TCP_KEEPINTVL`, `TCP_KEEPCNT`, Windows `SIO_KEEPALIVE_VALS`) so idle healthy connections cause **zero** userspace wakeups.

---

## 7.5 Port Closure, Supervision, and Reopen / Backoff Policies

**Normative.** Every source in an `EventLoop` declares an explicit `onClose: ClosePolicy` governing what happens when that port closes cleanly (`#eof` / `#peerClosed`), times out (`#keepAliveTimeout`), or fails (`#ioError(...)`):

```zed
type CloseReason =
  | #eof
  | #peerClosed
  | #keepAliveTimeout
  | #watcherOverflow
  | #detached
  | #ioError(op: Utf8String, path: Utf8String, why: IoReason, text: Utf8String);

type JitterKind = #none | #full | #equal | #decorrelated;

type BackoffPolicy =
  | #fixed(delay: Duration)
  | #linear(initial: Duration, step: Duration, maxDelay: Duration)
  | #exponential(initial: Duration, factor: f64, maxDelay: Duration, jitter: JitterKind);

struct ReopenFrequencyCap {
  maxReopens: int[1..],
  window: Duration,     // sliding window duration (MUST be > 0 s)
}

type ExhaustedAction =
  | #removePort
  | #terminateLoop(exit: int)
  | #emit;              // keep entry in #exhausted state; handler may call #reopenNow later

type RetryFilter =
  | #transientOnly      // IoReason #busy | #limit | #refused | #unreachable | #lost, plus #keepAliveTimeout
  | #all
  | #custom(pred: (reason: CloseReason) -> bool);

struct ReopenPolicy(P) {
  opener: () -> P | #ioError(op: Utf8String, path: Utf8String, why: IoReason, text: Utf8String),
  maxAttempts: int[0..] | #forever,
  backoff: BackoffPolicy,
  frequencyCap: ReopenFrequencyCap | #none,
  resetAfter: Duration | #none,    // healthy open duration that resets attempt counter to 0
  retryOn: RetryFilter,
  onExhausted: ExhaustedAction,
}

type ClosePolicy(P) =
  | #terminateLoop(exit: int)      // drain & stop the entire event loop
  | #removePort                    // detach & Perceus-close just this port; loop continues
  | #reopen(policy: ReopenPolicy(P));
```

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
   - `delay > 0 s`, `initial > 0 s`, `maxDelay >= initial`, `step >= 0 s`, `window > 0 s`, `resetAfter > 0 s`,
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

```zed
type PortState =
  | #connecting
  | #open
  | #degraded(missedProbes: int[1..])
  | #draining
  | #closed(reason: CloseReason)
  | #reopening(attempt: int[1..], nextRetryAt: Instant)
  | #exhausted(attempts: int[0..], lastReason: CloseReason);

type LivenessMask =
  | #none            // zero lifecycle events emitted (S0 strips all liveness code to 0 B)
  | #availability    // only #portAvailable and #portUnavailable
  | #all             // all state transitions, reopen schedule, and backpressure edges
  | #custom(availability: bool, transitions: bool, reopen: bool, backpressure: bool);

type LivenessEvent(Tag) =
  | #portAvailable(source: SourceId, tag: Tag, reopenCount: int[0..])
  | #portUnavailable(source: SourceId, tag: Tag, reason: CloseReason)
  | #portStateChanged(source: SourceId, tag: Tag, from: PortState, to: PortState, reason: CloseReason | #ok)
  | #portReopenScheduled(source: SourceId, tag: Tag, attempt: int[1..], delay: Duration)
  | #portReopenExhausted(source: SourceId, tag: Tag, attempts: int[0..], lastReason: CloseReason)
  | #portBackpressured(source: SourceId, tag: Tag, depth: int[0..], highWater: int[1..])
  | #portResumed(source: SourceId, tag: Tag, depth: int[0..], lowWater: int[0..]);
```

### Liveness Delivery Rules

1. **Chronological integration:** Subscribed `LivenessEvent`s are stamped with `ArrivalStamp` and delivered in exact chronological order alongside data events (`LoopEvent(Tag, E) = #data(tag: Tag, source: SourceId, payload: E) | #liveness(LivenessEvent(Tag)) | #keepAliveDue(source: SourceId, tag: Tag, missed: int[0..]) | #timer(id: int, payload: E)`).
2. **Type-level narrowing via `S0`:** When a loop specifies `liveness: #none`, the event union narrows statically to omit `#liveness(...)` so handlers need no dead match arm and `S0` compiles zero liveness-allocation code.
3. **Health endpoints and service discovery:** Listening to `#portAvailable` / `#portUnavailable` lets web services maintain exact live `/healthz` / `/readyz` status, pause accepting traffic while a critical upstream DB is `#reopening`, and shed load automatically on `#portBackpressured`.

---

## 7.7 Sequential vs. Concurrent Event Processing (`DispatchMode`)

**Normative.** Every `EventLoop` declares an explicit `dispatch: DispatchMode` specifying whether each event must run to completion before the next begins, or whether events may execute concurrently across worker cores:

```zed
type OutputOrder = #arrival | #keypath | #wave;

type DispatchMode(E, K) =
  | #serial
  | #concurrent(maxInFlight: int[1..=1_048_576], outputOrder: OutputOrder)
  | #keyed(
      key: (ev: E) -> K,                 // MUST be pure (@pure, !readsExternal && !writesExternal)
      maxInFlight: int[1..=1_048_576],
      perKeyMaxQueue: int[1..=65_536],
      outputOrder: OutputOrder,
    );
```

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

**Normative.** Unbounded event queues cause memory exhaustion and DoS under bursty or adversarial traffic. Consistent with Zed's boundedness invariant ([Chapter 6 §6.9](./06-ports-capabilities-and-units.md#69-boundedness-derived-queue-sizes-and-port-overflow-policies)), every `EventLoop` enforces **two-tier bounded capacity** (per-source AND global loop) with **generous, DoS-safe defaults** that remain fully configurable:

```zed
type OverflowPolicy = #block | #dropOldest | #dropNewest | #reject;

struct QueueBounds {
  highWater: int[1..],                        // default: 4096 events
  lowWater: int[0..],                         // default: highWater / 2 (2048 events — hysteresis)
  maxBytes: int[1..] with units("B"),         // default: 16 MiB (16_777_216 B)
  lowWaterBytes: int[0..] with units("B"),    // default: maxBytes / 2 (8 MiB)
  overflow: OverflowPolicy,                   // default: #block on pausable sources
}

struct LoopBounds {
  maxTotalEvents: int[1..],                   // default: 65_536 events across all sources
  lowTotalEvents: int[0..],                   // default: 32_768 events
  maxTotalBytes: int[1..] with units("B"),    // default: 256 MiB across all sources
  lowTotalBytes: int[0..] with units("B"),    // default: 128 MiB
  maxOpenPorts: int[1..],                     // default: 65_536 simultaneous attached ports
  maxBatchPerTick: int[1..=4096],             // default: 64 events/source/poll for fairness
}
```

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

```zed
type ChannelTopology =
  | #spsc                          // single writer -> single reader (lock-free cache-line ring)
  | #mpsc                          // multiple cloneable Sinks -> single reader Stream
  | #broadcast(subscribers: int[1..=4096]); // 1 writer -> N independent bounded reader cursors

type StartPolicy =
  | #buffer(connectTimeout: Duration | #none)    // default: accept up to highWater before reader attaches
  | #waitForPeer(timeout: Duration | #none);     // hold writes/start until peer endpoint attaches

type CloseDrainPolicy =
  | #drainBuffered                 // default: reader receives every buffered item before #eof
  | #discardOnAbort;               // drop queued items immediately on abnormal peer abort/crash

struct ChannelPolicy {
  topology: ChannelTopology,       // default: #spsc
  queue: QueueBounds,              // default: highWater=4096, lowWater=2048, maxBytes=16 MiB, overflow=#block
  start: StartPolicy,              // default: #buffer(connectTimeout: #none)
  closeDrain: CloseDrainPolicy,    // default: #drainBuffered
  liveness: LivenessFilter,        // default: #stateChanges
}

// Unidirectional channel: returns uniquely owned (write end, read end).
channel<T>(policy: ChannelPolicy = ChannelPolicy.default()) -> (Sink(T), Stream(T));

// Bidirectional duplex channel: two independent bounded unidirectional rings
// with independent water marks and independent half-close (like TCP shutdown).
struct Peer<Out, In> {
  tx: Sink(Out),
  rx: Stream(In),
}

biChannel<A, B>(
  aToB: ChannelPolicy = ChannelPolicy.default(),
  bToA: ChannelPolicy = ChannelPolicy.default(),
) -> (Peer(A, B), Peer(B, A));

// Correlated one-shot request-response (linear/affine reply token):
// forgetting to reply or dropping ReplySink(R) automatically delivers #peerClosed to requester.
struct ReplySink<R> { ... }        // affine: at most one send; drop delivers #peerClosed
```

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

```zed
type GroupExitPolicy =
  | #waitAll                           // wait until every loop finishes cleanly
  | #cancelSiblingsOnError             // default: if any loop exits non-zero / exhausts restarts, cancel siblings with drainGrace
  | #cancelAllOnAnyExit;               // first loop to stop initiates graceful shutdown of the entire group

type RestartPolicy =
  | #never                             // default: do not restart loop on exit
  | #onError(reopen: ReopenPolicy, handover: #keepChannels | #dropOnRestart)
  | #always(reopen: ReopenPolicy, handover: #keepChannels | #dropOnRestart);

struct LoopSpec<S> {
  name: Utf8String,
  config: LoopConfig,
  sources: [SourceSpec],               // external ports + incoming Stream(T) / Peer.rx channels
  sinks: [SinkRef],                    // outgoing Sink(T) / Peer.tx channels tracked for backpressure & liveness
  restart: RestartPolicy,
  drainGrace: Duration,                // default: 5 s
  init: () -> S,
  step: (S, EventEnvelope) -> LoopAction(S),
}
```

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

## 7.10 End-to-End Examples and Web-Server Architecture

### Example 1 — Multi-Port Service with File Watcher, Keep-Alive, Exponential Reopen, and Liveness Events

```zed
import libzed.sys.event_loop.{
  BackoffPolicy, ClosePolicy, DispatchMode, EventLoop, KeepAlivePolicy, LoopAction,
  LoopBounds, LoopConfig, PortState, QueueBounds, ReopenFrequencyCap, ReopenPolicy,
  SourceSpec, WaitMode,
};

type Tag = #upstream | #config | #sig;

type Ev =
  | #msg(Bytes)
  | #configChanged(Utf8String)
  | #signal(Signal);

struct SvcState {
  upstream_ready: bool,
  config_rev: int[0..],
}

main(m: MainArgs) -> int with handles(#sigint, #sigterm) {
  upstream_spec = SourceSpec(
    tag: #upstream,
    priority: 10,
    wait: #registered(trigger: #level),
    keepAlive: KeepAlivePolicy(
      idle: 15 s,
      interval: 5 s,
      maxMissed: 3,
      mode: #protocol(probe: send_ping_idempotent, timeout: 2 s),
    ),
    onClose: #reopen(ReopenPolicy(
      opener: () -> connect("10.0.0.12:5432"),
      maxAttempts: #forever,
      backoff: #exponential(initial: 100 ms, factor: 2.0, maxDelay: 30 s, jitter: #full),
      frequencyCap: ReopenFrequencyCap(maxReopens: 10, window: 60 s),
      resetAfter: 60 s,
      retryOn: #transientOnly,
      onExhausted: #emit,
    )),
    liveness: #all,
    queue: QueueBounds(
      highWater: 8192,
      lowWater: 4096,
      maxBytes: 32 MiB,
      lowWaterBytes: 16 MiB,
      overflow: #block,
    ),
  );

  cfg_spec = SourceSpec.watchFile(
    tag: #config,
    path: "etc/service.toml",
    priority: 50,
    wait: #registered(trigger: #level),
    onClose: #reopen(ReopenPolicy(
      opener: () -> watchFile("etc/service.toml"),
      maxAttempts: 5,
      backoff: #fixed(delay: 500 ms),
      frequencyCap: #none,
      resetAfter: 10 s,
      retryOn: #all,
      onExhausted: #terminateLoop(exit: 1),
    )),
    liveness: #availability,
  );

  sig_spec = SourceSpec.stream(
    tag: #sig,
    stream: m.signals,
    priority: 100,
    onClose: #terminateLoop(exit: 0),
    liveness: #none,
  );

  cfg = LoopConfig(
    dispatch: #serial,
    bounds: LoopBounds.defaults(),
    onEmpty: #terminate(exit: 0),
  );

  EventLoop.run(cfg, [upstream_spec, cfg_spec, sig_spec], SvcState(upstream_ready: false, config_rev: 0),
    (st, env) -> match env.event {
      #liveness(#portAvailable(_, #upstream, _)) -> #continue(st with { upstream_ready: true }),
      #liveness(#portUnavailable(_, #upstream, _)) -> #continue(st with { upstream_ready: false }),
      #liveness(_) -> #continue(st),
      #data(#config, _, #configChanged(_)) -> #continue(st with { config_rev: st.config_rev + 1 }),
      #data(#sig, _, #signal(#sigterm | #sigint)) -> #stop(exit: 0, drainGrace: 5 s),
      #data(#upstream, _, #msg(payload)) -> {
        handle_message(st, payload);
        #continue(st)
      },
      _ -> #continue(st),
    },
  )
}
```

### Example 2 — Production Web Server Engine (HTTP/1.1, HTTP/2, HTTP/3 + HttpArena)

Zed's live web server engine builds **directly** atop `EventLoop` + the existing pure-Zed protocol stack in [`zed/lib/net/`](../../zed/lib/net/) (`http1.zed`, `http2.zed`, `http3.zed`, `tls13.zed`, `websocket.zed`, `grpc.zed`, `router.zed`, `http_arena.zed`):

```zed
// Thread-per-core share-nothing HTTP/1.1 + HTTP/2 server using keyed per-connection
// pipelining and zero-copy Perceus rc == 1 buffer reuse.
serve_http(addr: Utf8String, routes: Router, signals: Stream(Signal)) -> int {
  listener = SourceSpec.listen(
    tag: #accept,
    addr:,
    reusePort: true,
    priority: 20,
    wait: #registered(trigger: #edge),
    onClose: #terminateLoop(exit: 1),
    queue: QueueBounds(
      highWater: 4096,
      lowWater: 2048,
      maxBytes: 16 MiB,
      lowWaterBytes: 8 MiB,
      overflow: #block,
    ),
  );

  cfg = LoopConfig(
    shards: #perCore,
    dispatch: #keyed(
      key: (ev) -> ev.conn_key(),   // serial per connection (HTTP/1.1 pipelining), parallel across connections!
      maxInFlight: 8192,
      perKeyMaxQueue: 64,
      outputOrder: #arrival,
    ),
    bounds: LoopBounds(
      maxTotalEvents: 131_072,
      lowTotalEvents: 65_536,
      maxTotalBytes: 512 MiB,
      lowTotalBytes: 256 MiB,
      maxOpenPorts: 65_536,
      maxBatchPerTick: 64,
    ),
    onEmpty: #terminate(exit: 0),
  );

  EventLoop.run_keyed(cfg, [listener, SourceSpec.signals(#sig, signals, priority: 100)],
    (conn_st, env) -> match env.event {
      #data(#accept, _, #accepted(conn)) -> #batch(conn_st, [
        #attach(SourceSpec.socket(
          tag: #conn(conn.id),
          socket: conn,
          codec: http1_codec(),               // p::bytes.via(http1_codec) zero-copy framing
          wait: #registered(trigger: #edge),
          keepAlive: KeepAlivePolicy(
            idle: 60 s,
            interval: 15 s,
            maxMissed: 3,
            mode: #transport,                 // zero userspace wakeups on idle HTTP/1.1 keep-alive!
          ),
          onClose: #removePort,               // detach & Perceus-close just this client socket
          liveness: #none,                    // S0 eliminates all per-connection liveness overhead
          queue: QueueBounds(
            highWater: 128,
            lowWater: 64,
            maxBytes: 4 MiB,
            lowWaterBytes: 2 MiB,
            overflow: #block,                 // slows abusive/pipelining client via TCP zero-window
          ),
        )),
      ]),
      #data(#conn(cid), sid, #httpReq(req)) -> {
        resp = routes.dispatch(req);          // pure + Perceus rc == 1 in-place response encoding
        if req.close_after {
          #batch(conn_st, [#send(req.reply_port, resp), #detach(sid, drain: true)])
        } else {
          #batch(conn_st, [#send(req.reply_port, resp)])
        }
      },
      #data(#sig, _, #signal(#sigterm | #sigint)) -> #stop(exit: 0, drainGrace: 10 s),
      _ -> #continue(conn_st),
    },
  )
}
```

### Example 3 — Multi-Loop Concurrent Network (`BiChannel` Ingress <-> DB Writer + Broadcast Config Reloader)

```zed
// Three concurrent event loops with isolated capabilities, supervised channel handover,
// and provably deadlock-free bidirectional + broadcast communication.
run_service(
  addr: Utf8String,
  cfg_path: Path,
  db_url: Utf8String,
  signals: Stream(Signal),
) -> int {
  // 1. Pre-allocate typed bounded channels before spawning any loop (zero start-order races).
  (cfg_tx, cfg_subs) = channel<ConfigDelta>(ChannelPolicy(
    topology: #broadcast(subscribers: 2),
    queue: QueueBounds(highWater: 64, lowWater: 32, maxBytes: 1 MiB, lowWaterBytes: 512 KiB, overflow: #dropOldest),
    start: #buffer(connectTimeout: #none),
    closeDrain: #drainBuffered,
    liveness: #stateChanges,
  ));
  (ingress_peer, db_peer) = biChannel<DbReq, DbResp>(
    aToB: ChannelPolicy(
      topology: #spsc,
      queue: QueueBounds(highWater: 4096, lowWater: 2048, maxBytes: 16 MiB, lowWaterBytes: 8 MiB, overflow: #block),
      start: #buffer(connectTimeout: 5 s),
      closeDrain: #drainBuffered,
      liveness: #stateChanges,
    ),
    bToA: ChannelPolicy(
      topology: #spsc,
      queue: QueueBounds(highWater: 4096, lowWater: 2048, maxBytes: 16 MiB, lowWaterBytes: 8 MiB, overflow: #block),
      start: #buffer(connectTimeout: 5 s),
      closeDrain: #drainBuffered,
      liveness: #stateChanges,
    ),
  );

  // 2. Run all 3 loops concurrently under structured supervision.
  LoopGroup.run(
    onExit: #cancelSiblingsOnError,
    drainGrace: 10 s,
    loops: [
      // Loop 1: File-watcher config reloader (holds ONLY port(Files) + cfg_tx).
      LoopSpec(
        name: "config-watcher",
        config: LoopConfig.serial(),
        sources: [
          SourceSpec.watchFile(tag: #cfg, path: cfg_path, overflow: #coalesce(#latest)),
          SourceSpec.signals(#sig, signals, priority: 100),
        ],
        sinks: [cfg_tx.as_ref()],
        restart: #never,
        drainGrace: 2 s,
        init: () -> (),
        step: (st, env) -> match env.event {
          #data(#cfg, _, delta) -> #batch(st, [#send(cfg_tx, delta)]),
          #data(#sig, _, #signal(#sigterm | #sigint)) -> #stop(exit: 0, drainGrace: 2 s),
          _ -> #continue(st),
        },
      ),
      // Loop 2: DB writer loop (holds ONLY DB socket + db_peer + cfg_subs[0]; restarts with channel handover!).
      LoopSpec(
        name: "db-writer",
        config: LoopConfig.serial(),
        sources: [
          SourceSpec.stream(tag: #req, stream: db_peer.rx, priority: 20),
          SourceSpec.stream(tag: #cfg, stream: cfg_subs[0], priority: 50),
        ],
        sinks: [db_peer.tx.as_ref()],
        restart: #onError(
          reopen: ReopenPolicy(
            maxAttempts: #count(10),
            backoff: #exponential(initial: 100 ms, factor: 2.0, maxDelay: 10 s, jitter: #full),
            frequencyCap: #none,
            resetAfter: 60 s,
            retryOn: #anyFailure,
          ),
          handover: #keepChannels,           // ingress_peer stays open & buffered while db-writer restarts!
        ),
        drainGrace: 5 s,
        init: () -> DbState.connect(db_url),
        step: (st, env) -> match env.event {
          #data(#req, _, req) -> {
            (st2, resp) = st.apply(req);
            #batch(st2, [#send(db_peer.tx, resp)])
          },
          #data(#cfg, _, delta) -> #continue(st.reconfigure(delta)),
          #liveness(#portUnavailable(#req, _, #peerClosed)) -> #stop(exit: 0, drainGrace: 2 s),
          _ -> #continue(st),
        },
      ),
      // Loop 3: HTTP ingress loop (holds ONLY port(Socket) + ingress_peer + cfg_subs[1]).
      LoopSpec(
        name: "http-ingress",
        config: LoopConfig.keyed_per_core(),
        sources: [
          SourceSpec.listen(tag: #accept, addr:, reusePort: true, wait: #registered(#edge)),
          SourceSpec.stream(tag: #dbResp, stream: ingress_peer.rx, priority: 30),
          SourceSpec.stream(tag: #cfg, stream: cfg_subs[1], priority: 50),
          SourceSpec.signals(#sig, signals, priority: 100),
        ],
        sinks: [ingress_peer.tx.as_ref()],
        restart: #never,
        drainGrace: 10 s,
        init: () -> IngressState.empty(),
        step: (st, env) -> match env.event {
          #data(#dbResp, _, resp) -> finish_http_request(st, resp),
          #data(#cfg, _, delta) -> #continue(st.update_routes(delta)),
          #data(#sig, _, #signal(#sigterm | #sigint)) -> #stop(exit: 0, drainGrace: 10 s),
          _ -> handle_ingress_io(st, env, ingress_peer.tx),
        },
      ),
    ],
  )
}
```

---

## 7.11 Deterministic Testing, Diagnostics, and Implementation Layering

### Deterministic Virtual-Time Testing (`TestClockRt` + `MockPortHost`)

Because `EventLoop` reads time strictly through `port(Clock)` and I/O strictly through `libzed.sys.arch` ports, `test with` suites replace the OS reactor with `MockPortHost` + `TestClockRt` (zero real sleeps, zero live sockets):

- **Reconnect & backoff verification:** Script port failures (`#refused`, `#lost`, `#denied`) and advance virtual clock to verify exact exponential delays, jitter bounds, `frequencyCap` throttling, `resetAfter` counter reset, and `#portReopenScheduled` / `#portReopenExhausted` event sequences in microseconds.
- **Keep-alive verification:** Advance virtual clock past `idle + maxMissed * interval` to test `#open -> #degraded(1) -> #degraded(2) -> #closed(#keepAliveTimeout)` transitions deterministically.
- **Backpressure hysteresis verification:** Flood a mock source past `highWater` / `maxBytes`, assert `is_read_armed(source) == false` and `#portBackpressured` delivery, drain to `lowWater`, and assert `is_read_armed(source) == true` and `#portResumed` delivery, verifying `live_objects() == 0 && open_resources() == 0`.
- **Multi-loop start-order & handover verification:** Under deterministic `TestClockRt`, start Loop A before Loop B (verifying `#buffer` FIFO drain and `#waitForPeer` timeout), start Loop B before Loop A (verifying `#channelPending` and immediate `#neverStarted` on dropped `Sink`), inject Loop B failure under `#keepChannels` (verifying zero dropped messages across restart), and verify bit-identical execution between multi-threaded and `S0`-fused single-threaded `--no-threads` builds.

### Compile-Time Diagnostic Catalog

| Code | Condition | Verified Repair Menu |
|---|---|---|
| `E_EVENT_LOOP_BLOCKING_SOURCE_NEEDS_MODE` | Blocking pull or non-`@nonblocking` FFI port attached with `#registered` | Switch to `#blocking(workers: 1)` or `#poll(interval: ...)` |
| `E_EVENT_LOOP_BLOCKING_REQUIRES_THREADS` | `#blocking(...)` used under `--no-threads` or `wasm32` target | Switch to `#registered` or `#poll(interval: ...)` |
| `E_EVENT_LOOP_INVALID_WAIT_MODE` | `interval <= 0 s`, `jitter < 0 s`, `jitter > interval`, or `workers` outside `1..=256` | Supply positive `Duration` / valid bounds |
| `E_EVENT_LOOP_NON_IDEMPOTENT_KEEPALIVE` | `#protocol(probe:, ...)` probe has `writesExternal && !idempotentWrite` | Prove or annotate probe `@idempotentWrite`, or use `#emit` / `#transport` |
| `E_EVENT_LOOP_INVALID_REOPEN_POLICY` | Non-positive `initial`/`delay`/`window`/`resetAfter`, `maxDelay < initial`, or `factor < 1.0` / non-finite | Fix policy domain parameters |
| `E_EVENT_LOOP_CONCURRENT_STATE_MUTATION` | Handler mutates shared loop state `state'` under `#concurrent` | Switch to `#serial`, `#keyed(key:)`, or snapshot/DBSP state |
| `E_EVENT_LOOP_BLOCK_ON_NONPAUSABLE` | `overflow: #block` attached to non-pausing source (UDP, `clock`, `watchFile`/`watchDir`) | Choose `#dropOldest`, `#dropNewest`, or `coalesce(...)` |
| `E_EVENT_LOOP_INVALID_QUEUE_BOUNDS` | `lowWater >= highWater`, `lowWaterBytes >= maxBytes`, `highWater > maxTotalEvents`, or `maxTotalBytes > main @limits(memory:)` under `--strict` | Adjust water marks or loop/memory limits |
| `E_EVENT_LOOP_CHANNEL_DEADLOCK_CYCLE` | Synchronous blocking `sendBlocking` placed on an edge in a `BiChannel` or multi-loop cycle inside `LoopGroup` | Switch to loop-integrated `#send(tx, msg)`, `#trySend`, or a non-blocking `overflow` policy (`#dropOldest` \| `#dropNewest` \| `coalesce`) |
| `E_EVENT_LOOP_CHANNEL_UNOWNED_ENDPOINT` | Channel endpoint created inside `LoopGroup` is neither attached to a `LoopSpec` nor explicitly closed | Attach endpoint to a `LoopSpec` source/sink or drop explicitly |
| `E_EVENT_LOOP_SPSC_CLONE` | Attempting to clone or share a `Sink(T)` whose `ChannelTopology` is `#spsc` | Switch channel `topology:` to `#mpsc` |

### Implementation Sequencing (Prerequisite to Web Server & HttpArena Benchmarks)

1. **Layer 1 — `libzed.sys.arch` OS Multiplexer & Watcher Primitives:** Non-blocking `io_uring`/`epoll` (Linux), `kqueue`/`FSEvents` (macOS), IOCP/`ReadDirectoryChangesW` (Windows), WASI `poll_oneoff`/poll-watcher, `SO_REUSEPORT`, and TCP keep-alive socket options.
2. **Layer 2 — `libzed.sys.event_loop` Reactor Engine, Typed Channels (`Channel` / `BiChannel` / `LoopGroup`) & Static Checker Rules:** Chronological $`O(\log S)`$ merge heap, hierarchical `CLOCK_MONOTONIC` timer wheel, two-tier hysteresis backpressure, keep-alive & reopen supervisor FSM, `#serial`/`#concurrent`/`#keyed` `S0` specialization, bounded SPSC/MPSC/Broadcast `Channel(T)` & duplex `BiChannel(A, B)` with 6-state lifecycle FSM, `LoopGroup` structured supervision + `#keepChannels` handover + compile-time cycle deadlock check + `S0` single-core cooperative fusion, `ZEDRLOG3` replay hooks, and `MockPortHost`/`TestClockRt` test suite (with Core-0 hardware-PMU `1x -> 8x` scaling across source count, channel fan-in/fan-out, and queue depth).
3. **Layer 3 — Live Web Server Engine (`zed/lib/net/server.zed`) & HttpArena Benchmarks:** Bind the existing pure-Zed protocol stack (`http1`, `http2`, `http3`, `tls13`, `websocket`, `grpc`, `router`, `http_arena`) directly onto `EventLoop` (thread-per-core `#keyed` sharding) and execute full HttpArena head-to-head benchmarks.
