# Event Loops and Multiplexed I/O (Part 2 (§7.10–§7.11))

> **Implementation Status (Post-`v0.0.1` — Planned):** `EventLoop`, `LoopGroup`, `Channel`, `BiChannel`, `libzed.sys.event_loop`, and the `E_EVENT_LOOP_*` diagnostics specified in this chapter are planned post-`v0.0.1` features and are not yet implemented in `crates/` or `zed/selfhost/`.

> **Previous:** [Part 1 (§7.1–§7.9)](./07-event-loops-and-multiplexed-io.md)

## 7.10 End-to-End Examples and Web-Server Architecture

### Example 1 — Multi-Port Service with File Watcher, Keep-Alive, Exponential Reopen, and Liveness Events

```zed
import libzed.sys.event_loop.{
  BackoffPolicy,
  ClosePolicy,
  DispatchMode,
  EventLoop,
  KeepAlivePolicy,
  LoopAction,
  LoopBounds,
  LoopConfig,
  PortState,
  QueueBounds,
  ReopenFrequencyCap,
  ReopenPolicy,
  SourceSpec,
  WaitMode,
};

type Tag = #upstream | #config | #sig;

type Ev = #msg(Bytes) | #configChanged(Utf8String) | #signal(Signal);

struct SvcState { upstream_ready: bool, config_rev: int[0..] }

main(m: MainArgs) -> int with handles(#sigint, #sigterm) {
  upstream_spec = SourceSpec(
    tag: #upstream,
    priority: 10,
    wait: #registered(trigger: #level),
    keepAlive: KeepAlivePolicy(
      idle: 15 with units("s"),
      interval: 5 with units("s"),
      maxMissed: 3,
      mode: #protocol(probe: send_ping_idempotent, timeout: 2 with units("s")),
    ),
    onClose: #reopen(
      ReopenPolicy(
        opener: () -> connect("10.0.0.12:5432"),
        maxAttempts: #forever,
        backoff: #exponential(
          initialDelay: 100 with units("ms"),
          factor: 2.0,
          maxDelay: 30 with units("s"),
          jitter: #full,
        ),
        frequencyCap: ReopenFrequencyCap(maxReopens: 10, window: 60 with units("s")),
        resetAfter: 60 with units("s"),
        retryOn: #transientOnly,
        onExhausted: #emit,
      ),
    ),
    liveness: #all,
    queue: QueueBounds(
      highWater: 8192,
      lowWater: 4096,
      maxBytes: 32 with units("MiB"),
      lowWaterBytes: 16 with units("MiB"),
      overflow: #block,
    ),
  );

  cfg_spec = SourceSpec.watchFile(
    tag: #config,
    path: "etc/service.toml",
    priority: 50,
    wait: #registered(trigger: #level),
    onClose: #reopen(
      ReopenPolicy(
        opener: () -> watchFile("etc/service.toml"),
        maxAttempts: 5,
        backoff: #fixed(delay: 500 with units("ms")),
        frequencyCap: #none,
        resetAfter: 10 with units("s"),
        retryOn: #all,
        onExhausted: #terminateLoop(exit: 1),
      ),
    ),
    liveness: #availability,
  );

  sig_spec = SourceSpec.stream(
    tag: #sig,
    stream: m.signals,
    priority: 100,
    onClose: #terminateLoop(exit: 0),
    liveness: #none,
  );

  cfg = LoopConfig(dispatch: #serial, bounds: LoopBounds.defaults(), onEmpty: #terminate(exit: 0));

  EventLoop.run(
    cfg,
    [upstream_spec, cfg_spec, sig_spec],
    SvcState(upstream_ready: false, config_rev: 0),
    (st, env) -> match env.event {
      #liveness(#portAvailable(_, #upstream, _)) -> #continue(st with { upstream_ready = true }),
      #liveness(#portUnavailable(_, #upstream, _)) -> #continue(st with { upstream_ready = false }),
      #liveness(_) -> #continue(st),
      #data(#config, _, #configChanged(_)) -> #continue(st with { config_rev = st.config_rev + 1 }),
      #data(#sig, _, #signal(#sigterm | #sigint)) -> #stop(exit: 0, drainGrace: 5 with units("s")),
      #data(#upstream, _, #msg(payload)) -> {
        _ = handle_message(st, payload);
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
// Thread-per-core share-nothing HTTP/1.1 + HTTP/2 server using keyed per-connection pipelining and zero-copy
// Perceus rc == 1 buffer reuse.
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
      maxBytes: 16 with units("MiB"),
      lowWaterBytes: 8 with units("MiB"),
      overflow: #block,
    ),
  );

  cfg = LoopConfig(
    shards: #perCore,
    dispatch: #keyed(
      // Serial per connection (HTTP/1.1 pipelining), parallel across distinct connections:
      key: ev -> ev.conn_key(),
      maxInFlight: 8192,
      perKeyMaxQueue: 64,
      outputOrder: #arrival,
    ),
    bounds: LoopBounds(
      maxTotalEvents: 131_072,
      lowTotalEvents: 65_536,
      maxTotalBytes: 512 with units("MiB"),
      lowTotalBytes: 256 with units("MiB"),
      maxOpenPorts: 65_536,
      maxBatchPerTick: 64,
    ),
    onEmpty: #terminate(exit: 0),
  );

  EventLoop.run_keyed(
    cfg,
    [listener, SourceSpec.signals(#sig, signals, priority: 100)],
    (conn_st, env) -> match env.event {
      #data(#accept, _, #accepted(conn)) -> #batch(
        conn_st,
        [
          #attach(
            SourceSpec.socket(
              tag: #conn(conn.id),
              socket: conn,
              codec: http1_codec(),  // p::bytes.via(http1_codec) zero-copy framing
              wait: #registered(trigger: #edge),
              keepAlive: KeepAlivePolicy(
                idle: 60 with units("s"),
                interval: 15 with units("s"),
                maxMissed: 3,
                mode: #transport,  // zero userspace wakeups on idle HTTP/1.1 keep-alive!
              ),
              onClose: #removePort,  // detach & Perceus-close just this client socket
              liveness: #none,  // S0 eliminates all per-connection liveness overhead
              queue: QueueBounds(
                highWater: 128,
                lowWater: 64,
                maxBytes: 4 with units("MiB"),
                lowWaterBytes: 2 with units("MiB"),
                overflow: #block,  // slows abusive/pipelining client via TCP zero-window
              ),
            ),
          ),
        ],
      ),
      #data(#conn(cid), sid, #httpReq(req)) -> {
        resp = routes.dispatch(req);  // pure + Perceus rc == 1 in-place response encoding
        if req.close_after {
          #batch(conn_st, [#send(req.reply_port, resp), #detach(sid, drain: true)])
        } else { #batch(conn_st, [#send(req.reply_port, resp)]) }
      },
      #data(#sig, _, #signal(#sigterm | #sigint)) -> #stop(exit: 0, drainGrace: 10 with units("s")),
      _ -> #continue(conn_st),
    },
  )
}
```

### Example 3 — Multi-Loop Concurrent Network (`BiChannel` Ingress <-> DB Writer + Broadcast Config Reloader)

```zed
// Three concurrent event loops with isolated capabilities, supervised channel handover, and provably
// deadlock-free bidirectional + broadcast communication.
run_service(addr: Utf8String, cfg_path: Path, db_url: Utf8String, signals: Stream(Signal)) -> int {
  // 1. Pre-allocate typed bounded channels before spawning any loop (zero start-order races).
  (cfg_tx, cfg_subs): (Sink(ConfigDelta), [Stream(ConfigDelta)]) = channel(
    ChannelPolicy(
      topology: #broadcast(subscribers: 2),
      queue: QueueBounds(
        highWater: 64,
        lowWater: 32,
        maxBytes: 1 with units("MiB"),
        lowWaterBytes: 512 with units("KiB"),
        overflow: #dropOldest,
      ),
      start: #buffer(connectTimeout: #none),
      closeDrain: #drainBuffered,
      liveness: #availability,
    ),
  );
  (ingress_peer, db_peer): (Peer(DbReq, DbResp), Peer(DbResp, DbReq)) = biChannel(
    aToB: ChannelPolicy(
      topology: #spsc,
      queue: QueueBounds(
        highWater: 4096,
        lowWater: 2048,
        maxBytes: 16 with units("MiB"),
        lowWaterBytes: 8 with units("MiB"),
        overflow: #block,
      ),
      start: #buffer(connectTimeout: 5 with units("s")),
      closeDrain: #drainBuffered,
      liveness: #availability,
    ),
    bToA: ChannelPolicy(
      topology: #spsc,
      queue: QueueBounds(
        highWater: 4096,
        lowWater: 2048,
        maxBytes: 16 with units("MiB"),
        lowWaterBytes: 8 with units("MiB"),
        overflow: #block,
      ),
      start: #buffer(connectTimeout: 5 with units("s")),
      closeDrain: #drainBuffered,
      liveness: #availability,
    ),
  );

  // 2. Run all 3 loops concurrently under structured supervision.
  LoopGroup.run(
    onExit: #cancelSiblingsOnError,
    drainGrace: 10 with units("s"),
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
        drainGrace: 2 with units("s"),
        init: () -> (),
        step: (st, env) -> match env.event {
          #data(#cfg, _, delta) -> #batch(st, [#send(cfg_tx, delta)]),
          #data(#sig, _, #signal(#sigterm | #sigint)) -> #stop(exit: 0, drainGrace: 2 with units("s")),
          _ -> #continue(st),
        },
      ),
      // Loop 2: DB writer (holds ONLY DB socket + db_peer + cfg_subs[0]; supervised channel handover).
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
            backoff: #exponential(
              initialDelay: 100 with units("ms"),
              factor: 2.0,
              maxDelay: 10 with units("s"),
              jitter: #full,
            ),
            frequencyCap: #none,
            resetAfter: 60 with units("s"),
            retryOn: #anyFailure,
          ),
          handover: #keepChannels,  // ingress_peer stays open & buffered while db-writer restarts!
        ),
        drainGrace: 5 with units("s"),
        init: () -> DbState.connect(db_url),
        step: (st, env) -> match env.event {
          #data(#req, _, req) -> {
            (st2, resp) = st.apply(req);
            #batch(st2, [#send(db_peer.tx, resp)])
          },
          #data(#cfg, _, delta) -> #continue(st.reconfigure(delta)),
          #liveness(#portUnavailable(#req, _, #peerClosed)) -> #stop(exit: 0, drainGrace: 2 with units("s")),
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
        drainGrace: 10 with units("s"),
        init: () -> IngressState.empty(),
        step: (st, env) -> match env.event {
          #data(#dbResp, _, resp) -> finish_http_request(st, resp),
          #data(#cfg, _, delta) -> #continue(st.update_routes(delta)),
          #data(#sig, _, #signal(#sigterm | #sigint)) -> #stop(exit: 0, drainGrace: 10 with units("s")),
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
| `E_EVENT_LOOP_INVALID_REOPEN_POLICY` | Non-positive `initialDelay`/`delay`/`window`/`resetAfter`, `maxDelay < initialDelay`, or `factor < 1.0` / non-finite | Fix policy domain parameters |
| `E_EVENT_LOOP_CONCURRENT_STATE_MUTATION` | Handler mutates shared loop state `state'` under `#concurrent` | Switch to `#serial`, `#keyed(key:)`, or snapshot/DBSP state |
| `E_EVENT_LOOP_BLOCK_ON_NONPAUSABLE` | `overflow: #block` attached to non-pausing source (UDP, `clock`, `watchFile`/`watchDir`) | Choose `#dropOldest`, `#dropNewest`, or `coalesce(...)` |
| `E_EVENT_LOOP_INVALID_QUEUE_BOUNDS` | `lowWater >= highWater`, `lowWaterBytes >= maxBytes`, `highWater > maxTotalEvents`, or `maxTotalBytes > main @limits(memory:)` under `--strict` | Adjust water marks or loop/memory limits |
| `E_EVENT_LOOP_CHANNEL_DEADLOCK_CYCLE` | Synchronous blocking `sendBlocking` placed on an edge in a `BiChannel` or multi-loop cycle inside `LoopGroup` | Switch to loop-integrated `#send(tx, msg)`, `#trySend`, or a non-blocking `overflow` policy (`#dropOldest` \| `#dropNewest` \| `coalesce`) |
| `E_EVENT_LOOP_CHANNEL_UNOWNED_ENDPOINT` | Channel endpoint created inside `LoopGroup` is neither attached to a `LoopSpec` nor explicitly closed | Attach endpoint to a `LoopSpec` source/sink or drop explicitly |
| `E_EVENT_LOOP_SPSC_CLONE` | Attempting to clone or share a `Sink(T)` whose `ChannelTopology` is `#spsc` | Switch channel `topology:` to `#mpsc` |

### Implementation Sequencing (Prerequisite to Web Server & HttpArena Benchmarks)

1. **Layer 1 — `libzed.sys.arch` OS Multiplexer & Watcher Primitives:** Non-blocking `io_uring`/`epoll` (Linux), `kqueue`/`FSEvents` (macOS), IOCP/`ReadDirectoryChangesW` (Windows), WASI `poll_oneoff`/poll-watcher, `SO_REUSEPORT`, and TCP keep-alive socket options.
2. **Layer 2 — `libzed.sys.event_loop` Reactor Engine, Typed Channels (`Channel` / `BiChannel` / `LoopGroup`) & Static Checker Rules:** Chronological $`O(\log S)`$ merge heap, hierarchical `CLOCK_MONOTONIC` timer wheel, two-tier hysteresis backpressure, keep-alive & reopen supervisor FSM, `#serial`/`#concurrent`/`#keyed` `S0` specialization, bounded SPSC/MPSC/Broadcast `Channel(T)` & duplex `BiChannel(A, B)` with 6-state lifecycle FSM, `LoopGroup` structured supervision + `#keepChannels` handover + compile-time cycle deadlock check + `S0` single-core cooperative fusion, `ZEDRLOG3` replay hooks, and `MockPortHost`/`TestClockRt` test suite (with Core-0 hardware-PMU `1x -> 8x` scaling across source count, channel fan-in/fan-out, and queue depth).
3. **Layer 3 — Live Web Server Engine (`libzed.net.server` in `zed/lib/net/`) & HttpArena Benchmarks:** Bind the existing pure-Zed protocol stack (`http1`, `http2`, `http3`, `tls13`, `websocket`, `grpc`, `router`, `http_arena`) directly onto `EventLoop` (thread-per-core `#keyed` sharding) and execute full HttpArena head-to-head benchmarks.
