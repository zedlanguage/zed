# Event Loops and Multiplexed I/O (Part 2 (§7.10–§7.11))

> **Implementation Status (Post-`v0.0.1` — Planned):** `EventLoop`, `LoopGroup`, `Channel`, `BiChannel`, `libzed.sys.event_loop`, and the `E_EVENT_LOOP_*` diagnostics specified in this chapter are planned post-`v0.0.1` features and are not yet implemented in `crates/` or `zed/selfhost/`.

> **Previous:** [Part 1 (§7.1–§7.9)](./07-event-loops-and-multiplexed-io.md)

## 7.10 End-to-End Examples and Web-Server Architecture

### Example 1 — Multi-Port Service with File Watcher, Keep-Alive, Exponential Reopen, and Liveness Events

<pre><code><b>import</b> libzed.sys.event_loop.{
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

<b>type</b> Tag = <b>#upstream</b> | <b>#config</b> | <b>#sig</b>;

<b>type</b> Ev = <b>#msg</b>(<b>Bytes</b>) | <b>#configChanged</b>(<b>Utf8String</b>) | <b>#signal</b>(Signal);

<b>struct</b> SvcState { upstream_ready: <b>bool</b>, config_rev: <b>int</b>[0..] }

main(m: <b>MainArgs</b>) -&gt; <b>int</b> <b>with</b> handles(<b>#sigint</b>, <b>#sigterm</b>) {
  upstream_spec = SourceSpec(
    tag: <b>#upstream</b>,
    priority: 10,
    wait: <b>#registered</b>(trigger: <b>#level</b>),
    keepAlive: KeepAlivePolicy(
      idle: 15 <b>with</b> <b>units</b>("s"),
      interval: 5 <b>with</b> <b>units</b>("s"),
      maxMissed: 3,
      mode: <b>#protocol</b>(probe: send_ping_idempotent, timeout: 2 <b>with</b> <b>units</b>("s")),
    ),
    onClose: <b>#reopen</b>(
      ReopenPolicy(
        opener: () -&gt; connect("10.0.0.12:5432"),
        maxAttempts: <b>#forever</b>,
        backoff: <b>#exponential</b>(
          initialDelay: 100 <b>with</b> <b>units</b>("ms"),
          factor: 2.0,
          maxDelay: 30 <b>with</b> <b>units</b>("s"),
          jitter: <b>#full</b>,
        ),
        frequencyCap: ReopenFrequencyCap(maxReopens: 10, window: 60 <b>with</b> <b>units</b>("s")),
        resetAfter: 60 <b>with</b> <b>units</b>("s"),
        retryOn: <b>#transientOnly</b>,
        onExhausted: <b>#emit</b>,
      ),
    ),
    liveness: <b>#all</b>,
    queue: QueueBounds(
      highWater: 8192,
      lowWater: 4096,
      maxBytes: 32 <b>with</b> <b>units</b>("MiB"),
      lowWaterBytes: 16 <b>with</b> <b>units</b>("MiB"),
      overflow: <b>#block</b>,
    ),
  );

  cfg_spec = SourceSpec.watchFile(
    tag: <b>#config</b>,
    path: "etc/service.toml",
    priority: 50,
    wait: <b>#registered</b>(trigger: <b>#level</b>),
    onClose: <b>#reopen</b>(
      ReopenPolicy(
        opener: () -&gt; watchFile("etc/service.toml"),
        maxAttempts: 5,
        backoff: <b>#fixed</b>(delay: 500 <b>with</b> <b>units</b>("ms")),
        frequencyCap: <b>#none</b>,
        resetAfter: 10 <b>with</b> <b>units</b>("s"),
        retryOn: <b>#all</b>,
        onExhausted: <b>#terminateLoop</b>(exit: 1),
      ),
    ),
    liveness: <b>#availability</b>,
  );

  sig_spec = SourceSpec.stream(
    tag: <b>#sig</b>,
    stream: m.signals,
    priority: 100,
    onClose: <b>#terminateLoop</b>(exit: 0),
    liveness: <b>#none</b>,
  );

  cfg = LoopConfig(
    dispatch: <b>#serial</b>,
    bounds: LoopBounds.defaults(),
    onEmpty: <b>#terminate</b>(exit: 0),
  );

  EventLoop.run(
    cfg,
    [upstream_spec, cfg_spec, sig_spec],
    SvcState(upstream_ready: <b>false</b>, config_rev: 0),
    (st, env) -&gt; <b>match</b> env.event {
      <b>#liveness</b>(<b>#portAvailable</b>(_, <b>#upstream</b>, _)) -&gt; <b>#continue</b>(
        st <b>with</b> { upstream_ready = <b>true</b> },
      ),
      <b>#liveness</b>(<b>#portUnavailable</b>(_, <b>#upstream</b>, _)) -&gt; <b>#continue</b>(
        st <b>with</b> { upstream_ready = <b>false</b> },
      ),
      <b>#liveness</b>(_) -&gt; <b>#continue</b>(st),
      <b>#data</b>(<b>#config</b>, _, <b>#configChanged</b>(_)) -&gt; <b>#continue</b>(
        st <b>with</b> { config_rev = st.config_rev + 1 },
      ),
      <b>#data</b>(<b>#sig</b>, _, <b>#signal</b>(<b>#sigterm</b> | <b>#sigint</b>)) -&gt; <b>#stop</b>(
        exit: 0,
        drainGrace: 5 <b>with</b> <b>units</b>("s"),
      ),
      <b>#data</b>(<b>#upstream</b>, _, <b>#msg</b>(payload)) -&gt; {
        _ = handle_message(st, payload);
        <b>#continue</b>(st)
      },
      _ -&gt; <b>#continue</b>(st),
    },
  )
}</code></pre>

### Example 2 — Production Web Server Engine (HTTP/1.1, HTTP/2, HTTP/3 + HttpArena)

Zed's live web server engine builds **directly** atop `EventLoop` + the existing pure-Zed protocol stack in [`zed/lib/net/`](../../zed/lib/net/) (`http1.zed`, `http2.zed`, `http3.zed`, `tls13.zed`, `websocket.zed`, `grpc.zed`, `router.zed`, `http_arena.zed`):

<pre><code><i>// Thread-per-core share-nothing HTTP/1.1 + HTTP/2 server using keyed per-connection</i>
<i>// pipelining and zero-copy Perceus rc == 1 buffer reuse.</i>
serve_http(addr: <b>Utf8String</b>, routes: Router, signals: Stream(Signal)) -&gt; <b>int</b> {
  listener = SourceSpec.listen(
    tag: <b>#accept</b>,
    addr:,
    reusePort: <b>true</b>,
    priority: 20,
    wait: <b>#registered</b>(trigger: <b>#edge</b>),
    onClose: <b>#terminateLoop</b>(exit: 1),
    queue: QueueBounds(
      highWater: 4096,
      lowWater: 2048,
      maxBytes: 16 <b>with</b> <b>units</b>("MiB"),
      lowWaterBytes: 8 <b>with</b> <b>units</b>("MiB"),
      overflow: <b>#block</b>,
    ),
  );

  cfg = LoopConfig(
    shards: <b>#perCore</b>,
    dispatch: <b>#keyed</b>(
      <i>// Serial per connection (HTTP/1.1 pipelining), parallel across distinct connections:</i>
      key: ev -&gt; ev.conn_key(),
      maxInFlight: 8192,
      perKeyMaxQueue: 64,
      outputOrder: <b>#arrival</b>,
    ),
    bounds: LoopBounds(
      maxTotalEvents: 131_072,
      lowTotalEvents: 65_536,
      maxTotalBytes: 512 <b>with</b> <b>units</b>("MiB"),
      lowTotalBytes: 256 <b>with</b> <b>units</b>("MiB"),
      maxOpenPorts: 65_536,
      maxBatchPerTick: 64,
    ),
    onEmpty: <b>#terminate</b>(exit: 0),
  );

  EventLoop.run_keyed(
    cfg,
    [listener, SourceSpec.signals(<b>#sig</b>, signals, priority: 100)],
    (conn_st, env) -&gt; <b>match</b> env.event {
      <b>#data</b>(<b>#accept</b>, _, <b>#accepted</b>(conn)) -&gt; <b>#batch</b>(
        conn_st,
        [
          <b>#attach</b>(
            SourceSpec.socket(
              tag: <b>#conn</b>(conn.id),
              socket: conn,
              <b>codec</b>: http1_codec(),  <i>// p::bytes.via(http1_codec) zero-copy framing</i>
              wait: <b>#registered</b>(trigger: <b>#edge</b>),
              keepAlive: KeepAlivePolicy(
                idle: 60 <b>with</b> <b>units</b>("s"),
                interval: 15 <b>with</b> <b>units</b>("s"),
                maxMissed: 3,
                mode: <b>#transport</b>,  <i>// zero userspace wakeups on idle HTTP/1.1 keep-alive!</i>
              ),
              onClose: <b>#removePort</b>,  <i>// detach &amp; Perceus-close just this client socket</i>
              liveness: <b>#none</b>,  <i>// S0 eliminates all per-connection liveness overhead</i>
              queue: QueueBounds(
                highWater: 128,
                lowWater: 64,
                maxBytes: 4 <b>with</b> <b>units</b>("MiB"),
                lowWaterBytes: 2 <b>with</b> <b>units</b>("MiB"),
                overflow: <b>#block</b>,  <i>// slows abusive/pipelining client via TCP zero-window</i>
              ),
            ),
          ),
        ],
      ),
      <b>#data</b>(<b>#conn</b>(cid), sid, <b>#httpReq</b>(req)) -&gt; {
        resp = routes.dispatch(req);  <i>// pure + Perceus rc == 1 in-place response encoding</i>
        <b>if</b> req.close_after {
          <b>#batch</b>(conn_st, [<b>#send</b>(req.reply_port, resp), <b>#detach</b>(sid, drain: <b>true</b>)])
        } <b>else</b> { <b>#batch</b>(conn_st, [<b>#send</b>(req.reply_port, resp)]) }
      },
      <b>#data</b>(<b>#sig</b>, _, <b>#signal</b>(<b>#sigterm</b> | <b>#sigint</b>)) -&gt; <b>#stop</b>(
        exit: 0,
        drainGrace: 10 <b>with</b> <b>units</b>("s"),
      ),
      _ -&gt; <b>#continue</b>(conn_st),
    },
  )
}</code></pre>

### Example 3 — Multi-Loop Concurrent Network (`BiChannel` Ingress <-> DB Writer + Broadcast Config Reloader)

<pre><code><i>// Three concurrent event loops with isolated capabilities, supervised channel handover, and</i>
<i>// provably deadlock-free bidirectional + broadcast communication.</i>
run_service(
  addr: <b>Utf8String</b>,
  cfg_path: Path,
  db_url: <b>Utf8String</b>,
  signals: Stream(Signal),
) -&gt; <b>int</b> {
  <i>// 1. Pre-allocate typed bounded channels before spawning loops (zero start-order races).</i>
  (cfg_tx, cfg_subs): (Sink(ConfigDelta), [Stream(ConfigDelta)]) = channel(
    ChannelPolicy(
      topology: <b>#broadcast</b>(subscribers: 2),
      queue: QueueBounds(
        highWater: 64,
        lowWater: 32,
        maxBytes: 1 <b>with</b> <b>units</b>("MiB"),
        lowWaterBytes: 512 <b>with</b> <b>units</b>("KiB"),
        overflow: <b>#dropOldest</b>,
      ),
      start: <b>#buffer</b>(connectTimeout: <b>#none</b>),
      closeDrain: <b>#drainBuffered</b>,
      liveness: <b>#availability</b>,
    ),
  );
  (ingress_peer, db_peer): (Peer(DbReq, DbResp), Peer(DbResp, DbReq)) = biChannel(
    aToB: ChannelPolicy(
      topology: <b>#spsc</b>,
      queue: QueueBounds(
        highWater: 4096,
        lowWater: 2048,
        maxBytes: 16 <b>with</b> <b>units</b>("MiB"),
        lowWaterBytes: 8 <b>with</b> <b>units</b>("MiB"),
        overflow: <b>#block</b>,
      ),
      start: <b>#buffer</b>(connectTimeout: 5 <b>with</b> <b>units</b>("s")),
      closeDrain: <b>#drainBuffered</b>,
      liveness: <b>#availability</b>,
    ),
    bToA: ChannelPolicy(
      topology: <b>#spsc</b>,
      queue: QueueBounds(
        highWater: 4096,
        lowWater: 2048,
        maxBytes: 16 <b>with</b> <b>units</b>("MiB"),
        lowWaterBytes: 8 <b>with</b> <b>units</b>("MiB"),
        overflow: <b>#block</b>,
      ),
      start: <b>#buffer</b>(connectTimeout: 5 <b>with</b> <b>units</b>("s")),
      closeDrain: <b>#drainBuffered</b>,
      liveness: <b>#availability</b>,
    ),
  );

  <i>// 2. Run all 3 loops concurrently under structured supervision.</i>
  LoopGroup.run(
    onExit: <b>#cancelSiblingsOnError</b>,
    drainGrace: 10 <b>with</b> <b>units</b>("s"),
    loops: [
      <i>// Loop 1: File-watcher config reloader (holds ONLY port(Files) + cfg_tx).</i>
      LoopSpec(
        name: "config-watcher",
        config: LoopConfig.serial(),
        sources: [
          SourceSpec.watchFile(tag: <b>#cfg</b>, path: cfg_path, overflow: <b>#coalesce</b>(<b>#latest</b>)),
          SourceSpec.signals(<b>#sig</b>, signals, priority: 100),
        ],
        sinks: [cfg_tx.as_ref()],
        restart: <b>#never</b>,
        drainGrace: 2 <b>with</b> <b>units</b>("s"),
        init: () -&gt; (),
        step: (st, env) -&gt; <b>match</b> env.event {
          <b>#data</b>(<b>#cfg</b>, _, delta) -&gt; <b>#batch</b>(st, [<b>#send</b>(cfg_tx, delta)]),
          <b>#data</b>(<b>#sig</b>, _, <b>#signal</b>(<b>#sigterm</b> | <b>#sigint</b>)) -&gt; <b>#stop</b>(
            exit: 0,
            drainGrace: 2 <b>with</b> <b>units</b>("s"),
          ),
          _ -&gt; <b>#continue</b>(st),
        },
      ),
      <i>// Loop 2: DB writer (holds ONLY DB socket + db_peer + cfg_subs[0]; supervised channel</i>
      <i>// handover).</i>
      LoopSpec(
        name: "db-writer",
        config: LoopConfig.serial(),
        sources: [
          SourceSpec.stream(tag: <b>#req</b>, stream: db_peer.rx, priority: 20),
          SourceSpec.stream(tag: <b>#cfg</b>, stream: cfg_subs[0], priority: 50),
        ],
        sinks: [db_peer.tx.as_ref()],
        restart: <b>#onError</b>(
          reopen: ReopenPolicy(
            maxAttempts: <b>#count</b>(10),
            backoff: <b>#exponential</b>(
              initialDelay: 100 <b>with</b> <b>units</b>("ms"),
              factor: 2.0,
              maxDelay: 10 <b>with</b> <b>units</b>("s"),
              jitter: <b>#full</b>,
            ),
            frequencyCap: <b>#none</b>,
            resetAfter: 60 <b>with</b> <b>units</b>("s"),
            retryOn: <b>#anyFailure</b>,
          ),
          <i>// ingress_peer stays open &amp; buffered while db-writer restarts!</i>
          handover: <b>#keepChannels</b>,
        ),
        drainGrace: 5 <b>with</b> <b>units</b>("s"),
        init: () -&gt; DbState.connect(db_url),
        step: (st, env) -&gt; <b>match</b> env.event {
          <b>#data</b>(<b>#req</b>, _, req) -&gt; {
            (st2, resp) = st.apply(req);
            <b>#batch</b>(st2, [<b>#send</b>(db_peer.tx, resp)])
          },
          <b>#data</b>(<b>#cfg</b>, _, delta) -&gt; <b>#continue</b>(st.reconfigure(delta)),
          <b>#liveness</b>(<b>#portUnavailable</b>(<b>#req</b>, _, <b>#peerClosed</b>)) -&gt; <b>#stop</b>(
            exit: 0,
            drainGrace: 2 <b>with</b> <b>units</b>("s"),
          ),
          _ -&gt; <b>#continue</b>(st),
        },
      ),
      <i>// Loop 3: HTTP ingress loop (holds ONLY port(Socket) + ingress_peer + cfg_subs[1]).</i>
      LoopSpec(
        name: "http-ingress",
        config: LoopConfig.keyed_per_core(),
        sources: [
          SourceSpec.listen(tag: <b>#accept</b>, addr:, reusePort: <b>true</b>, wait: <b>#registered</b>(<b>#edge</b>)),
          SourceSpec.stream(tag: <b>#dbResp</b>, stream: ingress_peer.rx, priority: 30),
          SourceSpec.stream(tag: <b>#cfg</b>, stream: cfg_subs[1], priority: 50),
          SourceSpec.signals(<b>#sig</b>, signals, priority: 100),
        ],
        sinks: [ingress_peer.tx.as_ref()],
        restart: <b>#never</b>,
        drainGrace: 10 <b>with</b> <b>units</b>("s"),
        init: () -&gt; IngressState.empty(),
        step: (st, env) -&gt; <b>match</b> env.event {
          <b>#data</b>(<b>#dbResp</b>, _, resp) -&gt; finish_http_request(st, resp),
          <b>#data</b>(<b>#cfg</b>, _, delta) -&gt; <b>#continue</b>(st.update_routes(delta)),
          <b>#data</b>(<b>#sig</b>, _, <b>#signal</b>(<b>#sigterm</b> | <b>#sigint</b>)) -&gt; <b>#stop</b>(
            exit: 0,
            drainGrace: 10 <b>with</b> <b>units</b>("s"),
          ),
          _ -&gt; handle_ingress_io(st, env, ingress_peer.tx),
        },
      ),
    ],
  )
}</code></pre>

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
