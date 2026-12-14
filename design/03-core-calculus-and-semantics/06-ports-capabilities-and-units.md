# 6. Ports, Capabilities, Stores, and Compilation Units

This chapter specifies Zed's boundary to the outside world: port purity and
determinism, push vs pull ports, `IoReason`, filesystem and process semantics,
`main` resource limits and signal takeover, commutation and seeded PRNG rules,
logging, stored collections and schema agreement, bounded queues and overflow
policies, and compilation units with content-address pinning and capability
grants.

---

## 6.1 Ports, Purity, Commit Strength, and the Determinism Contract

**Normative.** **Ports are the only outside world.** Purity in Zed is
structural: no hidden ambient state exists, and every interaction with external
state — standard I/O, files, clocks, OS entropy, sockets, child processes,
databases, foreign libraries, and `log` pushes — is a `port` operation. Every
value read from an input port carries the prelude taint `#untrusted`.

### Implicit External-Effect Facts (`readsExternal` and `writesExternal`)

**Normative.** The type checker automatically infers two transitive external-effect facts on every expression, block, function, method, and closure — requiring zero user annotations and exposed as compiler-inferred implicit facts (`::readsExternal` and `::writesExternal`):

- **`readsExternal`:** `true` iff the expression/callable directly reads from an external push or pull port (`m.stdin`, `main::files[p]`, `fs::dir[p]`, `m.env`, `main::args`, `now()`, `wallTime()`, `systemZone()`, `randomBytes(n)`, `clock(...)`, `listen(...)`, `connect(...)`, store reads, foreign calls) OR transitively calls code carrying `readsExternal`.
- **`readsOrderDependentExternal` (refining `readsExternal` for concurrent evaluation and `&&&` / `|||`):** `readsExternal` is refined into **order-independent external reads** (`orderIndependentRead`: `#all` read-only ports such as process-immutable `main::args` and snapshot `m.env`, stateless OS entropy `randomBytes(n)`, and read-only ports/foreign functions explicitly declared `with orderIndependent()` / `commutes(#interchangeable)` **excluding** clocks) versus **order-dependent external reads** (`readsOrderDependentExternal`: stateful streams `m.stdin`, sockets, child `stdout`/`stderr`, clocks `now()`/`wallTime()`/`systemZone()`/`clock(...)`, mutable `main::files`/`fs::dir`/`store` reads, and unannotated `@foreign` reads).
- **Unified Concurrent External-Effect Ordering Discipline (Normative — ALL Operators, Calls, Constructors & Blocks):** Because Zed evaluates expressions and statements in **data-dependency (lazy/pull) order** and is free to evaluate unordered sibling operands in parallel — across **any** multi-operand operator (`x + y`, `a * b`, `a == b`, `a ++ b`), call (`f(x, y)`), constructor (`(x, y)`, `{ a: x, b: y }`, `[x, y]`), or independent block bindings (`x = readPort(); y = readPort(); z = x + y;`) — the checker traces the full **unforced backward demand cone** $`\text{DemandCone}(P_i)`$ of every sibling path (`O(V + E)` memoized over the region's data-dependency + `@after` DAG):
  1. **General concurrent paths (`E_CONCURRENT_EXTERNAL_EFFECT`):** Two unordered sibling paths $`P_i, P_j`$ (no transitive data dependency or `@after(...)` edge ordering one before the other) **MUST NOT** both reach `writesExternal`, **MUST NOT** both reach `readsOrderDependentExternal`, and **MUST NOT** pair `writesExternal` against `readsOrderDependentExternal` (unless every pair of accesses is statically proved to commute under §6.6, e.g. `#all`, `#keypath` stream pushes in a block, or `#distinctKeys` with proved-distinct keys). In particular, `x = readPort(); y = readPort(); z = x + y;` is **statically rejected** even though the reads were hoisted to earlier lines, because lazy/pull evaluation leaves `x` and `y` unordered across `+`; sequencing `y = @after(x) readPort();` establishes a strict order `x ≺ y` and makes `z = x + y;` valid (since `+` never cancels an operand). The diagnostic **MUST** explain that concurrent operands may execute in race-dependent order causing unpredictable side effects or indeterminate downstream behavior, render both demand traces, and offer `@after(...)` sequencing.
  2. **Parallel temporal short-circuit (`&&&` / `|||`: `E_PAR_BOOL_WRITES_EXTERNAL`, `E_PAR_BOOL_ORDER_DEPENDENT_READ`):** Because `&&&` and `|||` additionally **cancel** sibling tasks in time when another branch short-circuits, **no** unforced node in $`\text{DemandCone}(e_i)`$ of **any** single operand `e_i` may carry `writesExternal` or `readsOrderDependentExternal` — stopping backward demand tracing only at strict pre-evaluation boundaries (strict function/wave inputs or an explicit `@after(...)` barrier on the `&&&`/`|||` expression itself, e.g., `@after(y) (f(x) &&& f(y))`). Diagnostics explain both the race hazard and the mid-flight cancellation hazard, render the demand trace chain, and offer sequential `&&`/`||` or explicit `@after(...)` pre-forcing.
  3. **Post-specialization check:** Both rules run after `CompileDag` specialization quiescence ([Part V, 02 §2.10](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md#210-call-site-polyvariant-specialization-canonical-post-fold-deduplication-and-quiescent-fact-wave-propagation)), so dead branches pruned at a call site (`maybeLog(false)`) never trigger false rejections.
- **`writesExternal`:** `true` iff the expression/callable directly writes to or mutates external state via a port (`p <- e;`, `m.stdout <- ...`, `m.stderr <- ...`, `log <- ...`, `fs[p] <- ...`, `fs::dir[p] <- ...`, store writes/commits/rollbacks, `spawn`/`run`, `connect`/`listen` external resource creation, non-pure `@foreign` calls) OR transitively calls code carrying `writesExternal`.
- **Transitive call-graph & higher-order inheritance (`O(V + E)`):** Computed as a monotone least fixpoint over call-graph SCCs (Tarjan SCC). Function and closure types propagate their inferred `(readsExternal, writesExternal)` summary to callers; pure higher-order combinators (`map`, `where`, `foldl`, etc.) inherit the effect summary of their supplied function arguments.
- **Path-sensitive dead-branch exclusion & call-site polyvariant specialization:** `readsExternal` and `writesExternal` **never** propagate across control-flow boundaries statically proved unreachable (via compile-time constants, occurrence/domain narrowing, or `GuardSelect` dead-arm pruning inside `CompileDag`; see [Interleaved Check–PE DAG §2.5 & §2.10](../05-compilation-and-runtime/02-interleaved-check-pe-dag.md#210-call-site-polyvariant-specialization-canonical-post-fold-deduplication-and-quiescent-fact-wave-propagation)). Effect summaries are evaluated **per specialized call site** once upstream partial evaluation and transitive call-graph specialization reach quiescence:
  ```zed
  maybeLog(debug: bool, msg: Utf8String) {
    if debug {
      m.stdout <- msg;
    };
  }

  pureCaller() -> int {
    maybeLog(false, "ignored");  // Specialized `maybeLog[false]` prunes the write arm: !writesExternal!
    42
  }

  ioCaller(m: MainArgs) {
    maybeLog(true, "started");  // Specialized `maybeLog[true]` keeps the write arm: writesExternal!
  }
  ```
  Two call sites whose specializations fold to the same control flow and residual code share a single deduplicated `CanonicalSpecId` via post-fold α-invariant hashing (`CanonicalSpecHash`), with zero duplicated codegen. Inside `@cryptosafe`, branches conditioned on secret values execute branchlessly via `ctselect` and are excluded only when the condition is a non-secret compile-time constant.
- **Unification with purity and dead-block rejection:** A callable, specialization, or region is structurally **pure** iff `!readsExternal && !writesExternal`. A functionally empty (Form 0) block outside enclosing-loop/stream state/control effects (`break;`, `emit`, `x' =`, `x*.m()`) **MUST** carry `writesExternal` (`readsExternal` alone does not suffice) or it is statically rejected (`E_DEAD_EFFECTLESS_BLOCK`; see [Values and Equality — Blocks](./02-values-and-equality.md#blocks-exposed-bindings-local-masking-and-return)). When `GuardSelect` or call-site specialization prunes an effectful branch of a well-formed conditional (`if (DEBUG) { m.stdout <- msg; };` or `maybeLog(false)`), the specialized site elides cleanly to a pure no-op (`!writesExternal`) without falsely rejecting the well-formed conditional or callee as `E_DEAD_EFFECTLESS_BLOCK`.

### Commit Strength and Acknowledgments

Output ports declare their durability and atomicity along two capability axes:

- **`#transactional`:** Wave-atomic batches — a failed wave is completely
  hidden from external observers.
- **`#idempotent(key)`:** Per-key writes are retry-safe, but a crash between
  distinct keys in one wave may expose a partial batch.
- **`#raw`:** At-least-once streaming sinks (terminals, sockets, `stderr`)
  where an emitted prefix cannot be retracted.

Every push `out <- v` evaluates to an **acknowledgment** (`K -> #ok |
#ioError(...)`, plus `#timeout` when the port declares `@timeout(d)` and `#full`
under `#full` overflow policy). Binding `ack = out <- v;` lets the program
inspect the result; an **unread** failing acknowledgment bubbles out of its
enclosing block as that block's value (choosing the first failure in keypath
order if several fail), unless the port declares `with failure(#abortWave)`.
An unhandled failure reaching `main` aborts the wave without committing and
exits with status `1`. `@after(a)` uses `a`, so if `a` fails, the dependent
statement skips its port operation and propagates `a`'s failure.

### Determinism Contract

**Normative.** Zed programs are **internally deterministic**: given fixed
inputs (including wave-stamped push-port arrivals and recorded pull-port
answers), every execution produces identical outputs and observable structure
at any core count. Nondeterminism is confined strictly to an enumerated list:

1. Arrival order at push ports (made explicit by wave stamps, including timeout
   races, coalescing, `::batches` boundaries, overflow drops, and `#late` audio
   blocks).
2. Output interleaving at ports explicitly declaring `with order(#wave)` or
   `with order(#arrival)`.
3. Ordering between operations on the same underlying file reached through two
   different filesystem paths (e.g., via symbolic links).
4. Order and overlap of unordered `spawn`/`run` child starts and external
   changes those processes make.
5. Which call receives which answer on a foreign library explicitly declared
   `with commutes(#interchangeable)` (each answer is recorded under its call's
   keypath for exact `zedc replay`).
6. Resource exhaustion (OOM or limit races).
7. Explicitly declared `unordered` reductions.
8. Absorbing-Boolean versus unhandled-failure-atom winner order in parallel temporal short-circuit expressions (`&&&` / `|||`) when one or more operands carry unhandled loose failure atoms (failure-free `bool` operands have zero nondeterminism).

As-observed log lines sit outside program values. `@assume` waivers bypass a
proof obligation and forfeit cross-build guarantees if false; NaN payloads are
canonicalized, and there is no undefined behavior anywhere in Zed outside false
foreign-code assertions.

---

## 6.2 Push Ports, Pull Ports, and `IoReason`

**Normative.** Every input port is either a **push port** or a **pull port**,
determined solely by its type:

- **Push port (`Stream(T)`):** Entries arrive from outside (`m.stdin`,
  `m.signals`, socket `input`, `listen(addr)`, child `p.stdout`/`p.stderr`,
  `clock(period:)`, input devices, datagram sockets). Each arriving entry
  starts a wave with the next outermost wave coordinate; nested streams nest
  wave coordinates. Event classes (`priority`, `coalesce`, `cancel`) and
  non-pausing overflow policies apply **only** to push ports.
- **Pull port (any non-`Stream` port):** Queried on demand by the program
  (`main::files`, `m.env`, `main::args`, store lookups, foreign calls,
  `randomBytes(n)`, `now()`, `wallTime()`, `systemZone()`). Pull ports start no
  wave; reads run inside the demanding wave and are recorded by keypath for
  replay.

### Prelude Port Constructors and Last-Use Release

Ports other than `main`'s fields and top-level stores/peers are opened by
prelude constructors and released automatically at their last use (the same
ownership rule as foreign `with release(f)` handles):

| Constructor | Result | Last-Use Action | Grant Kind |
|---|---|---|---|
| `now()` | `Instant` (`CLOCK_BOOTTIME` vDSO) | None | `port(Clock)` |
| `wallTime()` | Calendar `Timestamp` (`CLOCK_REALTIME`) | None | `port(Clock)` |
| `systemZone()` | `Zone \| #notFound` | None | `port(Clock)` |
| `clock(period: d)` | `Stream(Instant)` | Stops timer | `port(Clock)` |
| `randomBytes(n)` (`n` in `B`) | `Bytes \| #ioError` (OS entropy) | None | `port(Random)` |
| `seededRandom(seed: s)` | Keypath-keyed PRNG (`r.bytes`, `r.below`) | None | None needed |
| `spawn(argv)` / `run(argv)` | `Process` / `{ stdout, stderr, status }` | Stops & reaps child | `port(Process)` |
| `connect(address)` | `{ input: Stream(u8), output: Stream(u8) }` | Closes socket | `port(Socket)` |
| `listen(address)` | `Stream({ input, output })` | Closes listener | `port(Socket)` |
| `readLine()` | `Utf8String \| () \| #permissionDenied \| #invalidUtf8 \| #ioError \| #timeout` | None (`()` on EOF) | `stdio` |
| `readStdinBytes(limit)` | `Bytes \| #permissionDenied \| #invalidLimit \| #ioError \| #timeout` | None (`limit >= 0` raw byte cap) | `stdio` |
| `readFile(path)` / `writeFile(path, text)` | `Utf8String \| #notFound \| ...` / `() \| #permissionDenied \| ...` | Closes FD before return (`PortCaps` path-checked) | `port(Files)` (`fs`) |
| `readBytes(path)` / `readFileBytes(path)` | `Bytes \| #notFound \| #permissionDenied \| #ioError \| #timeout` | Closes FD before return (raw binary, zero UTF-8 transcoding) | `port(Files)` (`fs`) |
| `writeBytes(path, data)` / `writeFileBytes(path, data)` | `() \| #permissionDenied \| #ioError \| #timeout` | Closes FD before return (raw binary `Bytes`) | `port(Files)` (`fs`) |
| `fileExists(path)` / `readDir(path)` | `bool \| ...` / `[Utf8String] \| #notFound \| ...` | Closes dir FD (`readDir` sorted canonically) | `port(Files)` (`fs`) |
| `pmu_open()` | `int[1..] \| #pmuUnavailable` | Closes PMU FD on `RtContext` drop | `port(Pmu)` (`pmu`, `bench`) |
| `pmu_start(h)` | `() \| #pmuUnavailable` | None (`O(1)`, zero-alloc) | `port(Pmu)` (`pmu`, `bench`) |
| `pmu_stop_read(h)` | `int[0..] \| #pmuUnavailable \| #pmuMultiplexed` | None (fails closed on multiplexing) | `port(Pmu)` (`pmu`, `bench`) |
| `pmu_close(h)` | `() \| #pmuUnavailable` | Idempotent handle close | `port(Pmu)` (`pmu`, `bench`) |
| `heap_alloc_bytes()` | `int[0..] \| #pmuUnavailable` | None (cumulative `RtHeap` bytes) | `port(Pmu)` (`pmu`, `bench`) |
| `heap_live_objects()` | `int[0..] \| #pmuUnavailable` | None (current live RC objects) | `port(Pmu)` (`pmu`, `bench`) |

### Capability-Gated Hardware PMU / Bench Port (`port(Pmu)`)

**Normative.** Pure-Zed scaling benchmarks (`zedc bench` and `zedc test --bench [--require-pmu]`) measure hardware retired-instruction counts and exact `RtHeap` allocation counts through the six capability-gated `port(Pmu)` primitives above (`crates/zed-rt/src/pmu_port.rs`, `crates/zed-check/src/prelude_seed.rs`; manifest aliases `pmu` and `bench` canonicalize to `port(Pmu)` in `crates/zed-resolve/src/manifest.rs::Capability::canonical`):

1. **Strict purity and `@cryptosafe` isolation:** Every `port(Pmu)` call carries `readsExternal`/`writesExternal` (with `pmu_close` carrying `idempotentWrite: true`) and is **statically rejected** inside `@pure`, `@cryptosafe`, or pure SCCs (`crates/zed-check/src/order_facet/scc_policy.rs`), ensuring user application code never observes ambient microarchitectural counters without an explicit `port(Pmu)` grant.
2. **Linux `perf_event_open` & fail-closed multiplexing guard:** `pmu_open()` opens a hardware retired-instructions counter (`PERF_TYPE_HARDWARE` / `PERF_COUNT_HW_INSTRUCTIONS`, `exclude_kernel = 1`, `exclude_hv = 1`, `PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING`) behind a generational handle slot owned by `RtContext::pmu` (bounded at `MAX_OPEN_PMU_HANDLES = 64`; all open FDs close automatically on `RtContext` drop). `pmu_stop_read(h)` fails closed with `#pmuMultiplexed` whenever `time_running == 0 || time_running != time_enabled`, and any missing capability, invalid handle, or unsupported host returns `#pmuUnavailable`.
3. **Deterministic replay & testing:** `ScriptedPmuPlan` provides a deterministic test double feeding exact scripted readings, `#pmuUnavailable`, or `#pmuMultiplexed` outcomes for `zed-kernel`, JIT, and replay verification without requiring kernel PMU permissions.

### Canonical `IoReason` Atom Family

Every port I/O failure carries `#ioError(op: Utf8String, path: Utf8String, why: IoReason, text: Utf8String)` with closed prelude union:

```zed
type IoReason = #notFound
  | #notAFile
  | #notADirectory
  | #denied
  | #exists
  | #busy
  | #noSpace
  | #limit
  | #tooLarge
  | #badName
  | #notExecutable
  | #refused
  | #unreachable
  | #lost
  | #deviceError
  | #unsupported
  | #other(code: int);
```

- **Retryable by `retry`:** `#busy`, `#limit`, `#refused`, `#unreachable`,
  `#lost`. All other reasons are non-transient and not retried automatically.
- **No `#interrupted`:** The OS layer automatically retries `EINTR`-interrupted
  syscalls (never repeating `close`) and surfaces deadline cancellation as
  `#timeout`; `EINTR` or `EBADF`/`EFAULT` leaking out is an internal runtime
  fault.
- **Durability and close failures:** `#ok` from a file write guarantees the OS
  accepted all bytes and `close` succeeded (late NFS `ENOSPC`/`EIO` on `close`
  surfaces as the write's `#ioError`, never `#ok`). `main::files with durable()`
  adds `fsync` on file and parent directory before `#ok`. At program exit, the
  runtime flushes and closes `stdout` (fd 1) then `stderr` (fd 2): a close
  failure on `stdout` reports to `stderr` and turns exit status `0` into `1`
  (preserving any nonzero status from `main`).

---

## 6.3 Filesystem Operations (`main::files`, `fs::dir`, `#delete`)

**Normative.** `main::files` has type `Files = Path ->? Utf8String | #ioError`
(yielding `Utf8String | #ioError | #notFound | #badEncoding` through
`utf8Text()`), with raw byte view `fs::bytes[path] : Bytes | #ioError | #notFound`.

- **Directory listing (`fs::dir[path]`):** Returns
  `(Utf8String -> FileKind) | #ioError | #notFound` where
  `type FileKind = #file | #dir | #link | #other;` (`fs::bytes::dir[path]`
  keys by `U8String` for non-UTF-8 filenames).
  - Always reads the directory once per wave and **sorts entries
    deterministically in UTF-8 / code-point order** (`O(n log n)`), never
    exposing raw OS `readdir` order; excludes `.` and `..`; never follows
    symlinks (`AT_SYMLINK_NOFOLLOW`). Invalid UTF-8 names fail `fs::dir` with
    `#ioError(why: #badName)` (escaped in `text`).
- **Directory mutations (`fs::dir[path] <- DirEdit`):**
  `type DirEdit = #create | #createParents | #remove | #removeTree;`.
  - Never follows a symlink at the final path component. `#removeTree` walks
    using descriptor-relative `openat(..., O_NOFOLLOW | O_DIRECTORY)` and
    `unlinkat` (Windows handle with `FILE_FLAG_OPEN_REPARSE_POINT`), preventing
    symlink-replacement TOCTOU races; fails `#notFound` if missing.
  - Ordered against operations on `path`, paths under `path`, and parent
    `fs::dir` (requiring `@after` or data dependency).
- **Binary filesystem builtins (`fs.readBytes` / `fs.writeBytes`, `crates/zed-check/src/prelude_seed_ports.rs`, `crates/zed-rt/src/abi_ports.rs`):**
  Alongside UTF-8 `readFile`/`writeFile` and the `fs::bytes[path]` view, the prelude port interface provides `readBytes(path)` / `readFileBytes(path)` (returning `Bytes | #notFound | #permissionDenied | #ioError | #timeout` via `OP_FS_READ_BYTES` / `zed_rt_port_file_read_bytes`) and `writeBytes(path, data)` / `writeFileBytes(path, data)` (returning `() | #permissionDenied | #ioError | #timeout` via `OP_FS_WRITE_BYTES` / `zed_rt_port_file_write_bytes`), enabling lossless ELF, object, archive, and wire-format I/O without UTF-8 transcoding. Both reuse `PortCaps.read_paths` / `PortCaps.write_paths` (`--allow-read` / `--allow-write` on `zedc run`, `port(Files)` in `zed.manifest`), enforce `RtHeap` memory budgets on reads, and preserve 4-way differential parity (`zed-kernel` == JIT == standalone AOT ELF) and `ZEDRLOG3` replay fidelity.
- **File removal (`fs[path] <- #delete` / `fs::bytes[path] <- #delete`):**
  Removes a regular file or symlink (never its target; clears read-only
  attribute on Windows); returns `#notFound` if absent and `#notAFile` on a
  directory.

---

## 6.4 `main` Entry Point, Resource Limits, and Signals

**Normative.** Every executable program starts at `main(m: MainArgs) -> int` (where `MainArgs` is a shadowable prelude structural record seeded in `crates/zed-check/src/prelude_seed.rs::make_main_args_type`):

```zed
struct MainArgs {
  args: [Utf8String],
  stdin: [Utf8String],
  stdout: [Utf8String],
  stderr: [Utf8String],
  env: Map(Utf8String, Utf8String),
}
```

- **CLI arguments & raw UTF-8 stdio (`crates/zed-codegen/src/{obj_emit_main,rt_cli}.rs`, `crates/zed-check/src/elab/block_elab/stdio_push.rs`, `crates/zed-driver/src/oracle_cli.rs`):**
  - **Live in standalone AOT, JIT, and `zed-kernel`:** `m.args: [Utf8String]` receives POSIX `argc`/`argv` with program name `argv[0]` at `m.args[0]` and user arguments at `m.args[1..]` (every argument is validated as UTF-8 before invoking `main`; null pointers or invalid UTF-8 release partial allocations cleanly and exit with status `2`). `m.stdout <- out;` and `m.stderr <- err;` lower through linear `ZirType::State(port)` `PortOp::Push` calls and write **raw UTF-8 bytes** directly to `stdout`/`stderr` without `str:` wrapper formatting (flushing both streams before process exit).
  - **Seeded / reserved fields:** `m.stdin` (`[Utf8String]`), `m.env` (`Map(Utf8String, Utf8String)`), and the record slots for `m.stdout`/`m.stderr` are seeded with empty defaults in `build_main_args_record` (stdio writes flow through `m.stdout <-` / `m.stderr <-` push ports).
- **Signature & exit-code mapping (`finish_aot_result`):** `main` may omit its parameter (`main()`) or `-> int`. Returned values map deterministically across `zed-kernel`, JIT, and standalone AOT ELF:
  - `Unit` (returning nothing) -> exit `0`;
  - `int` (`n`) -> exit `n` (portable process statuses lie in `0..=255`);
  - Unhandled failure atom (`#atom`) -> exit `1` (also reserved for `stdout`/`stderr` close failure);
  - Invalid UTF-8 `argv`, null `argv` slot, CLI usage failure, or runtime allocation/leak error -> exit `2`;
  - Stack overflow, OOM, or exceeded `main` resource limit -> reserved exit `3`.
- **`main` is never callable or a value:** Calls `main(...)` and value uses
  `g = main;` are rejected everywhere. Only `main::args` (`port(MainArgs)`) and
  `main::files` (`port(Files)`) are valid reads of `main` from nested functions.

### Resource Limits on `main`

`main` accepts the same process limit facts as child processes (written as
annotations): `@limits(memory: b, cpu: d)`, `@timeout(d)`, and
`@kill(#term, grace: d)` / `@kill(#kill)`.

- **`memory: b` (`b <= 2^64`):** Runtime counts all Zed allocations, stacks
  (explicit 8 MiB per worker thread plus fixed alternate signal stacks), and
  buffers, and sets `RLIMIT_DATA = b` on Linux (limiting virtual private
  writable reservations; read-only file maps and `PROT_NONE` excluded; children
  restore inherited `RLIMIT_DATA`/`RLIMIT_CPU`). Without `memory:`, a 1 GiB
  compile-time build limit checks statically known huge materializations. Under
  `--strict` with `memory: b`, the statically proved peak footprint plus fixed
  thread counts (`@require(@target(#cpu, cores: n))` and FFI
  `with concurrency(k)`) must fit within `b`.
- **`cpu: d` and `@timeout(d)`:** `cpu:` sets `RLIMIT_CPU` soft limit `d`
  (`SIGXCPU`) and hard limit `d + grace`; `@timeout(d)` is a wall-clock
  deadline including system suspends (`CLOCK_BOOTTIME`). Exceeding a limit runs
  all registered releases within the grace period and exits with status `3`.

### Signal Takeover (`with handles(...)`)

A program handling termination signals declares `main(m: MainArgs) -> int with handles(...)`
listing one or more of `#sigint`, `#sigterm`, `#sighup` (each at most once;
`SIGKILL`/`SIGSTOP` are rejected). Only then does `m.signals : Stream(S)`
exist.

- **Second-signal safety rule:** The async-signal-safe handler sets an atomic
  unread flag via CAS and writes to an `O_NONBLOCK | O_CLOEXEC` self-pipe. If a
  second arrival of the same signal occurs while the first entry is still
  unread, the runtime executes the default stop (including releases) so a stuck
  program always responds to a second Ctrl-C. Signals ignored by the parent
  shell remain ignored.
- **Scoped/mockable `Signal` port doubles (`test with`):** The runtime port host
  (`MockPortHost` / `RtPortHost`) provides deterministic mockable `Signal` port
  doubles so `test with` suites can queue and inject POSIX-style signals
  (`#sigInt`, `#sigTerm`, `#sigHup`, `#sigUsr1`, `#sigPipe`) without sending live
  OS signals — deterministically verifying graceful shutdown, `CancelGroup`
  cancellation propagation, and zero leaked objects or handles
  (`live_objects() == 0 && open_resources() == 0`).
- **`EINTR`-safe absolute `CLOCK_MONOTONIC` deadlines:** Every runtime wait,
  poll, sleep, channel, process, and network timeout loop anchors to an absolute
  `CLOCK_MONOTONIC` deadline and recomputes remaining duration across `EINTR` or
  spurious wakeups rather than resetting the timeout.

---

## 6.5 Processes (`spawn`, `run`) and the Portable OS Layer

**Normative.** `spawn(argv)` starts a child process directly without a shell
(`argv[0]` resolved via `PATH` when lacking `/`); `run(argv)` runs to
completion returning `{ stdout, stderr, status }`.

- **Views & status:** `p.stdin`, `p.stdout`, `p.stderr` (`Lines` + `::bytes`;
  unread `p.stderr` passes through unless `unconsumedStderr: #suppress`);
  `p.status : #ok | #exit(code: int[1..=255]) | #signal(Signal) | #outOfMemory(#limit | #system) | #timeout`.
  Unread failing statuses bubble out of their enclosing block like push
  acknowledgments.
- **Child stopping protocol:** When a deadline expires or all views are
  released, the runtime sends `SIGTERM` followed by `SIGCONT` to the child's
  process group, waits the running-time grace period (`CLOCK_MONOTONIC`,
  default `10 s`, configurable via `with kill(#term, grace: d, warnAfter: w)`
  where `grace > 0` is statically required, or immediate `with kill(#kill)`),
  then terminates every descendant with `SIGKILL` (via Linux cgroup v2
  `cgroup.kill`, keeping the first process unreaped until `osRelease` to
  prevent PGID reuse). A warning lists any remaining uninterruptible processes
  after `warnAfter` (`2 s` default).
- **No orphaned descendants:** A dedicated helper process monitors the Zed
  process via `pidfd` and kills the entire `children` cgroup v2 subtree (or
  registered `pidfd` groups) if the Zed process exits or receives `SIGKILL`.
- **OOM attribution:** On Linux cgroup v2, `memory.events` distinguishes child
  limit OOM (`oom > 0` → `#outOfMemory(#limit)`), host/parent OOM (`oom == 0,
  oom_kill > 0` → `#outOfMemory(#system)`), and external `kill -9`
  (`#signal(#sigkill)`).
- **Portable OS intrinsics:** All stdlib process/I/O logic builds over twelve
  OS intrinsics (`osSpawn`, `osFindProgram`, `osStopPolitely`, `osStopNow`,
  `osWait`, `osAllGone`, `osRemaining`, `osRelease`, `osRead`/`osWrite`/`osClose`,
  `osMonotonicTime` on `CLOCK_BOOTTIME`, `osRunningTimer` on `CLOCK_MONOTONIC`,
  `osEntropy`). On Windows, `osSpawn` enforces `PATH`-only search, exact
  `CommandLineToArgvW` quoting, 32,767-char limit checks, and safe `cmd.exe`
  quoting for batch files after stripping trailing dots/spaces.

---

## 6.6 Ordered Output, Port Commutation, Seeded PRNG, and Pure Regions

### Valid Push Targets

A push `t <- v` or `t[k] <- v` is valid iff `t` names: (1) an output port or
write view (at most one `::` view on the target; stack views bind first as
`out = p::bytes.via(c); out <- v;`), (2) a declared accumulator
(`hist: int ->? int with reducer((+));`), or (3) a loop generation variable
`x'` or receiver field inside a method.

### Keypath Output Ordering

Every push into a `Stream` output port receives a total **write keypath**: the
sequence of enclosing frame coordinates (wave stamp, loop step, collection key,
generation, or FFI callback invocation count) interleaved with each frame's
static post-order site rank, extended by `m`'s key order on `p <- m`. Progress
tracking releases entries once no smaller keypath can arrive (relaxed by
`order(#wave)` or `order(#arrival)`).

### Five `commutes` Values and `concurrency(k)`

Two operations — including unforced backward demand cones of unordered operands
of any operator, call, or constructor (such as `x = readPort(); y = readPort();
z = x + y;`) — that have no dependency edge (`@after`, value flow, loop steps,
or ordered `for` keys) and reach `writesExternal` or
`readsOrderDependentExternal` are **rejected at compile time**
(`E_CONCURRENT_EXTERNAL_EFFECT`, §6.1) unless the port's `commutes` facet
permits reordering:

| `p::commutes` | Meaning | Examples |
|---|---|---|
| `#all` | Any two operations yield identical results and state in either order | `main::args`, `m.env`, `@stateless` FFI, commutative reducer port |
| `#interchangeable` | Any two operations have equivalent meaning in any order, each bound to its own keypath; **never CSE'd or merged** (clocks `now()`/`wallTime()` still require `@after` across concurrent operand pairs because relative timestamps are order-dependent) | `randomBytes(n)`, `seededRandom`, port constructors, `spawn`/`run`, declared FFI |
| `#keypath` | Writes ordered deterministically by write keypath over ordered levels | `m.stdout`, `m.stderr`, `log`, `Stream` outputs |
| `#distinctKeys` | All reads commute; writes commute when keys are proved distinct (normalized paths for `Files`) | `main::files`, stored collections |
| `#none` | No two operations commute (default for user ports and stateful FFI) | Stateful sockets, unannotated FFI |

`with concurrency(k)` is orthogonal to `commutes`: it bounds simultaneous
in-flight operations without changing program acceptance (rejecting only
re-entrant self-deadlock where a `concurrency(1)` callback re-enters the same
port).

### Seeded Random Numbers (`seededRandom`)

`seededRandom(seed: s)` produces a deterministic counter-based generator
(`r.bytes(n)`, `r.below(n)` with rejection sampling) keyed solely by `s` and
the draw's **keypath**: length-prefixed LEB128 keypath hashed via chained full
72-round Threefish-256 into a per-draw key `k`, followed by counter blocks
`Threefish256_k(0, 1, ...)`. Draws run concurrently in `map`/`for` with
bit-identical results across any parallelism and may be speculated/replayed
(secret keys must use `randomBytes(n)`, never a seed).

### Port Operations Inside `map`, `where`, and `for`

- **`map` and `where`:** Accept only **order-independent** port operations
  (`#all`, `#interchangeable` outside keypathless `fold`/definedness `fix`,
  `#distinctKeys` with key proved injective in the family key, `#keypath` over
  an ordered level).
- **`for`:** Splits bindings cleanly into parallel `fam` (pure and
  order-independent bindings) and serial `gen` over ordered ranks (any binding
  reaching a non-order-independent port op), reindexed bijectively back to
  keys.

---

## 6.7 Test Doubles, `@nonblocking`, Time, Event Classes, and Logging

- **Test tables with port doubles (`test with p = e { rows }`):** Substitutes
  in-memory values/functions for top-level stores, `main::files`, or prelude
  constructors during test rows (zero runtime cost; written ports checked via
  result record `{ result:, portName: }`).
- **`@nonblocking`:** Every port op and FFI call can block unless marked
  `@nonblocking` (no `@blocking` keyword exists; `@stateless` implies
  `@nonblocking`). Inherited transitively across calls (`f::blocking`); checked
  statically on Zed functions (including implicit last-use foreign releases)
  and graded `Assumed(site)` on FFI declarations.
- **Time:** `type Duration = rat with units("s");` and `struct Instant { s: Duration }`
  measure elapsed monotone SI seconds (`CLOCK_BOOTTIME`, counting suspends).
  Calendar `Timestamp` (`wallTime()`) never implicitly converts to `Instant`.
- **Event classes & input devices:** Push ports accept `with priority(n)`,
  `with coalesce(f | #latest)`, and `with cancel(triggerPort, pred)` (all
  recorded as arrival order for replay). Standard input device kinds (`Pointer`,
  `Keys`, `Midi`, `Camera`, `Audio` with `#late` acks, `Sensors`) use these
  same classes.
- **Logging (`log <- e`, `@log`, `@log(#off)`):** `log` is write-only, passes
  text through `escaped()` and `textLines` prefixed by `<keypath> `, and
  forbids non-speculable port ops inside `e`. **Precise mode** (debug default)
  emits lines identically to the reference evaluator in keypath order;
  **as-observed mode** (optimized default) emits in execution order and writes
  `<region-keypath> discarded` if a speculated region that logged is cancelled.
  Runtime-switched expensive message arguments take a zero-arg thunk
  `() -> Utf8String` (call-by-value discipline).

---

## 6.8 Stored Collections and Schema Agreement

**Normative.** Attaching `with store(postgres(...))`, `with store(file(path, format))`
(requiring a `Codec` for read-write stores), or `with store(kv(endpoint))`
elaborates the collection to a `port`:

1. Fusion, erasure, and retention inference stop at the store boundary (reads
   stay demand-driven; queries push down to the store's index/planner).
2. The `store` facet never propagates to derived collections.
3. Every `store` names a **compile-time pinned schema artifact** (e.g.,
   `sql("db/orders.sql")` — never a live database at compile time), elaborating
   to `K ->? V` with mandatory non-null primary key / unique index (preserving
   `#notFound` for missing rows vs stored `#none` for SQL `NULL`).

### Bidirectional Subtyping Agreement and Drift Handshake

- **Reads:** Require `StoreRow <: ProgramRow` (width subtyping allows
  projecting only needed columns).
- **Writes:** Require `ProgramRow <: StoreRequiredCols` (covering every
  `NOT NULL` column without a default, checking widths like `varchar(80)` and
  `int32` at compile time).
- **Collisions:** On `#transactional` stores, a unique constraint can discharge
  a remap collision via a checked `| #collision` return type (disallowed under
  `#raw`).
- **Startup catalog handshake:** Before the first query, the runtime compares a
  fingerprint of the **used columns** against the live catalog (failing loudly
  on schema drift; opt-out `check: #off` is logged as `Assumed(site)`).
- **Generation transactions:** Primed updates to stored collections accumulate
  a delta and commit wave-atomically at the generation boundary (no `initial`
  statement required; opt-out `commit: #perWrite`).

---

## 6.9 Boundedness, Derived Queue Sizes, and Port Overflow Policies

**Normative.** Every accumulating collection or queue must be bounded.

### Overflow Policies Belong Strictly to Ports

Only a port's own input/output/call buffer may declare `with bound(n, overflow: policy)`
(`#block`, `#dropOldest`, `#dropNewest`, `#full`; or `bound(#window)` matching
derived reader look-ahead). Declaring `overflow:` on a non-port value is
rejected — **no blocking data structure can be written in pure Zed**.

| Port Kind | Default Policy (Explicit in Kind Decl) | Permitted Policies |
|---|---|---|
| Pausable input (`stdin`, `files`, child `stdout`/`stderr`, socket `input`) | `bound(#window, overflow: #block)` | `#block`, `#dropOldest`, `#dropNewest` |
| `listen` | `bound(#window, overflow: #block)` | `#block`, `#dropNewest` |
| Outputs (`stdout`, `stderr`, file write, child `stdin`, socket `output`, `log`) | `bound(#window, overflow: #block)` | `#block`, `#full`, `#dropOldest`, `#dropNewest` |
| Call ports (store, FFI, peer, `randomBytes`) | `bound(#window, overflow: #block)` | `#block`, `#full` |
| Non-pausing sources (`clock`, input devices, datagram socket) | **None** (must declare policy or `coalesce`) | `#dropOldest`, `#dropNewest`, `coalesce` |
| `m.signals` | Fixed 1 unread slot per signal (second stops run) | None |

- **`v::batches`:** A read-only input view returning `Stream([T])` of non-empty
  arrival batches up to the port's bound (recorded for replay).
- **Threadless blocking:** Waiting on `#block` suspends the region continuation
  on a FIFO waiter list or toggles `epoll` interest (`EPOLLIN` off when full)
  without holding an OS thread or polling.

### Derived Internal Queue Sizes and Deadlock Freedom

For any internal stream queue `q` with smallest enclosing writer region `W`,
its **derived size** is `1 + max key pushed to q ordered before any non-q value
of W read outside W` (`1` if none), computed in `O(n + e)` via one reverse
topological pass. Holding every queue at least at its derived size eliminates
artificial capacity wait cycles (proved by marked-graph token conservation).
Writing `bound(n)` without `overflow:` on an internal queue checks
`n >= derived_size` at compile time.

### Carried State Inside Loops and Recursions

Identified via Tarjan SCCs + offline LCA (`O((R + Q)·α(R))`). A collection both
written and read inside a loop or recursion is **carried state** (blocking
structures are forbidden inside cycles) and must prove bounded growth by one of
three rules:
1. The loop/recursion has a proven step or call bound.
2. Each step removes at least as many entries as it adds.
3. Each entry added maps 1-to-1 to a fresh key inserted into an input-bounded
   domain (e.g., DFS worklist paired with a visited set over graph nodes).

---

## 6.10 Capability Grants and Foreign Library Tables

**Normative.** A unit under a different package root than its importer is a
**dependency**. With no grant, a dependency reaches **no** foreign library,
store, or self-declared port (ports passed as call arguments need no grant).

- **`grants` in `zed.manifest`:**
  `grants = "vendor.geo: foreign(c); vendor.db: store(postgres), port(Socket);";`
  Grants are **transitive and intersectional**: every manifest along an import
  chain must grant a reached capability (`O(c + p log g)` reachability walk
  from `main` or library exports). Own-unit `foreign(lib)` entries also
  authorize foreign assertions under `--strict`. Short manifest aliases
  canonicalize deterministically to their `port(...)` forms during grant
  matching (`crates/zed-resolve/src/manifest.rs::Capability::canonical`):
  `fs` → `port(Files)`, `clock` → `port(Clock)`, `rand` → `port(Random)`,
  `proc` → `port(Process)`, `net` → `port(Socket)`, and `pmu` / `bench` →
  `port(Pmu)`.
- **`libraries` in `zed.manifest`:**
  `libraries = "sqlite: x86_64-linux = libsqlite3.so.0, x86_64-windows = sqlite3.dll;";`
  The **root package's** table alone maps `@foreign` library names per target
  (`<arch>-<system>`), preventing dependencies from redirecting granted names.
  `c` is reserved for the target's C library; conflicting dependency mappings
  stop the build; declaring one C symbol under two library names resolving to
  the same physical file is rejected (`O(d log d)`). Both `grants` and
  `libraries` enter the build's content address.

---

## 6.11 Compilation Units, Imports, and Content-Address Pins

**Normative.**

- **Units and manifest:** Each `.zed` file is a static namespace named by its
  dotted path from the nearest enclosing `zed.manifest` (holding string-literal
  bindings only: `prelude`, `grants`, `libraries`, `compiler`, `options`,
  `cprefix`, `version`). Units are not first-class values.
- **Declarations only at top level:** A unit's top level accepts declarations
  only (no top-level pushes, `while`/`until`/`break`/`return`, or executable
  statements — eliminating import-time side effects).
- **Visibility (`local`):** Top-level declarations are exported by default;
  `local` hides a declaration (or a `struct` field!) from external naming
  without changing structural equality, hashing, or printing. Outside its
  defining unit, reading, constructing, pattern-matching, or structurally
  matching a `local` struct field is rejected — providing ML-style abstract
  data types with zero extra keywords.
- **Imports and acyclic graph:** Three forms (`import a.b;`, `import a.b as g;`,
  `import a.b.{x, T};` — **no wildcard imports**), valid in any scope. The
  import graph is strictly acyclic (verified linearly via Tarjan SCCs with
  canonical cycle reporting). Re-exporting requires an explicit definition
  (`f = b.f;`).
- **Four-tier resolution order:** (1) enclosing block scopes + block imports,
  (2) unit top-level (incl. `local`), (3) top-level selective imports, (4)
  manifest `prelude` unit. Ambiguous selective imports are rejected at use
  sites (never ranked by import order). Function overload sets merge across
  tiers (2)–(4): disjoint arrow domains compose freely across units, while
  overlapping incomparable arrows are rejected (repaired by qualified call).
- **Content-address pinning (`@hash` and `zed.pins`):**
  1. **Unit `@hash`:** The build writes `import geometry.shapes @hash("...");`
     hashing exported declarations (immune to comments, formatting, and local
     binders; sensitive to exported names, fields, and public callable
     parameter names). Re-pinning reports
     interface/port diffs and executes the old unit's `test` tables against the
     new exports.
  2. **Compile-time `buildFile(path)` pins:** Files read at compile time
     (relative path staying inside package root, decoded via standard codec
     layers `via`) pin the file hash alongside every elaborated type and
     computed top-level value in `zed.pins`.
  3. **Dependency `bytes` pins:** Every dependency package gets a framed
     BLAKE3-256 hash (`bytes <hex> <pkg>`) over every file and symlink target
     under its root, verified **before lexing** (`O(b + f log f)`). If a
     compiler upgrade changes `@hash` canonical rules while `bytes` matches,
     `zedc` auto-repins `@hash` with a diagnostic report; if `bytes` differs,
     the build halts immediately before parsing.

---

## Cross-References

- Kernel `port` generator, `T-Port`, Law 23, and pure-region context:
  [Chapter 1: Kernel Calculus](./01-kernel-calculus.md)
- `Signal` closed atom union and failure bubbling:
  [Chapter 2: Values, Equality & Failure](./02-values-and-equality.md)
- Composable byte/text/format codecs (`via` and `then`):
  [Section 3.8](./03-collections-and-remapping.md#38-layered-codecs-via-and-then)
- Streams, hierarchical wave stamps, and DBSP incremental execution:
  [Chapter 5: Streams, Waves & DBSP](./05-streams-waves-and-dbsp.md)
- FFI memory ownership, releases, and security taint tracking:
  [Part V: FFI & Interoperability](../05-compilation-and-runtime/06-ffi-and-interoperability.md)
