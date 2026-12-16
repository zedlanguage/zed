# 5.6 Foreign Function Interface (FFI) and C Interoperability

This chapter specifies Zed's **bidirectional interoperability with C and native libraries**: calling foreign functions (`@foreign`), foreign C ABI structs and layouts, ownership/borrowing/lifetime facets, resource and library-state tokens, the **3-step DAG-postorder stop-release protocol**, dedicated OS threads, isolated child processes, OS sandboxing (`restrict`), opaque and integer handles, callbacks, floating-point environment isolation, and **symmetric `O(N)` DAG-preserving C library export (`--c-library`)**.

---

## 1. Foreign Declarations, Placement, and `#lost` Portability

### 1.1 `@foreign` Declarations and Evaluation Placement

**Normative:** Foreign functions are declared explicitly with their library name, C symbol, and full Zed type signature (including ownership facets and failure atoms):

<pre><code><b><i>@foreign</i></b>("sqlite3", "sqlite3_open")
sqliteOpen: (path: <b>Utf8String</b>, out: Ptr(Ptr(Db))) -&gt; <b>i32</b> | <b>#lost</b>;</code></pre>

1. **Foreign calls are port operations:** Every `@foreign` call requires linear state-token ordering (and capability permission) unless explicitly marked `with commutes(#all)` for pure, stateless, thread-safe C functions (such as `libm` math helpers or pure hash functions).
2. **Where a foreign operation runs:** A call executes on the thread or process dictated by its library binding:
   - the calling worker thread for stateless / `anyThread()` / `with commutes(#all)` libraries,
   - the library's dedicated OS thread (or `#main`, the process's first thread) for stateful/thread-affine libraries (Section 6), or
   - the library's isolated child process for `isolate: true` libraries (Section 7).
3. **Universal `#lost` portability:** Any foreign signature that receives or returns a foreign-owned handle, resource token, or callback, or crosses an isolated/distributed boundary, **must** include `#lost` in its return type on **every** target (leaving `#lost` out is a compile-time error). On a single non-isolated host `#lost` simply never occurs, ensuring that `match` and `else #lost -> fallback` handling remains 100% portable between `#cpu` and `#cluster`.

---

## 2. Foreign Structs, Typed Pointers, and Derived Codecs

### 2.1 `@foreign struct` C ABI Layouts

`@foreign struct` mirrors exact C ABI layouts under the target platform's psABI (e.g., System V AMD64, AAPCS64, Windows x64) with explicit declarative controls:

| Feature | Syntax / Facet | Semantics |
|---|---|---|
| **Bit-fields** | `flags: u32 with bits(5)` | Exact bit-width packing with explicit bit order |
| **Byte units** | `size: u64 with unit(#bytes)` | Preserves unit safety across C integer fields |
| **Explicit endianness** | `port: u16 with endian(#big)` | Automatic byte-swap on host mismatch for wire/MMIO structs |
| **Fixed offset** | `magic: u32 with at(16)` | Places field at exact byte offset `16` (compiler inserts explicit padding and checks non-overlap) |
| **Packed layout** | `@packed(1)` / `@packed(n)` | Overrides natural alignment to `n` bytes |
| **Opaque handle** | `@foreign struct Ring {}` | Zero-field nominal opaque type passed strictly behind `Ptr(Ring)` |

### 2.2 Typed Pointer Reads and Alignment Verification

**Normative:**
1. Nullable C pointers are represented explicitly as `Ptr(T) | #none`; dereferencing requires narrowing out `#none` via `match` or `else`.
2. **Runtime alignment checks:** Every `Ptr(T)` read or write verifies that the pointer address satisfies `alignof(T)`. A misaligned foreign pointer **never** causes silent undefined behavior; it triggers the stop-release protocol (Section 5) and exits cleanly with status `3` and the exact source line.
3. **Arrays, tagged unions, and function-pointer objects:**
   - C buffers carry explicit length facets (`buf: [u8] with length(n)`); out-of-bounds access is rejected statically or at the boundary.
   - Foreign tagged unions bind explicit discriminant tag values to union arms.
   - C vtables / structs containing function pointers map to typed Zed records of `@foreign` callable fields.
4. **Derived struct grammars and codecs (`records(P)`):** Any `@foreign struct` with concrete layout automatically derives a verified lossless binary grammar `records(P)` for zero-copy streaming reads/writes of arrays of records from files, sockets, or memory-mapped buffers.

---

## 3. Ownership, Borrowing, and Lifetime Facets

**Normative:** Memory safety across C FFI is enforced statically through a closed, orthogonal set of parameter and return-value facets—eliminating manual `free()` calls, double-frees, and use-after-free bugs:

| Facet | Placement | Normative Ownership Contract |
|---|---|---|
| `with release(f, p...)` | Return type | Attaches release function `f` (foreign symbol or Zed lambda) to the returned handle/token; runs automatically at last use and during process stops. |
| `with keeps(x, ...)` | Return type | Returned value holds a live DAG edge to parameter(s) `x`: the returned value is **guaranteed** to be released *before* `x` (e.g., `sqlite3_stmt` keeps `sqlite3*`). |
| `with consumes()` | Parameter | Call takes full ownership of the argument; caller's binding ends at the call site and Zed will **not** run its release again. |
| `with consumes(unless: v)` | Parameter | Call consumes the argument *unless* the call returns `v` (e.g., an error code), in which case Zed retains ownership and still runs its release. |
| `@borrowed` | Parameter | Temporary loan valid strictly during the foreign call; foreign code must not retain the pointer after returning. |
| `with transfer(a)` | Parameter | Transfers ownership of the allocation into foreign allocator/arena `a`. |
| `with held(by: p, aligned: a)` | Parameter | Buffer is pinned at alignment `a` and held by foreign holder `p` (e.g., `setvbuf` buffer or `io_uring` submission page); caller's binding ends until returned or holder released. |
| `with handedBack()` | Return value (paired with `with arg(k)`) | Foreign call returns ownership of a previously `held` buffer back to Zed (e.g., `io_uring` `waitRead` completing a submitted `Page`), after which Zed frees it at last use. |
| `with dropsHeld()` | Parameter (`p`) | Foreign call cancels/unregisters every buffer currently `held(by: p)` before returning (e.g., `io_uring_unregister_buffers`), releasing all pinned buffers safely. |

### 3.1 Example: `io_uring` Pinned-Page Lifecycle

<pre><code><b><i>@foreign</i></b>
<b>struct</b> Ring {}

<b><i>@foreign</i></b>
<b>struct</b> Page { bytes: [<b>u8</b>] <b>with</b> length(4096) }

<b><i>@foreign</i></b>("uringshim", "ring_exit")
ringExit: (ring: Ptr(Ring) <b>with</b> consumes()) -&gt; <b>#ok</b> | <b>#lost</b>;

<b><i>@foreign</i></b>("uringshim", "ring_cancel_all")
cancelAll: (ring: Ptr(Ring)) -&gt; <b>i32</b> | <b>#lost</b>;

<b><i>@foreign</i></b>("uringshim", "ring_init")
ringInit: (entries: <b>u32</b>) -&gt; Ptr(Ring) | <b>#none</b> <b>with</b> release(
  ring -&gt; {
    n = cancelAll(ring) <b>else</b> <b>#lost</b> -&gt; 0;
    <b><i>@after</i></b>(n)
    _ = ringExit(ring) <b>else</b> <b>#lost</b> -&gt; <b>#ok</b>;
    <b>#ok</b>
  },
);

<b><i>@foreign</i></b>("uringshim", "submit_read")
submitRead: (
  ring: Ptr(Ring),
  fd: <b>i32</b>,
  offset: <b>u64</b>,
  page: Ptr(Page) <b>with</b> held(by: ring, aligned: 4096),
) -&gt; <b>i32</b> | <b>#lost</b>;

<b><i>@foreign</i></b>("uringshim", "wait_read")
waitRead: (ring: Ptr(Ring)) -&gt; (<b>i32</b>, Ptr(Page) | <b>#none</b> <b>with</b> arg(1) <b>with</b> handedBack())
  | <b>#lost</b>;

<b><i>@foreign</i></b>("uringshim", "unregister_pages")
unregisterPages: (ring: Ptr(Ring) <b>with</b> dropsHeld()) -&gt; <b>i32</b> | <b>#lost</b>;</code></pre>

After `rc = submitRead(ring:, fd:, offset: 0, page:)`, the binding `page` ends immediately (preventing use-after-submit). A matching `waitRead(ring:)` hands the `Page` back to Zed ownership; any page whose completion is never waited for is freed strictly **after** `ring`'s release runs `cancelAll(ring)` and `ringExit(ring)`.

---

## 4. Resource Tokens and Library-State Tokens

### 4.1 Pure Zed Tokens with Custom Releases and Linear `mustConsume` Protocols

Any Zed value—not only foreign pointers—may attach `with release(fn)` to model paired state transitions (e.g., `enterRaw` returning a terminal token whose Zed release calls `tcsetattr` to restore cooked terminal mode, or `openLog` flushing and closing a structured log).

- **Linear must-consume resource facet (`with mustConsume(by: [...], else: "...")`):** When a pure-Zed or `@foreign` resource token (`StoreTxn`, `BufferedWriter`, `GpuFence`, `Lease`, or a C handle with a fallible close such as `fclose -> #ok | #ioError`) MUST NOT be silently dropped and instead requires an explicit consuming transition from a finite set of finalizers (`commit`/`rollback`, `flush`/`abort`, `wait`), the type attaches the `#semantic` facet `with mustConsume(by: [commit, rollback], else: "call commit(tx) or rollback(tx)")`:
  - Checked statically in `O(V + E)` via `zed-zir::validate_ports` and `zed-zir::rc_verify`: every value carrying `mustConsume` MUST be consumed along every normal and `ElseHandle` exit path exactly once (never silently dropped or aliased to two consumers), requiring zero surface move sigils or mutable borrow annotations.
  - Unconsumed paths reject at compile time (`E_UNCONSUMED_RESOURCE`), printing the author's `else:` remediation text together with closed `RepairOption`s calling each listed consumer.
  - **Abnormal stop-release pairing (`with onAbort(fn)`):** Because Step-2 process-stop unwinding (§5.2) runs outside normal control flow, a `mustConsume` type MAY additionally pair `with onAbort(rollback)` strictly for abnormal signal/fault teardown (never invoked on normal drop).
- **`with notPassed(duringStop: #release)`:** Annotates a token parameter that is only used for logical ordering (not physically dereferenced by an in-progress C call), allowing the stop-release protocol to release that token immediately even while another thread remains blocked inside the foreign call.
- **Reset ordering:** A reset operation on a resource or token is strictly modeled as a release ordered before re-initialization along the linear state edge—never leaving stale references alive across a reset.

### 4.2 Library-State Tokens and Sub-State Splitting

Global mutable C library lifecycles (`curl_global_init`/`curl_global_cleanup`, `glfwInit`/`glfwTerminate`, OpenSSL contexts) are represented as a **library-state token**:
1. Every handle created by the library implicitly `keeps(libToken)`.
2. By DAG-postorder release, `libToken`'s cleanup function is **mathematically guaranteed** to execute strictly *after* every handle belonging to that library has been released.
3. **Sub-state splitting:** Libraries with mutually independent global subsystems can declare disjoint sub-state tokens so calls touching independent subsystems commute and execute in parallel without false serialization.

---

## 5. DAG-Postorder Stop-Release Protocol

**Normative:** When a Zed process terminates prematurely due to a catchable signal or runtime fault, it **must** release every live value carrying a release function (foreign handles, Zed tokens, library-state tokens, child processes) in strict **DAG postorder** under a bounded deadline—unlike Java's unpredictable finalizers and unbounded concurrent shutdown hooks.

### 5.1 Stop Triggers and `handles` on `main`

A stop is triggered by:
- **Signals:** `SIGINT` (Ctrl-C, unless inherited ignored by a background shell), `SIGTERM`, `SIGHUP` (unless inherited ignored, e.g., `nohup`), and `SIGXCPU` (CPU-time limit).
- **Faults & limits:** Misaligned `Ptr(T)` read, refused allocation / memory limit, or native stack overflow (`SIGSEGV` hitting a thread's guard page).
- **Explicit signal takeover (`handles`):** `main` may declare `handles` for `SIGINT`, `SIGTERM`, or `SIGHUP`, routing them to `m.signals` via a non-blocking `O_CLOEXEC` pipe instead of stopping. However, a signal that arrives while its prior entry is still unread, after a stop has already begun, or after `main`'s body returns triggers a stop immediately (signals inherited ignored stay ignored).

### 5.2 The Three-Step Stop Sequence

1. **Step 1 — Halt program work:**
   - No new tasks start. Running work-stealing tasks stop at their next heartbeat pulse; static-schedule tasks stop at task end.
   - **Atomic in-flight completion rules:**
     - Foreign calls already in progress are left to return (their arguments may require release).
     - Calls in progress whose return type names a release (including pure Zed functions like `enterRaw`) run to return without pulse interruption so half-initialized external state is never orphaned without its token; the returned token is then released in Step 2.
     - Releases already running when the stop began run to completion without pulse interruption and are **never** re-run in Step 2 (preventing half-release or double-free).
     - Callbacks invoked after Step 1 inside non-release calls return immediately if their result is `#ok`/`void`, or halt their thread (never returning uninitialized out-parameters to C). Callbacks invoked by a foreign release (e.g., `sqlite3_close_v2` custom function destructors) or an already-running release execute normally without pulse interruption.
2. **Step 2 — Serialized DAG-postorder releases on the dedicated stop thread:**
   - **Pre-`main` initialization:** Before `main` starts, the runtime blocks stop signals on the first thread, ensures fds `0`, `1`, `2` are open (`/dev/null` if closed), reserves the dedicated stop thread (8 MiB pre-accounted stack) and its `CLOCK_MONOTONIC` deadline timer (`timer_create`), equips every thread with an alternate signal stack (`sigaltstack` + `SA_ONSTACK`), opens non-blocking `O_CLOEXEC` cause/signal descriptors and a dedicated non-blocking stderr descriptor (`/proc/self/fd/2` with `O_WRONLY|O_NONBLOCK|O_NOCTTY|O_CLOEXEC` for pipes/FIFOs/ttys, or `send(MSG_DONTWAIT|MSG_NOSIGNAL)` for sockets), pre-allocates two message publication buffers, installs handlers with `SA_RESTART | SA_ONSTACK`, and unblocks the stop signals on the stop thread alone. (On single-thread targets, the sole thread unblocks signals and switches to a pre-reserved stop stack on overflow.)
   - **Zero-allocation walk:** Walking and releasing allocates zero heap memory (counts and edges already reside in runtime records), so even an out-of-memory stop releases cleanly.
   - **Thread dispatch:** Releases run one at a time in strict DAG postorder; foreign calls bound to `@thread(#t)`, a library's dedicated thread, or `#main` are handed to that owning thread. If a thread is stuck inside foreign code or halted by a stack overflow in foreign code, releases needing that thread (and any values ordered after them by DAG edges) are skipped and explicitly named with source lines in the stop diagnostic.
   - **Signal safety during stop:** `SIGPIPE` and `SIGTTOU` are ignored during Step 2 so writes to closed pipes or background-tty `tcsetattr` releases never prematurely kill or suspend the stop thread.
3. **Step 3 — Process exit:**
   - **Fault / limit / `SIGXCPU`:** Exits with status `3` via `exit(3)` if no thread remains inside foreign code, or via `_exit(2)` if any thread is still inside a foreign library (avoiding `MT-Unsafe race:exit`).
   - **Signal stop (`SIGINT` / `SIGTERM` / `SIGHUP`):** Resets the triggering signal to `SIG_DFL`, unblocks it, and re-raises it so the parent process observes exact signal termination (shell statuses `130`, `143`, `129`).
   - **Normal end race protection:** Before normal exit tears down handlers, an atomic CAS transitions stop state from `clear` -> `ending`. If a stop already won the CAS, normal exit waits for Step 3 instead of racing `exit(3)`.

### 5.3 Stop Deadlines, Second Signals, and Async-Signal Safety

**Normative:**
- Only POSIX async-signal-safe operations (`write`, `send`, `sigaction`, `pthread_sigmask`, `timer_settime`, `pause`, `raise`, `_exit`, lock-free sequentially consistent atomics) ever run inside signal handlers.
- The stop state transitions at most once via atomic CAS (`clear -> cause` or `clear -> ending`), arming the pre-created `CLOCK_MONOTONIC` deadline timer.
- **Cut-short guarantee:** If the deadline timer expires, a second `SIGINT`/`SIGTERM`/`SIGHUP` arrives, or a foreign fault / stack overflow occurs during Step 2, an atomic-exchange winner reads the latest published double-buffered diagnostic message (listing unreleased values and active calls), writes whatever fits non-blockingly to stderr without altering shared file-status flags, and ends the process immediately with the original stop status.

---

## 6. Stateful-Library Dedicated OS Threads

1. **Default thread affinity:** A stateful foreign library (such as OpenGL, GLFW, GUI toolkits, or thread-unsafe C libraries) runs all of its calls on a single dedicated OS thread started lazily before the library's first call—unless explicitly marked `with commutes(#all)` or `anyThread()`.
2. **`#main` and `@thread(#t)` bindings:** Libraries requiring the process's initial OS thread (e.g., macOS AppKit / GLFW event loops) bind to `#main`; user definitions or library groups requiring shared thread-local state bind to a named thread via `@thread(#render)`.
3. **Callback thread rules:** Synchronous callbacks run on the invoking library thread (participating in heartbeat checks and the stop protocol). Callbacks invoked asynchronously from foreign-spawned threads marshal events into Zed channels/streams safely without touching thread-local Zed heap slabs directly.

---

## 7. Isolated Child Processes and OS Sandboxing (`isolate` / `restrict`)

### 7.1 Isolated-Library Child Processes (`isolate: true`)

Untrusted, complex, or crash-prone C libraries (image/video codecs, archive extractors, PDF/font parsers) may be declared with `isolate: true`:

1. **Sealed embedded launcher:** The runtime spawns an isolated child process using the embedded sealed worker binary via `memfd_create` + `execveat` (falling back to `/proc/self/exe` dispatch where `memfd_create` is blocked).
2. **Fault containment:** Memory corruption, `SIGSEGV`, `SIGABRT`, illegal instructions, or OOM inside the isolated C library kill **only the child worker**—surfacing cleanly to Zed as typed failure atoms (`#signal`, `#exit`, or `#lost`) instead of crashing or corrupting the host process.
3. **Anti-ptrace & resource limits:** The child disables dumpability/ptrace attachment (`PR_SET_DUMPABLE = 0`), isolates process/signal groups, and enforces explicit `limits(memory:, cpu:)` bounds (`RLIMIT_DATA`/`RLIMIT_AS`, `RLIMIT_CPU`, cgroups where available).

### 7.2 OS-Enforced Restricted Libraries (`with restrict(...)`)

Any isolated library (or child process) can further declare least-privilege OS capabilities via `with restrict(read:, write:, network:, processes:)`:

| Operating System | Enforced Kernel Sandbox Mechanism |
|---|---|
| **Linux** | **Landlock LSM (ABI 1–6)** for path-scoped filesystem & TCP port rules + **seccomp-bpf** syscall allowlist and anti-ptrace filters |
| **macOS** | **Seatbelt** kernel sandbox profile restricting filesystem paths, Mach IPC, sockets, and `fork`/`exec` |
| **Windows** | **AppContainer** restricted SID + **Job Object** process/memory/CPU limits |

---

## 8. Opaque Handles, Integer Handles, Callbacks, and FP Isolation

1. **Typed integer handles:** Foreign integer descriptors declare domain-refined handle types, e.g. `@foreign type Fd = i32[0..];` with `release(close)`. Negative error sentinels (`-1`) are excluded statically by `[0..]` and mapped at the boundary to explicit failure atoms (`#ioError`), preventing invalid-fd closes or double-closes.
2. **Callbacks:** Foreign callback parameters carry explicit lifetime semantics (`@borrowed` for synchronous invocation during the call; `keeps(...)` for stored callbacks freed via foreign destructor hooks).
3. **Floating-point environment isolation:** C libraries may alter CPU rounding modes (`FE_UPWARD`, `FE_TOWARDZERO`), enable flush-to-zero (`FTZ` / `DAZ`), or unmask FP exceptions. **Normative:** Every FFI boundary transition (calling out to `@foreign` or entering an `@export("c")` function) saves the foreign caller/callee FP control word (`MXCSR` on x86-64, `FPCR` on AArch64, `fcsr` on RISC-V), sets Zed's canonical IEEE 754 round-to-nearest-even no-FTZ environment for Zed code, and restores the foreign FP state before returning.

---

## 9. Symmetric `O(N)` DAG-Preserving C Library Export (`--c-library`)

**Normative:** Building a Zed package with `zedc build --c-library` compiles exported definitions (`@export("c", ...)`) into a standard static/shared native library plus a self-contained, idiomatic **C11 / C++11 header** (`<prefix>.h`).

### 9.1 Header Structure, Explicit Padding, and Static Layout Verification

Every generated `<prefix>.h` guarantees ABI soundness at compile time and load time:

1. **C11 / C++11 compile-time guards:** Verifies `__STDC_VERSION__ >= 201112L` or `__cplusplus`, wraps declarations in `extern "C"`, defines `<PREFIX>_VERSION`, and emits `<PREFIX>_LAYOUT(T, size, align)` and `<PREFIX>_FIELD(T, f, offset)` macros expanding to `_Static_assert` / `static_assert` and `_Alignof` / `alignof` for **every exported struct, enum, and union**.
2. **Explicit padding fields:** All struct alignment gaps are emitted as explicit `uint8_t _pad0[k]` fields (guaranteed zeroed in returned results, ignored in incoming arguments).
3. **ABI content-address handshake and introspection:** Defines `<PREFIX>_ABI_HASH` (64-char hex BLAKE3 digest of all exported signatures) and exports `const char *<prefix>_abi_hash(void)` so callers can verify header-to-library binary compatibility at startup. All anonymous/structural exported record and union types are deduplicated deterministically via a canonical **`TypeNamePlan`** (keyed by structural shape ID), and `zedc abi dump --json` emits the complete machine-readable ABI schema (types, exact byte offsets, padding, symbol names, and `ABI_HASH`) for automated cross-language binding generation and CI checks.
4. **Sealed Object Boundary and host-path leak auditing:** Every `--c-library` artifact enforces the **Sealed Object Boundary** ([Codegen and Targets §1.4](./04-codegen-and-targets.md#14-standalone--1-mb-executables-and-sealed-object-boundary)): all compiler-owned, runtime (`zed_rt_*`), and compiler-rt symbols are localized to local symbol binding inside a single relocatable object checked against the exact export/import allowlist (`defined == @export("c")`, `undefined == @foreign ∪ fixed_os_abi`), eliminating link-time symbol collisions across host binaries and multiple loaded Zed shared libraries. Cross-target `linkPlan` outputs are statically audited to guarantee zero leaked host filesystem paths (`-L`, rpaths, or sysroot prefixes).
5. **Canonical C value mappings:**
   - `Utf8String` -> `struct <prefix>_str { size_t len; const char *ptr; }` (always NUL-terminated at `ptr[len]` for C compatibility, while `len` allows embedded `U+0000`; helper `<prefix>_str_of(const char *)` and `<prefix>_str_cmp()`).
   - `[T]` -> `struct { size_t len; const T *items; }` (`items == NULL` iff `len == 0`).
   - `Set(T)` -> strictly ascending array by `<T>_cmp()` (compatible with C `bsearch()`).
   - `Map(K, V)` -> parallel strictly ascending `keys` and `values` arrays (`bsearch()` on `keys`).
   - Generic functions export explicit named monomorphizations (e.g., `@export("c", name: "at_i32", with: { S: i32, T: i64 })`).
   - Computed default parameters generate an optional `<fn>_opts` struct carrying explicit `bool has_<param>` flags (`{0}` selects every default).

### 9.2 Lent Arguments and Total Boundary Validation (`invalidArgument`)

1. **Strict lending:** Incoming C arguments are read-only loans for the duration of the call; the Zed library never retains pointers into caller memory and never frees caller buffers.
2. **Entry validation:** Before entering compiled Zed code, the C wrapper validates every invariant C callers could violate:
   - non-NULL `items`/`keys`/`values` when `len > 0`,
   - valid UTF-8 and trailing NUL byte at `ptr[len]` on every `<prefix>_str`,
   - strictly ascending key order with zero duplicates on sets/maps,
   - valid enum discriminant tags on every union.
   - Any violation returns cleanly with result tag `<fn>_result_invalidArgument` carrying the 1-based index of the first invalid parameter (`0` on success)—**never undefined behavior**.

### 9.3 Single Contiguous `malloc` Arena (`O(N)` DAG Export & `O(1)` Free)

**Normative:** All heap storage owned by a single C return value (nested strings, arrays, sets, maps, shared DAG subtrees) is serialized in one linear **`O(N)` pass** into **a single contiguous `malloc()` arena block** with the root's base pointer at offset `0`:

1. **DAG sharing preserved:** Internal pointer sharing within a returned Zed DAG maps to shared intra-arena offsets—eliminating exponential `O(2^N)` tree expansion when exporting shared DAGs to C!
2. **`O(1)` deterministic freeing:** The caller frees the entire returned structure—no matter how deeply nested—in **`O(1)`** with one `<prefix>_free(root_ptr)` call or idempotent typed `<type>_free(&val)` call (which zeros `len` and sets pointers to `NULL`).
3. **Thread safety:** Exported C functions require zero library init/shutdown boilerplate, are safe to call concurrently from arbitrary OS threads, and save/restore each caller thread's FP environment on every call.

### 9.4 Comparison with Existing Language C-Export ABIs

| Capability | Zed `--c-library` | Rust (`cbindgen`) | Go (`cgo` buildmode) | Swift / C++ Interop | JNI |
|---|---|---|---|---|---|
| Runtime init / GC thread needed? | **No** (zero init, no GC threads) | No | Yes (Go GC + scheduler runtime) | Minimal / ARC runtime | Yes (JVM startup) |
| Exported DAG sharing complexity | **`O(N)` single contiguous arena** | Manual per-type tree copy | Manual / opaque handles | Reference-counted handles | Opaque JNI refs |
| Caller free complexity | **`O(1)` single `<prefix>_free()`** | Recursive custom destructors | Per-object `C.free` / handle release | ARC release graph | `DeleteLocalRef` |
| Compile-time layout `_Static_assert`s | **Automatic on every type/field** | Manual | No | C++ header coupling | No |
| Entry UB validation (`invalidArgument`) | **Automatic** (UTF-8, NULL, tags, order) | Manual `unsafe` checks | Partial | Partial | Runtime exceptions |
| Caller FP mode save/restore | **Automatic** (`MXCSR`/`FPCR`/`fcsr`) | No | No | No | Platform-dependent |

### 9.5 Zero-Copy Read-Only `DLPack` v1.0 Tensor Exchange

**Normative:** Contiguous immutable numeric tensors (`[T; d1, ..., dk]` with affine layout) MAY export or import across scientific and ML runtimes (NumPy, PyTorch, JAX, CuPy) without embedding a foreign scripting runtime via `@export("dlpack")` and `@foreign("dlpack")`:

1. **Read-only versioned capsules (`DLManagedTensorVersioned`):** Exported Zed tensors MUST emit a `DLPack` v1.0 `DLManagedTensorVersioned` descriptor with `DLPACK_FLAG_BITMASK_READ_ONLY` set, strictly preserving Zed's immutability invariant against foreign mutation.
2. **Deterministic `held(by:)` refcount pinning and deleter:** Exporting pins the underlying `RtHeap` (or GPU device) tensor via Zed's `held(by:)` refcount pin (§3) and attaches a deterministic `DLManagedTensorVersioned.deleter` callback that decrements the refcount when the foreign consumer releases the capsule — guaranteeing zero leaks (`live_objects() == 0` under test harnesses) and zero copies.
3. **Safe import policy:** Importing a foreign `DLPack` capsule copies once into an immutable Zed tensor buffer unless the incoming `DLManagedTensorVersioned` capsule already sets `DLPACK_FLAG_BITMASK_READ_ONLY` and transfers exclusive immutable lifetime ownership to Zed's deleter handle.

---

## 10. Cryptographic Native-Bundle Locks and Zero-Preprocessor Target Variants

### 10.1 Cryptographic Native-Bundle Locks and Transitive Loader-Closure Auditing

**Normative:** Linking external native libraries introduces a supply-chain and dynamic-loader trust boundary beyond Zed source digests. Zed hardens native dependencies through three mechanisms:

1. **Transitive loader-closure pins in `zed.pins`:** `zed.pins` supports `native <target> <lib> <blake3>` entries (optional in default mode; **required under `--strict`** for every non-libc `@foreign` shared library) that cryptographically pin both the foreign library itself and its complete transitive dynamic-loader closure (`DT_NEEDED` on ELF, `@rpath`/install-name closure on Mach-O, DLL import closure on PE).
2. **Embedded binary digest section:** At build and staging time, `zedc` verifies every pinned native library against `zed.pins` and embeds a 32-byte BLAKE3 closure digest inside a read-only `.note.zed.native` (ELF) / `__zedproof` (Mach-O) binary section for runtime and audit inspection.
3. **Private non-executable staging and atomic publication:** Candidate binaries are assembled inside a private staging directory with non-executable permissions, validated against symbol allowlists, `linkPlan` host-path checks, and native-bundle digests, and atomically renamed into their final executable destination only after every check succeeds.

### 10.2 Zero-`#ifdef` Target-Variant Package Directories

**Normative:** Zed has **no conditional-compilation preprocessor** (`#ifdef` / `#[cfg]`) inside `.zed` source files, so every `.zed` file remains unconditionally parsable, formattable, and checkable regardless of host architecture. Platform-specific FFI adapters and OS capability shims are selected declaratively at the package boundary via `zed.manifest`:

```text
variants = "x86_64-linux = linux, aarch64-linux = linux, aarch64-macos = macos, wasm32 = wasm;"
```

1. Each variant directory exposes the identical typed module interface required by the root package; missing or mismatched exports are rejected statically by `zedc check`.
2. `zed.pins` locks the combined digest `BLAKE3(root_manifest || variant_manifest)`, ensuring cross-target builds remain deterministic and reproducible without source-level conditional syntax.

### 10.3 Binary-Level Static Constructor and Destructor Auditing

**Normative:** To prevent foreign libraries from executing ungranted capability code before `main` or after normal exit, `zedc` runs a deterministic, fail-closed binary auditor across linked FFI objects, archives, shared libraries, and standalone executables:

- **ELF64:** Rejects non-empty `.init_array`, `.preinit_array`, `.ctors`, `.fini_array`, `.dtors`, and dynamic tags `DT_INIT`, `DT_INIT_ARRAY`, `DT_PREINIT_ARRAY`.
- **Mach-O 64:** Rejects non-empty `__DATA,__mod_init_func`, `__DATA_CONST,__mod_init_func`, `__DATA,__mod_term_func`, and `LC_ROUTINES_64`.
- **PE/COFF:** Rejects `.CRT$XC*`, `.CRT$XI*`, and TLS callback tables.

Any violation fails linking closed unless the foreign library runs inside a sandboxed `isolate: true` process boundary (§7.1) or carries an explicit audited waiver in `zed.manifest`.

### 10.4 Cross-Language `@foreign` FFI Scope Graphs

**Normative:** Imported `@foreign` C, Wasm, and GPU ABI headers are modeled as read-only external scope nodes with pinned ABI signatures (following the EVCS 2023 Scope Graphs architecture). Resolution, hover, go-to-definition, capture-safe rename, and `zedc abi` share this single cross-language scope interface, keeping foreign symbol identity and ABI layouts synchronized with Zed's type checker and IDE tooling.
