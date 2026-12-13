# Zed Active Roadmap, Engineering Backlog & Reference Software

This document is the single consolidated roadmap and backlog for [`ZedPL/zedc`](https://github.com/ZedPL/zedc) and its companion repositories ([`ZedPL/libzed`](https://github.com/ZedPL/libzed) and [`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks)). It unifies the active path to full self-hosting, Rust retirement, and the `v0.0.1` 7-target release with long-term compiler, runtime, verification, web-server, and ecosystem initiatives.

---

## 1. Active Stabilization & Immediate Milestones

### 1.1 Cross-Review Convergence & Legacy Tracking Cleanup
- [ ] **Batch 2B & Round 3 `/cross-review` closure:** Land remaining confirmed fixes across Rust, `zed/selfhost/`, `verify/lean/`, and `docs/site/`, re-verify `>= 95.0%` unrounded per-file coverage, 4-way differential parity, and pinned Core-0 hardware-PMU scaling suites, and converge to unanimous `VERDICT: READY`.
- [ ] **Atomic legacy tracking cleanup (post-Round-3):** Remove legacy implementation-order ledgers (`docs/plan_dag.md`, `docs/post_bootstrap_parity_ledger.md`, `docs/reference_software.md`, `docs/FUTURE_TODO.md`) and update `xtask` / workspace audit tests atomically once Round 3 closes.

### 1.2 Canonical 4-Space Indentation Reformat
- [ ] **Update `CanonFmt` to 4-space indentation:** Switch canonical indentation in `zed-syntax` and its pure-Zed mirror (`zed/selfhost/syntax/`) from 2 spaces to 4 spaces while preserving 110-column wrapping and idempotence (`canon(canon(x)) == canon(x)`).
- [ ] **Zero-drift repository-wide reformat:** Reformat every `.zed` file across `zed/`, `ZedPL/libzed`, `ZedPL/zed-benchmarks`, and all ```` ```zed ```` code fences in `design/` and `README.md`; verify `r9_design_prompt_verify` and `zedc doc --test --strict-links` pass at 0-drift.

### 1.3 Open Issues `#7`, `#8` & Rezono DBSP Enhancements
- [ ] **Resolve GitHub Issues `#7` and `#8`:** Close all tracked language, diagnostics, and runtime regressions with non-vacuous regression unit tests and hardware-PMU scaling guards.
- [ ] **Rezono DBSP reactive incrementalization:** Harden incremental Z-set delta circuits, multi-way `AltNeu` joins, arrangement CSE sharing, and wave watermark propagation across streaming and reactive workloads (`incremental == batch == kernel`).

---

## 2. Track 2 — C-Parity, Wavefront DP, 1–16 Core PMU Scaling & Universal PE Slim Runtime

- [ ] **C-parity optimization (`ZedPL/zed-benchmarks`):** Close remaining throughput and latency gaps versus GCC/Clang `-O3` C across all 8 multi-domain workloads (`fannkuch_redux`, `nbody`, `spectral_norm`, `binary_trees`, `mandelbrot`, `word_freq_hash`, `json_escape_scan`, `graph_dijkstra`) while maintaining `< 1 MB` stripped binaries, `live_objects() == 0`, and bit-identical outputs.
- [ ] **Staged Levenshtein DP & wavefront schedules:** Lower declarative 2D DP recurrences through `S0` schedule specialization (anti-diagonal wavefront skewing, `O(min(m, n))` ring-buffer storage reuse, cache tiling, and SIMD inner lanes) to match hand-tuned C performance with 4-way differential parity.
- [ ] **1-to-16 core hardware-PMU scaling report:** Measure apples-to-apples wall time, retired instructions (`ZED_BENCH_REQUIRE_PMU=1`), peak RSS, and parallel speedup across `1, 2, 4, 8, 12, 16` cores for both Rust-compiled `zedc` and self-compiled `zedc` (compiling full `zedc`, the 31-program corpus, and multicore runtime workloads).
- [ ] **Universal PE slim runtime (`TargetSpec` specialization):** Complete pure-Zed runtime specialization over `S0` `TargetSpec` ([Runtime and Parallelism §1.4](../design/05-compilation-and-runtime/05-runtime-and-parallelism.md#14-runtime-as-specialized-zed-zero-monolithic-runtime-archive) and [Reactivity and Staging Theory §1.1](../design/05-compilation-and-runtime/07-reactivity-and-staging-theory.md#11-universal-partial-evaluation-across-every-layer-of-zed)) so single-core, `--no-threads`, WASI, and freestanding builds eliminate unused subsystems (`pthreads`, work-stealing, `BigInt`, DBSP, PMU) to `0 B`, automatically downgrade Perceus RC from atomic to non-atomic, and inline hot `FlatVec`/slab/`rc == 1` reuse paths directly into user ZIR.
- [ ] **Issue `#6` work-quantum & heartbeat tuning:** Calibrate minimum parallel work-quantum thresholds (`tau_fork`), lock-free external deque stealing, and zero-copy `PVec` parallel-fold coarsening across 1–16 cores with hardware-PMU regression guards.

---

## 3. Gardel Tier-A Developer & Agent Tooling

- [ ] **Tier-A CLI, LSP & MCP ergonomics:** Polish incremental dirty-cone `zedc lsp`, `zedc mcp`, `zedc dev --json`, `zedc view`/`query`/`edit`/`rewrite`/`diff`, `zedc live-debug`, and `zedc doc --test --strict-links` for sub-100 ms interactive turnaround.
- [ ] **Periodic blind fresh-agent convergence trials:** Evaluate zero-context agents given only [`design/ZED_AUTHORING_PROMPT.md`](../design/ZED_AUTHORING_PROMPT.md) (`zedc skill --full`) and `zedc` on real-world workloads to systematically eliminate diagnostic, repair-menu, and specification friction.

---

## 4. Track 3 — First-Class Bijective Maps (`K <-> V`) & Enum/Wrapper Sweeps

- [ ] **First-class bijective maps (`K <-> V` with `.inv`):**
  - Surface syntax, type checking, and static/dynamic collision safety (`#collision` or injectivity witness) for two-way maps supporting forward `m[k]` and inverse `m.inv[v]`.
  - **Universal PE (`S0`) lowering:** Static bijective maps compile both forward and inverse lookups into zero-heap `.rodata` perfect hashes or dense lookup tables (`0 B` heap, `O(1)` lookup); dynamic bijective maps use a co-indexed Perceus-managed runtime structure.
- [ ] **Enum & trivial wrapper sweeps:** Audit prelude, `libzed`, and `zed/selfhost/` to remove unnecessary trivial wrapper functions/types (enforcing the anti-wrapper rule) and verify zero-overhead niche unboxing across singleton-payload atom wrappers and algebraic unions.

---

## 5. Track 4 — Production Web Server Stack & HttpArena Benchmarks

Reference: **HttpArena** — <https://http-arena.com/>

Build the complete production web-server stack in pure Zed + `libzed.sys.net` / `libzed.proto` to implement, execute, and publish reproducible results across **every** category in the [HttpArena](https://http-arena.com/) benchmark matrix:

- [ ] **Core I/O & concurrency runtime (`libzed.sys.arch` + `libzed.sys.net`):** High-concurrency non-blocking socket multiplexing (`epoll` / `io_uring` on Linux, `kqueue` on macOS, Winsock2/IOCP on Windows) integrated with Zed's capability-gated `Net` port, `CancelGroup` structured cancellation, and Perceus `rc == 1` zero-copy in-place receive/response buffer reuse.
- [ ] **Full multi-protocol pure-Zed server stack (`zed/lib/net/` & `libzed.proto`):**
  - **HTTP/1.1:** pipelining, keep-alive, chunked transfer encoding, streaming multipart file uploads, strict header parsing, and DoS/slowloris bounds.
  - **HTTP/2:** binary framing, HPACK header compression, stream multiplexing, flow-control windows, and ALPN over TLS 1.3.
  - **HTTP/3 (QUIC):** UDP transport, QUIC connection/stream state machine, TLS 1.3 key schedule integration, and QPACK header compression.
  - **gRPC:** HTTP/2 length-prefixed framing + Protobuf wire codec (`libzed.proto`), supporting unary and streaming RPCs.
  - **WebSockets (RFC 6455):** HTTP Upgrade handshake, masked frame parsing/emission, ping/pong/close control frames, and concurrent broadcast fan-out.
- [ ] **Workload primitives & full HttpArena execution:** Fast JSON codecs (Futamura-specialized `struct ... grammar`), streaming on-the-fly response compression (`gzip`/`deflate`/brotli/zstd), static/upload file serving, database-backed endpoints (SQLite via `@foreign` and Zed `store(...)` under concurrent load), and mixed-traffic / resilience stress workloads. Package containerized, CPU-pinned Zed server entries (Production & Tuned categories) and capture throughput, p50/p99/p99.9 latency, memory/RSS, and hardware-PMU profiles.

---

## 6. Track 5 — Novel Optimizer/Lowerer & Formal Machine-Code Verification

References:
- **NoCompiler:** <https://github.com/h5i-dev/NoCompiler> (see §11.3 below)
- **Daniel Lemire:** *"The x86-64 levels do not match the hardware"* (December 9, 2026), <https://lemire.me/blog/2026/12/09/the-x86-64-levels-do-not-match-the-hardware/> and <https://x.com/lemire/status/2130648109193552007>

### 6.1 Novel Optimizer, Lowerer & Microarchitecture Tier Tuning
- [ ] **Next-generation RVSDG optimizer & parameterized lowerer:** Combine algebraic e-graph saturation, layout-abstract deforestation, parameterized `ArchRegModel` Wimmer–Franz SSA register allocation, and register-pressure-aware `ArchSchedModel` instruction scheduling in pure Zed.
- [ ] **x86-64 real-hardware microarchitecture tiers (Lemire follow-ups):**
  - *(Already landed)* `X86_V2_PLUS` (`v2+`), `X86_V3_PLUS` (`v3+`), `X86_V4` SHA decoupling, `X86_V4_PLUS` (`v4+` with AVX-512 `{F,BW,CD,DQ,VL,VBMI,VBMI2,BITALG,VPOPCNTDQ,VNNI,IFMA}`, GFNI, VAES, VPCLMULQDQ), `SSSE3` (`1 << 25`) probe, and AArch64 `ARM_SVE2` / `AARCH64_SVE2`.
  - [ ] Update `--cpu-tiers=multi` default expansion from `baseline,v3,v4` to `baseline,v3+,v4+` and make `v4+` the sole 512-bit auto-vectorization target so Skylake-X runs `v3+` at full clock frequency without 512-bit downclocking.
  - [ ] Decouple EVEX 128/256-bit (`AVX512VL`) predication from 512-bit ZMM lane width in the pure-Zed x86-64 backend.
  - [ ] Migrate `SimdSwizzleU8x16` gating from `SSE41` to `SSSE3` (`pshufb`).
- [ ] **Boundary-only IEEE-754 NaN canonicalization (with Lean 4 proof):** Move `canonicalize_f64_ssa` / `canonicalize_f32_ssa` off inner unboxed arithmetic (`fadd`/`fsub`/`fmul`/`fdiv`/`sqrt`/`fma`) strictly onto observation and boxing boundaries (`box_to_word`, `toBits`/`fromBits`, `signbit`/`copySign`, `totalOrder`/hash, `min`/`max`, binary codecs, `@foreign`/`--c-library` export; preserving `--debug-nan-origin`), backed by a Lean 4 equivalence theorem.

### 6.2 Offline SMT / Lean 4 `bv_decide` & Self-Certifying Machine-Code Verification
- [ ] **ISA-generic `MOp` verification layer + thin per-ISA `IsaLowering`:** Lower emitted native instructions (`x86_64`, `aarch64`, `riscv64`) to a minimal deterministic `MOp` list (`set_reg`, `load`, `store`, `flags`, `branch`, `guard`, `opaque`, `sys`, `ite`) and prove checker soundness once in `verify/lean/ZedVerify.lean` over `MOp`, leaving each ISA only `lower_exact`, `lower_access`, and `lower_sys`.
- [ ] **Self-certifying pure-Zed backend:** Carry `EdgeFact` intervals/congruences, Perceus ownership/reuse tokens, `TerminationCert` measures, and `@cryptosafe` secret taint forward as untrusted per-PC hints + zero-search cutting-plane Presburger certificates re-checked directly on decoded linked binary `.text` words — removing the instruction selector, register allocator, stack layout, and linker from the TCB.
- [ ] **Relational equivalence (`Meets` + `PartialEquiv` => `TotalRefine` & `RelSim`) with offline SMT / Lean `bv_decide`:** Verify straight-line shared-DAG equivalence, cut-point affine/degree-2 loop invariants (`rowMajor`/`mulLe`), `bv_decide` on loop-free branch pairs and peephole/superoptimizer rewrites, and segment-by-segment whole-program replacement (certifying pure-Zed backend vs Cranelift/LLVM parity, `--cpu-tiers` multi-versioning equivalence, and `LivePatchEngine` hot-swaps).
- [ ] **Computed instruction encoding + oracle testing:** Enforce algorithmic REX/VEX/EVEX/ModRM/SIB and AArch64 encoding with `decode(encode(i)) == i` round-trips and single-bit-flip differential verification against `llvm-mc` and QEMU.
- [ ] **Opaque deterministic footprint (`unmodeledStep`), 1-bit `@cryptosafe` trace & standalone binary verifier:** Abstract register-only FP/SIMD steps by exact memory/PC footprint; extend `MOp` with 1-bit `#secret` PC/address-independence plus DOIT/DIT/`Zkt` whitelist checks; pair `native_decide` with strict `--kernel-only` Lean reduction (`--trust=0`, banning `sorryAx`/`@[implemented_by]`/`@[extern]`); ship a standalone zero-compiler-dep binary certificate verifier (`aver-cert` ABC pattern) supporting optional multi-kernel replay (`leanchecker --fresh` / `lean4lean` / `nanoda`).

---

## 7. Full Rust Test & Benchmark Port into Pure Zed

- [ ] **Port all Rust unit & integration tests to pure Zed (`zedc test`):** Translate every test suite across all 22 Rust crates (`crates/*/src/**` unit tests and `crates/*/tests/**` integration/oracle/negative-control suites) into idiomatic pure-Zed `test { ... }` and `test reject <DiagRuleId>` suites executed directly by self-hosted `zedc test`.
- [ ] **Port all `zed-benchkit` hardware-PMU scaling benchmarks to pure Zed (`zedc bench --require-pmu`):** Migrate every `1x -> 8x` dual-metric scaling benchmark (and its `WorkLimitExceeded` / `UnexpectedAllocation` / `SublinearLimitExceeded` negative controls) onto Zed's capability-gated `port(Pmu)` harness so zero regression protection is lost when Rust is retired.

---

## 8. 7-Target `libzed.sys.arch` + Zero-External-SDK Cross-Compilation + WASI vs. Native PMU Benchmark

Full normative engineering specification: [`design/05-compilation-and-runtime/04-codegen-and-targets.md` §7](../design/05-compilation-and-runtime/04-codegen-and-targets.md#7-zero-external-sdk-7-target-cross-compilation-architecture).

- [ ] **Implement `libzed.sys.arch` (`S0`-selected via `TargetSpec` / `BuildEnv`):**
  - `arch/os/{linux,macos,windows,wasi}/`: `vm.zed`, `fs.zed` (capability-confined, zero symlink traversal across `openat2`/`O_NOFOLLOW`/`FILE_FLAG_OPEN_REPARSE_POINT`/WASI preopens), `proc.zed` (incl. Windows `PATH`-only & `cmd.exe` CVE-2024-43402 hardening, Linux `seccomp`/Landlock, macOS Seatbelt, Windows AppContainer), `net.zed` (`epoll`/`io_uring`, `kqueue`, Winsock2/IOCP, WASI), `time_sync.zed`, `console_args.zed` (UTF-8/UTF-16 transcoding), and `pmu.zed`.
  - `arch/isa/{x86_64,aarch64,wasm32}/`: `cryptosafe.zed` (DOIT/DIT/software branchless), `simd.zed`, `atomics.zed`, and `stack_probe.zed`.
- [ ] **Implement all 6 ABI & FFI lowering profiles (`AbiSpec`):** `SysV AMD64` (`x86_64-linux`, `x86_64-macos`), `Win64 x64` (32 B shadow space, `xmm6..15` callee-saved, `__chkstk`, SEH `.pdata`/`.xdata`), `AAPCS64 Linux`, `Apple ARM64` (reserved `x18`, leading `_`, `PAGE21`/`PAGEOFF12`, `MAP_JIT`/`sys_icache_invalidate`), `Windows ARM64` (reserved `x18`, `__chkstk`, ARM64 SEH `.pdata`/`.xdata`), and `Wasm32 WASI`.
- [ ] **Implement built-in pure-Zed binary emitters & zero-external-linker linkers:**
  - **ELF64** (`x86_64-linux`, `aarch64-linux`) static/dynamic linker (`< 1 MB`, `0` `PT_INTERP`/`DT_NEEDED` default).
  - **Mach-O 64** (`x86_64-macos`, `aarch64-macos`) linker with `LC_DYLD_CHAINED_FIXUPS`, thin `/usr/lib/libSystem.B.dylib` stub table, and built-in ad-hoc SHA-256 **`LC_CODE_SIGNATURE`** so Linux/Windows/`zedc.wasm` cross-compile runnable Apple Silicon binaries with zero macOS SDK or `codesign`.
  - **PE32+ / COFF** (`x86_64-windows`, `aarch64-windows`) linker with synthesized IAT (`kernel32.dll`/`ws2_32.dll`/`bcrypt.dll`/`ntdll.dll`), `.pdata`/`.xdata` SEH tables, and `.reloc` ASLR blocks with zero Windows SDK or `link.exe`.
  - **Wasm32 / WASI Preview 1** direct structured emitter (`wasm32-wasi`, optional `--simd128`).
- [ ] **Native vs. WASI (`zedc.wasm`) compile-speed PMU decision benchmark:** Run pinned single-core and `1..16`-core PMU benchmarks compiling full `zedc-Zed` + tests under native `zedc` vs. `zedc.wasm` (`wasmtime`/V8), verify cross-host bit-identity across all 7 targets, and publish measurements.

---

## 9. Rust Retirement Commit, `Bootstrapping` Wiki Page & `v0.0.1` 7-Artifact CI Release

- [ ] **Fold all remaining compiler passes into unified self-hosted `zedc` & verify all 7 retirement criteria:** Complete `stage1 -> stage2 == stage3` hermetic (`PATH=/nonexistent`) bit-for-bit fixpoint, Wheeler Diverse Double-Compiling (`stage2 == alt-stage2`), post-link TCB machine-code audit, 31/31 corpus parity, all ported pure-Zed tests & PMU scaling benchmarks, and zero-Rust fresh-clone build verification ([Self-Hosting and Bootstrap §2.3](../design/06-tooling-and-architecture/02-self-hosting-and-bootstrap.md#rust-compiler-retirement-criteria)).
- [ ] **Archive `rust-bootstrap-v0.1` & land Rust retirement commit:** Permanently preserve the Rust bootstrap host on tag/branch `rust-bootstrap-v0.1` and remove `crates/`, `Cargo.toml`, `Cargo.lock`, and temporary C/Rust bootstrap shims from `main`.
- [ ] **Author `Bootstrapping` wiki page:** Document the full verifiable bootstrap chain from `rust-bootstrap-v0.1`, Wheeler DDC reproduction steps, `zed.bootstrap.zed0.v1` digest verification, and zero-Rust developer build instructions.
- [ ] **Ship `v0.0.1` 7-artifact CI release:** Publish hermetic cross-compiled release assets for all 7 targets (`{x86_64,aarch64}-{linux,macos,windows}` + `wasm32-wasi`) with cross-host bit-identity checks, native platform CI smoke suites, `SHA256SUMS`, `BLAKE3SUMS`, and the signed `BOOTSTRAP.md` chain attestation ([`BOOTSTRAP.md`](../BOOTSTRAP.md)).

---

## 10. Post-`v0.0.1` Compiler, Runtime, Verification & Deferred-Target Backlog

### 10.1 Deferred Hardware Targets (`TargetBlocker` Fail-Closed Until Implemented)
- [ ] **Microcontrollers (`#mcu`):** FPU-less ARM Cortex-M / RISC-V RV32IMAC static-memory (`--total` + `@preallocated` + `@stack`) lowering with `Fixed(m, n)` auto-integerization, shift-add CORDIC transcendentals, ELF emission, and QEMU verification.
- [ ] **Hardware synthesis (`#hdl`):** Static-shape `--total` bounded-queue SDF pipeline synthesis, backward/forward bit-width inference, Bluespec guarded atomic rules, SystemVerilog/FIRRTL emission, and Verilator/Icarus RTL differential simulation.
- [ ] **Distributed cluster execution (`#cluster`):** Partitioned Naiad/DBSP workers, CALM barrier placement, 2-phase content-addressed missing-hash verified ZIR shipping (`MissingHashes` -> `zed-verify` -> local `UnitImage` JIT), and explicit `#lost` fault handling.

### 10.2 Runtime, Verification & Developer Experience Candidates (from Rain Comparative Analysis & EVCS 2023)
- [ ] **Built-in parallel deterministic fault-injection simulator (`zedc sim` / VOPR style):** Multi-seed randomized fault injection over `RtPortHost`/`MockPortHost` with a durable-vs-pending torn-write WAL VFS double, event fault bitmasks, and 1-minimal delta-debugging trace shrinking verifying `live_objects() == 0 && open_resources() == 0` and `#transactional` vs `#idempotent(key)` durability.
- [ ] **Anti-cheating formal verification baseline gate & TLA+ runtime concurrency models:** Lock `verify/lean/ZedVerify.lean` theorem signatures and definition SHA-256 digests with forbidden-bypass scanning (`sorry`/`admit`/`axiom`/`unsafe`/`@[implemented_by]`/`partial`/`opaque`) and tamper self-tests; add TLA+ TLC models with negative ablation for concurrent runtime protocols (`heartbeat_pool`, `cancel_group`, `heap_atomic`, `iter_drop`).
- [ ] **Binary-level FFI static constructor ban & `-MMD` transitive header pinning:** Inspect ELF `.init_array`/`.preinit_array`/`.ctors`/`.fini_array`/`.dtors` and Mach-O `__mod_init_func`/`__mod_term_func` to block load-time capability escapes unless `isolate: true` or explicitly waived in `zed.manifest`.
- [ ] **Global content-addressed LRU-capped build cache (`$ZED_CACHE_DIR`) + `.zedi` interface-hash cutoff:** Precompile embedded prelude and cross-workspace `libzed` units behind a bounded LRU cache for instant warm compiles and `O(edited_units)` incremental rebuilds.
- [ ] **Inline 14–15-byte small-string / small-bytes inside Zed's 16-byte `Word`:** Pack short UTF-8 strings and byte slices directly into `Word` (`UnboxedScalar`) with zero heap allocation and zero Perceus RC traffic while preserving identical value semantics.
- [ ] **Scoped/mockable `Signal` port doubles & `EINTR`-safe absolute monotonic deadlines:** Add `Signal` mock support for deterministic `test with` signal testing and enforce absolute `CLOCK_MONOTONIC` deadline recalculation across `EINTR` in network/policy wait loops.
- [ ] **Cross-language FFI scope interface (EVCS 2023 Scope Graphs):** Reference: Aron Zwaan & Hendrik van Antwerpen, *"Scope Graphs: The Story so Far"* (OASIcs, Vol. 109, EVCS 2023), <https://aronzwaan.github.io/assets/evcs-scope-graphs.pdf>. Model imported `@foreign` C/Wasm/GPU ABI headers as read-only external scope nodes with pinned ABI signatures so hover, go-to-definition, capture-safe rename, and `zedc abi` share one cross-language resolution interface.
- [ ] **Situational optimizations worth profiling:**
  - PLDI 2025 Labeled Union-Find (`x = y + c`) $O(\alpha(n))$ fast-path inside `zed-domains`.
  - Hard polyvariant specialization budget with graceful fallback and PMU before/after measurement in `CompileDag`.
  - Executable Lean 4 differential oracle checking `ZedVerify.lean` computable certificate replayers directly against `zed-verify`.
  - Audited generation-tagged thin C-ABI handle-table kits as reference `@foreign` wrapper templates.
  - Robin Hood open-addressing hash tables with backward-shift deletion for Perceus-unique (`rc == 1`) transient maps in `libzed`.
  - Split-assertion lint and structured JSON depth-cap diagnostics in workspace tooling.

---

## 11. Reference Software to Consult & Flagship Porting Targets

Curated external software systems and architectures to consult for `libzed` design, verification architecture, conformance targets, and flagship pure-Zed ports.

> **Usage rule:** Consult these projects for architectural structure, API ergonomics, edge-case coverage, and conformance criteria. All Zed standard-library and application implementations are authored idiomatically in pure Zed under MIT-compatible licensing, exercising Zed's native static proofs, Perceus memory management, deterministic parallelism, and verification pipeline.

### 11.1 FrankenTorch — Numerical Computing, Tensors & Autograd
- **URL:** <https://frankentorch.com/>
- **Domain:** Clean-room memory-safe tensor library and deterministic autograd engine (PyTorch-class tensor metadata, device/dispatch architecture, CPU/accelerator kernels, serialization, and `nn`/`optim`/`data` layers).
- **`libzed` & ecosystem design value:**
  - Core tensor metadata, shape/stride/view descriptors, broadcasting rules, and zero-copy slicing layered atop Zed's dependent shapes (`[T; d1, ..., dk]`) and `ZirLayout`.
  - Deterministic Autograd Contract (DAC): replayable gradient-graph provenance, checkpointing/serialization interfaces, and reproducible keyed PRNG state (`seededRandom`) across training/evaluation pipelines.
  - Modular split across core tensor descriptors, backend dispatch, lossless tensor/checkpoint codecs, data-loading streams, and differentiable optimizer/loss building blocks.
- **Zed capabilities stressed as a flagship port:**
  - Automatic differentiation (`jvp`, `vjp`, forward-over-reverse `hvp`, Griewank–Walther binomial Revolve & online `Theta` checkpointing, `#notDifferentiable` kink propagation, bit-exact symbolic-vs-AD parity).
  - Dependent tensor shapes, hierarchical `ZirLayout` / GF(2) bank-conflict-free swizzles, cache-blocked SIMD/GPU contractions, and read-only DLPack v1.0 interoperability.
  - Strict IEEE `f64` default with opt-in `@approx` + `FPTaylor` error bounds, `Fixed(m, n)`, and `Quant` (`i1`/`t1_58`/`i2`/`i4`/`i8`/`fp4`/`fp6`/`fp8`/MXFP/NVFP4).
  - 1-core == N-core bit-identical gradient parity, `live_objects() == 0`, and hardware-PMU `1x -> 8x` scaling across tensor sizes and graph depths.

### 11.2 FrankenNetworkX — Graph Algorithms & Network Analysis
- **URL:** <https://franken-networkx.com/>
- **Domain:** High-performance, memory-safe, behavior-compatible graph algorithms and network analysis library (NetworkX-class graph structures, shortest paths, centrality/PageRank, connectivity/SCC, flows/matching, community detection, deterministic serialization).
- **`libzed` & ecosystem porting value:**
  - Clean stress test of Zed's flat CSR and persistent adjacency representations, deterministic traversal/tie-break ordering (`PMap`/`PSet`/ordered edges), and exact observable error semantics via typed `#atom` failure unions rather than dynamic exceptions.
  - Benchmark suite for core graph kernels (Dijkstra, Bellman-Ford, Tarjan SCC, Bourdoncle WTO, PageRank, betweenness/closeness centrality, max-flow, isomorphism/matching) verifying `O(V + E)` / `O((V + E) log V)` hardware-PMU scaling and deterministic multi-core parallelism (`fam` / `ParFork` / `DagSchedule`).
  - Flagship pure-Zed graph library and C-ABI/Python-interoperable native backend (`--c-library`).

### 11.3 NoCompiler — Native Backend Lowering, Encoders & Machine-Code Verification
- **URL:** <https://github.com/h5i-dev/NoCompiler>
- **Domain:** Typed assembly framework (`RV64`, `AArch64`, experimental `Thumb-2`), computed x86-64/AArch64/RV64 machine-code encoders (`nocompiler-asm`), and Lean-4-proved binary memory-safety & relational machine-code equivalence verification (`nocompiler-typed`, `nocompiler-rel`).
- **Architectural ideas consulted for Zed's pure-Zed backend & post-link TCB audit (see §6.2):**
  - ISA-generic `MOp` micro-operation verification layer (`IsaLowering`) proving typed and relational checker soundness once over deterministic micro-ops.
  - Self-certifying backend architecture treating compiler facts as untrusted per-PC hints + zero-search Presburger certificates re-checked on decoded linked binary `.text` words.
  - Relational equivalence (`Meets` + `PartialEquiv` => `TotalRefine` & `RelSim`), cut-point affine/degree-2 invariants, nonlinear hint lemmas (`rowMajor`/`mulLe`), `bv_decide` on loop-free branch pairs, and segment-by-segment whole-program replacement with dead-register/dead-stack maps.
  - Algorithmic instruction encoding (`decode(encode(i)) == i`) tested with single-bit flips against `llvm-mc` and QEMU; opaque deterministic footprint (`unmodeledStep`); dual Lean proof mode (`native_decide` vs `--kernel-only`).
- **Gaps relative to Zed addressed directly by Zed:** Zed supplies its own pure-Zed SSA instruction selector, Wimmer–Franz register allocator, multi-OS zero-external-linker emitters, Lean x86-64 semantics, 1-bit `#secret` PC/address-independence + DOIT/DIT/`Zkt` constant-time trace checks, multicore/atomic RC, jump tables, and auto-vectorized loop lowering.

### 11.4 `llama.cpp` (`llama-cpp`) — Quantized LLM Inference Engine (Port + CPU/GPU Benchmarks)
- **URL:** <https://github.com/ggml-org/llama.cpp>
- **Domain:** Zero-dependency quantized LLM inference, GGUF model/tensor binary format, BPE/SentencePiece tokenization, KV-cache paged attention, FlashAttention, and quantized GEMV/GEMM kernels across CPU SIMD and CUDA/Vulkan GPUs.
- **Zed capabilities stressed as a flagship port:**
  - **Lossless GGUF codec & zero-copy weights:** Declarative `struct ... grammar` GGUF reader/writer paired with Perceus-managed `VfsSlice` memory-mapped weight views (`live_objects() == 0 && open_resources() == 0`).
  - **First-class quantization & precision facets:** Explicit opt-in `Quant` (`i2`/`i4`/`i8`/`q4_k`/`q8_0`/`fp8`/MXFP/NVFP4) and `@approx` + `FPTaylor` error-bound tracking alongside strict IEEE `f64`/`f32` reference parity.
  - **Dual-Strategy Lowering & Universal PE:** `S0` `TargetSpec` specialization emitting AVX2/AVX-512 (`v3+`/`v4+`), NEON/SVE2, and multi-block CUDA/Vulkan GPU kernels from one pure-Zed transformer definition, with zero unused runtime overhead on single-core or edge builds.
  - **Deterministic token generation:** Exact `1-core == N-core` and CPU-vs-GPU logit/token reproducibility under canonical reductions and keyed `seededRandom` sampling.
- **CPU & GPU benchmark targets (`ZedPL/zed-benchmarks`):**
  - Prompt-eval (`pp512` / `pp2048` GEMM) and token-gen (`tg128` / `tg512` memory-bandwidth-bound quantized GEMV + KV-cache FlashAttention) throughput (tok/s), time-to-first-token (TTFT), peak RSS, `1..16`-core CPU hardware-PMU scaling, and CUDA/Vulkan GPU speedups directly against upstream `llama.cpp`.

### 11.5 `PyTorch` (`pytorch`) — Eager/Compiled Tensor Runtime, Autograd & Deep Learning (Port + CPU/GPU Benchmarks)
- **URL:** <https://github.com/pytorch/pytorch>
- **Domain:** Full N-dimensional strided tensor engine, dynamic reverse-mode & higher-order autograd, `nn` modules/layers, `optim` optimizers, `DataLoader` streaming pipelines, checkpoint serialization, and eager-plus-compiled (`torch.compile` / Inductor-class) CPU/GPU kernel fusion.
- **Zed capabilities stressed as a flagship port:**
  - **Dependent tensor shapes & unified AD:** Static compile-time shape/broadcast/unit verification (`[T; d1, ..., dk]`) paired with Zed's built-in `vjp`/`jvp`/`hvp` automatic differentiation, Revolve binomial checkpointing, and `#notDifferentiable` kink propagation (extending §11.1 FrankenTorch to full PyTorch-class operator & training parity).
  - **Zero-overhead kernel fusion & memory reuse:** Weld + e-graph operator fusion (`matmul + bias + gelu + layernorm`), hierarchical `ZirLayout` bank-conflict-free GPU swizzles, Perceus `rc == 1` in-place buffer reuse for activations/gradients, and zero-copy DLPack v1.0 interoperability with Python/C++ ecosystems.
  - **Strict deterministic training:** Reproducible multi-core CPU and multi-block CUDA/Vulkan GPU forward/backward passes without nondeterministic atomic-add gradient drift by default.
- **CPU & GPU benchmark targets (`ZedPL/zed-benchmarks`):**
  - End-to-end forward + backward training step latency, fused attention/MLP/Conv2D/LayerNorm/AdamW microbenchmarks, memory footprint, `1..16`-core CPU hardware-PMU scaling, and CUDA/Vulkan GPU parity directly against PyTorch eager & `torch.compile`.

### 11.6 `JAX` (`jax`) — Composable Functional Program Transformations & Staged Array Computing (Port + CPU/GPU Benchmarks)
- **URL:** <https://github.com/jax-ml/jax>
- **Domain:** Pure functional NumPy-style array computing with composable whole-program transformations (`jit`, `grad`, `vmap`, `pmap`/`shmap`, `scan`, `lax.cond`), XLA-class staged fusion, and deterministic PRNG key splitting.
- **Zed capabilities stressed as a flagship port:**
  - **Native 1-to-1 correspondence with Zed's core calculus:** JAX's pure immutable arrays, explicit PRNG splitting, and composable transforms map directly onto Zed's acyclic DDG morphisms (`fam`/`reindex`/`fold`/`gen`), Universal PE (`S0` `mix` staging ≈ `jax.jit` without Python tracing leaks or tracer side-effect traps!), built-in symbolic/AD `grad`/`jacobian`/`vjp`/`jvp`, automatic vectorization/batching (`vmap` via `fam` lifting), and parallel-by-default multicore/GPU lowering (`pmap`/`shmap`).
  - **Zero tracing overhead & static shape proofs:** Because staging, differentiation, and shape checking live directly in Zed's `O(n log n)` checker + ZIR pipeline, compiled Zed binaries execute with zero interpreter/tracer overhead and `< 1 MB` standalone AOT footprints.
  - **High-precision scientific computing:** Ozaki II high-precision matrix multiplication on Tensor Cores, exact balanced-tree reductions, physical units preserved across `grad`/`vmap`/`scan`, and certified `FPTaylor` error bounds.
- **CPU & GPU benchmark targets (`ZedPL/zed-benchmarks`):**
  - Staged ODE/PDE stencils, batched `vmap(grad(f))` per-example gradients, `scan`-based RNN/state-space models (Mamba/SSM), batched linear algebra (Cholesky/QR/SVD/GEMM), compile-plus-run cold start vs steady-state throughput, `1..16`-core CPU hardware-PMU scaling, and CUDA/Vulkan GPU speedups directly against JAX/XLA.
