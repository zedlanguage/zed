# Zed Active Roadmap, Engineering Backlog & Reference Software

This document is the single consolidated roadmap and backlog for [`ZedPL/zedc`](https://github.com/ZedPL/zedc) and its companion repositories ([`ZedPL/libzed`](https://github.com/ZedPL/libzed) and [`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks)). It unifies the active path to full self-hosting, Rust retirement, and the `v0.0.1` 7-target release with long-term compiler, runtime, verification, web-server, and ecosystem initiatives.

---

## 1. Active Stabilization & Immediate Milestones

### 1.1 Cross-Review Convergence & Legacy Tracking Cleanup
- [ ] **Cross-review closure:** Land remaining confirmed fixes across Rust, `zed/selfhost/`, `verify/lean/`, and `docs/site/`, re-verify `>= 95.0%` unrounded per-file coverage, 4-way differential parity, and pinned Core-0 hardware-PMU scaling suites, and converge to unanimous `VERDICT: READY`.
- [x] **Consolidated roadmap & workspace tracking:** Unified all active roadmap items into `docs/TODO.md` and updated `xtask` / workspace audit tests to verify live workspace structure directly against `docs/TODO.md` and `zed/selfhost/`.
- [x] **Interactive `docs/site/` showcase & repo-wide MathJax validator:** Ordered the 8-lesson landing-page showcase from simplest to most advanced with live symbol hover inspection and inline `"Show values"` unfolding across all 26 interactive browser lessons in `docs/site/`, and validated all repository Markdown MathJax expressions and GFM tables (`0` errors) via `xtask check-mathjax`.

### 1.2 Canonical 4-Space Indentation Reformat
- [ ] **Update `CanonFmt` to 4-space indentation:** Switch canonical indentation in `zed-syntax` and its pure-Zed mirror (`zed/selfhost/syntax/`) from 2 spaces to 4 spaces while preserving 110-column wrapping and idempotence (`canon(canon(x)) == canon(x)`).
- [ ] **Zero-drift repository-wide reformat:** Reformat every `.zed` file across `zed/`, `ZedPL/libzed`, `ZedPL/zed-benchmarks`, and all ```` ```zed ```` code fences in `design/` and `README.md`; verify design-prompt fence verification and `zedc doc --test --strict-links` pass at 0-drift.

### 1.3 Open Issues `#7`, `#8` & Rezono DBSP Enhancements
- [x] **Resolve GitHub Issues `#7` and `#8`:** Landed long-lived multi-output DBSP plan handles (`DbspPlanHandle`, two-phase `prepare`/`commit`/`rollback`, `zed_rt_dbsp_plan_*` in `crates/zed-rt/src/{dbsp_plan*,abi_dbsp_plan}.rs`) and simultaneous seed + edge 2D bilinear mutable-edge `nested_fix` (`zed_rt_dbsp_fix_step_reach_edges`, `DbspBilinear` Lean proof) with regression tests and PMU scaling guards.
- [x] **Rezono DBSP reactive incrementalization:** Hardened incremental Z-set delta circuits, multi-way `AltNeu` joins, arrangement CSE sharing, and wave watermark propagation across streaming and reactive workloads (`incremental == batch == kernel`), backed by `crates/zed-rt/src/{dbsp_plan,dbsp_plan_exec,dbsp_window,abi_dbsp_state}.rs`, selfhost mirrors `zed/selfhost/rt/{dbsp_plan,dbsp_plan_exec,dbsp_plan_view,dbsp_window}.zed`, and differential + hardware-PMU scaling suites `crates/zed-rt/tests/dbsp_hardening_{differential,scaling}.rs`.

---

## 2. C-Parity, Wavefront DP, 1–16 Core PMU Scaling & Universal PE Slim Runtime

- [ ] **C-parity optimization (`ZedPL/zed-benchmarks`):** Close remaining throughput and latency gaps versus GCC/Clang `-O3` C across all 8 multi-domain workloads (`fannkuch_redux`, `nbody`, `spectral_norm`, `binary_trees`, `mandelbrot`, `word_freq_hash`, `json_escape_scan`, `graph_dijkstra`) while maintaining `< 1 MB` stripped binaries, `live_objects() == 0`, and bit-identical outputs.
- [ ] **Staged Levenshtein DP & wavefront schedules:** Lower declarative 2D DP recurrences through `S0` schedule specialization (anti-diagonal wavefront skewing, `O(min(m, n))` ring-buffer storage reuse, cache tiling, and SIMD inner lanes) to match hand-tuned C performance with 4-way differential parity.
- [ ] **1-to-16 core hardware-PMU scaling report:** Measure apples-to-apples wall time, retired instructions (`ZED_BENCH_REQUIRE_PMU=1`), peak RSS, and parallel speedup across `1, 2, 4, 8, 12, 16` cores for both Rust-compiled `zedc` and self-compiled `zedc` (compiling full `zedc`, the 31-program corpus, and multicore runtime workloads).
- [x] **Universal PE slim runtime (`TargetSpec` specialization):** Landed `S0` `TargetSpec` specialization and pre-lowering interprocedural tree-shaking (`crates/zed-codegen/src/tree_shake_cg.rs`, `tree_shake_with_rc`, `SchedulerModel::SerialCooperative` zero-scheduler stripping, and flat unboxed `FlatI64`/`FlatF64` inline Cranelift fast paths) eliminating unused runtime subsystems to `0 B` ([Runtime and Parallelism §1.4](../design/05-compilation-and-runtime/05-runtime-and-parallelism.md#14-runtime-as-specialized-zed-zero-monolithic-runtime-archive)).
- [x] **Issue `#6` work-quantum & heartbeat tuning:** Calibrated minimum parallel work-quantum admission (`MIN_TAU_FORK_US = 30`, `crates/zed-codegen/src/par_fork/admit.rs`), sub-quantum inline canonical-tree `ParFold` fast paths (`rt_par_fold.rs`, `SerialBackend` vs. `PooledBackend` parity), and hardware-PMU regression guards.

---

## 3. Gardel Tier-A Developer & Agent Tooling

- [ ] **Tier-A CLI, LSP & MCP ergonomics:** Polish incremental dirty-cone `zedc lsp`, `zedc mcp`, `zedc dev --json`, `zedc view`/`query`/`edit`/`rewrite`/`diff`, `zedc live-debug`, and `zedc doc --test --strict-links` for sub-100 ms interactive turnaround.
- [ ] **Periodic blind fresh-agent convergence trials:** Evaluate zero-context agents given only [`design/ZED_AUTHORING_PROMPT.md`](../design/ZED_AUTHORING_PROMPT.md) (`zedc skill --full`) and `zedc` on real-world workloads to systematically eliminate diagnostic, repair-menu, and specification friction.

---

## 4. First-Class Bijective Maps (`K <-> V`), Total Constant Maps & Repo-Wide Idiomatic Zed Sweep

- [ ] **First-class bijective maps (`K <-> V` with `.inv`) & total singleton-key constant maps (`K -> V`):**
  - Surface syntax, type checking, and static/dynamic collision safety (`#collision` or injectivity witness) for two-way maps supporting forward `m[k]` and inverse `m.inv[v]`; overwrite semantics remove any prior colliding `k1 <-> v2` entry cleanly before inserting `k2 <-> v2`.
  - **Total singleton-key map literals:** Extend `{ #bic -> 0, #orn -> 1, #eon -> 2 }` map display typing (`infer_facet.rs`) to synthesize exact `guarantee = K` (total `K -> V`) whenever all literal keys are statically known exact singletons — matching total bijective maps `{ #bic <-> 0, #orn <-> 1, #eon <-> 2 }` so `A64_LOGIC[#bic]` needs zero `else #notFound` boilerplate.
  - **Universal PE (`S0`) lowering:** Static maps and bijective maps compile both forward and inverse lookups into zero-heap `.rodata` perfect hashes, dense lookup tables, or folded compile-time immediates (`0 B` heap, `O(1)` lookup); dynamic bijective maps use a co-indexed Perceus-managed runtime structure.
- [ ] **Repo-wide Idiomatic Zed, Magic-Number, Grouped Constant-Map / BiMap & Anti-Wrapper Sweep (`zedc`, `libzed`, `zed-benchmarks`):**
  - Eliminate all bare magic numeric constants (`84` files / `1,515` comparisons — starting with `zed/backend/arm64_full/{mop_rules,ct_verify_rules,ct_verify,encode,encode_ext,decode,mop_verify,ir,ir_cfg_verify,lib,lower*}.zed`, `zed/backend/x64_full/*`, `zed/backend/wasm_full/*`, `zed/backend/{abi,link,mop_verify}/*`, `zed/selfhost/opt/egraph/*`, `zed/bootstrap/stage1/*`, `zed/lib/net/tls13/*`, `zed/lib/ml/llama/*`) and all flat `PREFIX_A = 0; PREFIX_B = 1;` integer constant clusters (`57` files / `757` constants) by converting internal discriminants to bare `#atom`s and grouping numeric opcode/register/wire/ABI families into constant maps (`{ #bic -> 0, ... }`) or bijective maps (`{ #add <-> 0, ... }` with `.inv`) plus `IntervalSet` / atom sets instead of long numeric disjunction chains.
  - Fix any other non-Zed-idiomatic patterns found across `zedc`, `libzed`, and `zed-benchmarks` (removing remaining trivial 1-line wrappers, `RC=2` `.set` fallbacks, manual loops where declarative pipelines/grammars belong, and updating `design/ZED_AUTHORING_PROMPT.md` + `crates/zed-driver/src/skills/*.md` snippets to use total `A64_LOGIC[#bic]` and `K <-> V` once BiMaps land).
  - Verify zero-overhead niche unboxing across singleton-payload atom wrappers and algebraic unions.

---

## 5. Event Loop Reactor, Production Web Server Stack & HttpArena Benchmarks

Reference: **HttpArena** — <https://http-arena.com/> · Normative Event Loop Spec: [`design/03-core-calculus-and-semantics/07-event-loops-and-multiplexed-io.md`](../design/03-core-calculus-and-semantics/07-event-loops-and-multiplexed-io.md)

Build Zed's first-class multiplexed `EventLoop` reactor **first** (§5.1), then assemble the complete live production web-server engine directly on top of it (§5.2) to execute and publish reproducible results across **every** category in the [HttpArena](https://http-arena.com/) benchmark matrix (§5.3):

- [x] **§5.1 First-Class Multiplexed `EventLoop` Reactor (`libzed.sys.arch` + `libzed.sys.event_loop`, prerequisite to §5.2):** *(Landed and audited in `ZedPL/libzed` `src/sys/event_loop/{mod,types,heap,backpressure,supervision,reactor,reactor_lifecycle,channel,bichannel,loop_group,reactor_test,channel_group_test,bench_pmu}.zed`)*
  - **OS multiplexing & watchers (`libzed.sys.arch`):** Non-blocking `io_uring`/`epoll` + `inotify`/`fanotify` (Linux), `kqueue`/`FSEvents` (macOS), IOCP/Winsock2 + `ReadDirectoryChangesW` (Windows), WASI `poll_oneoff`/poll-watcher fallback, `SO_REUSEPORT` thread-per-core sharding, and transport `SO_KEEPALIVE` options.
  - **Multi-port/stream chronological reactor & multi-loop typed channels (`libzed.sys.event_loop`):** Unified `SourceSpec` over ports and Zed `Stream(T)` with per-port `WaitMode` (`#registered(#level | #edge)`, `#poll(interval:, jitter:)`, `#blocking(workers:, readTimeout:)`), dynamic `#attach`/`#detach`, strict chronological `(at, seq)` $`O(\log S)`$ merge with priority tie-breaking and `ZEDRLOG3` replay, `KeepAlivePolicy` (`#transport`, idempotent `#protocol`, `#emit`), `ClosePolicy` / `ReopenPolicy` (`#terminateLoop`, `#removePort`, `#reopen` with `#fixed`/`#linear`/`#exponential` + jitter + `frequencyCap` + `resetAfter` + `#forever`), opt-in `PortState` liveness events (`#portAvailable`, `#portUnavailable`, `#portStateChanged`, `#portBackpressured`, `#portResumed`), `#serial`/`#concurrent`/`#keyed` static race-free dispatch, two-tier hysteresis backpressure (`highWater`/`lowWater`, `maxBytes`, priority-tiered global pause, `maxOpenPorts`), **concurrent multi-loop `LoopGroup` networks connected via bounded unidirectional `Channel(T)` (`#spsc`/`#mpsc`/`#broadcast`) and duplex `BiChannel(A, B)`** (6-state lifecycle FSM solving asymmetric start/shutdown order, `#buffer` vs. `#waitForPeer`, `#drainBuffered` half-close, `#keepChannels` restart handover, Perceus `rc == 1` zero-copy transfer, `S0` compile-time cycle deadlock freedom + single-core cooperative loop fusion, `MockPortHost` + `TestClockRt` tests, and Core-0 PMU scaling).
- [x] **§5.2 Protocol Codecs & Multi-Protocol Pure-Zed Stack (`zed/lib/net/` & `libzed.proto`):** *(Landed in `zed/lib/net/{http1,http1_multipart,http2,hpack,hpack_huffman,http3,qpack_static,quic_frame,grpc,protobuf,router,http_arena,http_arena_endpoints}.zed`, `PortCaps = []`)*
  - **HTTP/1.1:** pipelining, keep-alive, chunked transfer encoding, streaming multipart file uploads, strict header parsing, and DoS/slowloris bounds.
  - **HTTP/2:** binary framing, HPACK header compression, stream multiplexing, flow-control windows, and ALPN over TLS 1.3.
  - **HTTP/3 (QUIC):** UDP transport, QUIC connection/stream state machine, TLS 1.3 key schedule integration, and QPACK header compression.
  - **gRPC:** HTTP/2 length-prefixed framing + Protobuf wire codec (`libzed.proto`), supporting unary and streaming RPCs.
  - **WebSockets (RFC 6455):** HTTP Upgrade handshake, masked frame parsing/emission, ping/pong/close control frames, and concurrent broadcast fan-out.
- [x] **§5.3 Live Web Server Engine (`zed/lib/net/server.zed`) & Full HttpArena Execution (built directly on §5.1 `EventLoop` + §5.2):** *(Landed pure-Zed sharded live web server engine in `zed/lib/net/server{,_conn,_proto,_shard,_test,_parity,_pmu}.zed` and `ZedPL/libzed` `src/http_arena_server/`, plus the 15-category 3-way parity suite and audited SVG charts in `ZedPL/zed-benchmarks` `charts/http_arena_{throughput,latency_pmu,protocols}.svg`; upstream containerized leaderboard submission follows `v0.0.1`)* Bind `zed/lib/net/` onto `EventLoop` (`shards: #perCore`, `#keyed(conn_id)` per-connection pipelining, `rc == 1` zero-copy buffer reuse, TCP/HTTP keep-alive, `highWater`/`maxBytes` DoS backpressure), wire fast JSON codecs (Futamura-specialized `struct ... grammar`), streaming on-the-fly response compression (`gzip`/`deflate`/brotli/zstd), static/upload file serving, database-backed endpoints (SQLite via `@foreign` and Zed `store(...)` under concurrent load), and mixed-traffic / resilience stress workloads.

---

## 6. Novel Optimizer/Lowerer & Formal Machine-Code Verification

References:
- **NoCompiler:** <https://github.com/h5i-dev/NoCompiler> (see §11.3 below)
- **Daniel Lemire:** *"The x86-64 levels do not match the hardware"* (December 9, 2026), <https://lemire.me/blog/2026/12/09/the-x86-64-levels-do-not-match-the-hardware/> and <https://x.com/lemire/status/2130648109193552007>

### 6.1 Novel Optimizer, Lowerer & Microarchitecture Tier Tuning
Full vetted 72-pass comparative audit across **MLIR, LLVM, GCC, Rustc/Cargo, and Cranelift vs. Zed** + 5-stage C-parity & backend roadmap: [`docs/OPTIMIZER_LOWERING_AUDIT_AND_PLAN.md`](OPTIMIZER_LOWERING_AUDIT_AND_PLAN.md).

- [ ] **Scalar `bv_peephole` + `FastDiv`, Safe Middle-End Unblocking, LICM Seed Fix & Slim ELF:**
  - Wire `bv_peephole` (26 Lean-proved rules) + power-of-two shift/mask + Lemire/Montgomery constant-divisor `FastDiv` into `crates/zed-codegen/src/ssa_prim{,_euclid}.rs` (+ selfhost/pure-Zed backends), strictly gated on `ValRepr::UnboxedI64` + `elide_overflow`/`elide_div_zero`.
  - Add per-function `@cryptosafe` skip guards in `zed-opt/src/{laws,fuse}/` + 6-table compaction in `zed-verify/src/{law_replay,fuse_check}/compact.rs`, then remove the whole-module `unsupported_table()` bypass (`guard.rs`, `reuse_fuse_pass.rs`).
  - Fix `crates/zed-stage/src/reactive/seed.rs:156-166` (seed non-reactive called-function params at `LoopInvariant(0)` instead of `WaveReactive(0)`) so already-wired `hoist_invariant_subgraphs` hoists general `Theta` invariants + add `HoistCert` in `zed-verify`.
  - Complete remaining `set_cold_block` cold-path sites (`ssa_prim.rs`, `ssa_prim_euclid.rs`, `ssa_coll.rs`, `coll_ops.rs`) and slim AOT ELFs (`std_backtrace_gimli` + `.eh_frame` removal, `-150..250 KB`, alongside `536 B` Tier-0 static-syscall Linux ELF64 emission).
- [ ] **Mutual Tail-Call SCC Contification, Bounded ZIR Inliner, Unpacked `loop` `Theta`s & Header LICM:**
  - Implement **Mutual Tail-Call SCC Contification** (`contify_scc`) eliminating 10–31-param `CallConv::Tail` stack spills across mutually tail-recursive loops (`nbody`, `word_freq_hash`, `graph_dijkstra`, `json_escape_scan`, `mandelbrot`) + **Bounded Single-Pass ZIR Inliner** (`InlineCert`, `@fuel`/`@cryptosafe` guards, `<= 1.35×` module growth cap).
  - Unpack `loop` generation variables into separate `Theta` slots (`lower_gen_plan.rs:467`) + tighten loop-index domains (`gen/widen.rs:246`), hoist `FlatI64`/`FlatF64` `(ptr, len, tag, rc == 1)` checks out of `Theta`, generalize `proof_opts.rs` to symbolic `0 <= i < xs.len` BCE (`LinearCert`), and add `LSR`, `tree-predcom`, failure-preserving SROA (`SroaCert`), `DemandedBits`, `Gamma` hoist/sink, and `LoopPeel`.
- [ ] **Compact 16 B Pointer-Niche Slab Nodes & Declarative 2D Wavefront Dispatch:**
  - Lower `#leaf | (Tree, Tree)` tagged unions to 8 B nullable pointer-niches + 16 B fixed-size slab nodes (`abi_dual` -> `ssa_lower`, eliminating `binary_trees`'s 56 B tuples & 12.6× cache misses), tighten bounded accumulator inference, and optionally add verified `NoEscape` scoped bump arenas (`RcHeader::ARENA_ALLOCATED`).
  - Replace uncalled `zed_wf_auto_t*` stubs (`ssa_vec_backends.rs:208-219`) with dense flat ring-2 lowering (`indexed.rs`) + real dispatch to the `256×256` `zed_rt_wavefront_tiled_2d_run` runtime kernel, and wire `tile_middle_unswitch_boundaries` into production stencil/loop lowering.
- [ ] **Strict-IEEE Horizontal SLP, General `Theta` SIMD & ML Compiler Pushdown:**
  - Implement strict-IEEE horizontal SLP vectorization first (`spectral_norm` `eval_mat_16`, `mandelbrot` quads, `nbody` pairs — no FMA without `@approx`, zero `#secret` gathers), then vertical `Theta` SIMD (`AVX2`/`AVX512VL`/`NEON`).
  - Merge & wire compiler-pushdown passes (`ml_kernel`, `ml_view`, `online_reduce_fuse`, `quant_gemm_fuse`, `vmap_batch_lift`), extend `egraph_pass` to pure sub-DAGs inside `Theta`/`Gamma`, wire inline `FlatMap`/`SmallString` (`0..=14` B) fast paths, closure defunctionalization, multi-variant niches, `Polymorphization`, real `bilinear_lower` (incl. NTT+CRT), and Revolve checkpoint codegen.
- [ ] **Pure-Zed Backend Code-Quality Parity & Offline Z3/SMT Verification:**
  - Merge & wire all 91 Z3-proved `superopt.zed` rules into `zed/backend/{x64_full,arm64_full,wasm_full}/lower.zed` (Lean 4 `IsaSuperopt` + `MOp` + `llvm-mc`).
  - Upgrade `zed/backend/abi/regalloc.zed` with loop-depth spill weighting, call-boundary splitting, SSA move coalescing, and constant/address rematerialization (`O(N log N)`), add `MachBuffer` short-branch relaxation (`rel8`/`rel32`), built-in pure-Zed linker ICF (`MergeFunctions`), zero-copy `struct ... grammar` fusion, and Offline Z3/SMT verification (`float_interval*`, `interval_bits`, `low_float`).
- [ ] **Compiler-pushdown principle (`llama.cpp`, `PyTorch`/Inductor, `JAX`/XLA lowering inside `zedc`):** Push all general-purpose high-performance lowering tricks discovered while studying `llama.cpp`, `PyTorch`/TorchInductor, and `JAX`/XLA **down into `zedc`** (`zed-stage`, `zed-opt`, `zed-zir`, `zed-codegen`, and `zed/backend/`) so **every** Zed program — not just ML libraries — automatically inherits:
  - Fused dequantize-in-register + SIMD/Tensor-Core GEMV/GEMM micro-kernels from `Quant(...)` facets (`i2`/`i4`/`i8`/`q4_k`/`q8_0`/`fp8`/MXFP/NVFP4);
  - General producer-consumer & epilogue fusion (elementwise + online-softmax/FlashAttention-style multi-pass reduction fusion + matmul epilogues) via Weld + e-graph;
  - Automatic `vjp`/`jvp`/`hvp` differentiation with Revolve binomial checkpointing, activation rematerialization, and Perceus `rc == 1` in-place buffer reuse;
  - Automatic batching/vectorization (`fam`/`reindex` lifting ≈ `vmap`), hyperplane wavefront & stencil tiling with `O(min(m, n))` ring-buffer retention, hierarchical `ZirLayout` bank-conflict-free swizzles, Ozaki II Tensor Core GEMM lowering, and deterministic CPU/GPU placement.
  The pure-Zed `llama-cpp`, `pytorch`, and `jax` ports (§11.4–§11.6) stay deliberately **thin, declarative, and lightweight**, serving as end-to-end validation suites and CPU/GPU benchmarks proving the compiler does the heavy lifting.
- [x] **Full GPU/CPU floating-point & sub-byte integer numeric type family (surface + `zed-num` + `zed-types` + `zed-domains` + CPU/GPU backends):** *(Landed all 15 `FloatFormat` formats `f128`..`f4e2m1` + `e8m0` in `crates/zed-num/src/low_float/spec.rs`, unified `IntWidth` `i1..=i128` / `u1..=u128` / `t1_58` in `packed_int.rs`, and Universal PE lowering in `crates/zed-codegen/src/low_float_emit.rs`)* Flesh out Zed's existing `{f16, bf16, f32, f64}` + `Quant` scale/microscaling types into a complete, unified first-class numeric spectrum matching modern CPU/GPU hardware (NVIDIA Hopper/Blackwell, AMD CDNA3/4, Apple Silicon, AVX-512 `BF16`/`FP16`/`VNNI`/AMX, ARM `BF16`/`I8MM`/`SVE2`):
  - **Floating-point types (with unified `totalOrder` interval domains, physical units, `FPTaylor` error bounds, and AD):**
    - Standard & extended IEEE: `f128` (binary128), `f64` (binary64), `f32` (binary32), `f16` (binary16).
    - Brain & Tensor-Core formats: `bf16` (bfloat16: 1-8-7), `tf32` (TensorFloat-32: 1-8-10).
    - Low-bit GPU / OCP Microscaling (MX) floats: FP8 (`f8e4m3`, `f8e4m3fn`, `f8e4m3fnuz`, `f8e5m2`, `f8e5m2fnuz` / `bf8`), FP6 (`f6e2m3`, `f6e3m2`), FP4 (`f4e2m1` for MXFP4/NVFP4), and pure-exponent shared block-scale carrier `e8m0`.
  - **Fixed-width & sub-byte integer types (unified with Zed's `int[lo..=hi]` lattice — zero impedance mismatch):**
    - Standard register-width signed/unsigned: `i8`/`u8`, `i16`/`u16`, `i32`/`u32`, `i64`/`u64`, `i128`/`u128`.
    - Sub-byte packed GPU/quantization integers: `i1`/`u1` (1-bit XNOR-popcount), `t1_58` (balanced ternary `{-1, 0, +1}`), `i2`/`u2`, `i3`/`u3`, `i4`/`u4` (INT4 Tensor Core `mma`), `i5`/`u5`, `i6`/`u6`, `i7`/`u7` (generally `i<N>` / `u<N>` for `1 <= N <= 128`, semantically equivalent to `int[-2^(N-1)..=2^(N-1)-1]` / `int[0..=2^N-1]` while explicitly specifying packed memory/SIMD/Tensor-Core ABI layout).
  - **Universal PE (`TargetSpec`) hardware lowering & exact fallback:** Emit native PTX/SASS (`mma.sync`/`wgmma`/`tcgen05`), Vulkan/SPIR-V (`SPV_KHR_bfloat16`, `SPV_EXT_float8`, `SPV_KHR_cooperative_matrix`), AVX-512/AMX, and ARM `BF16`/`I8MM` instructions where supported; automatically lower to exact software/narrowest-hardware emulation with IEEE/OCP-MX rounding and mixed-precision accumulator promotion (`f32`/`bf16`) on targets without native support so CPU and GPU outputs stay bit-identical.
- [ ] **x86-64 real-hardware microarchitecture tiers (Lemire follow-ups):**
  - *(Already landed)* `X86_V2_PLUS` (`v2+`), `X86_V3_PLUS` (`v3+`), `X86_V4` SHA decoupling, `X86_V4_PLUS` (`v4+` with AVX-512 `{F,BW,CD,DQ,VL,VBMI,VBMI2,BITALG,VPOPCNTDQ,VNNI,IFMA}`, GFNI, VAES, VPCLMULQDQ), `SSSE3` (`1 << 25`) probe, AArch64 `ARM_SVE2` / `AARCH64_SVE2`, and `--cpu-tiers=multi` default expansion to `baseline,v3+,v4+` with `v4+` sole 512-bit auto-vectorization (`crates/zed-zir/src/intrinsics_tiers.rs:115-149`).
  - [ ] Decouple EVEX 128/256-bit (`AVX512VL`) predication from 512-bit ZMM lane width in the pure-Zed x86-64 backend.
  - [ ] Migrate `SimdSwizzleU8x16` gating from `SSE41` to `SSSE3` (`pshufb`).
- [x] **Boundary-only IEEE-754 NaN canonicalization (with Lean 4 proof):** Move `canonicalize_f64_ssa` / `canonicalize_f32_ssa` off inner unboxed arithmetic (`fadd`/`fsub`/`fmul`/`fdiv`/`sqrt`/`fma`) strictly onto observation and boxing boundaries (`box_to_word`, `toBits`/`fromBits`, `signbit`/`copySign`, `totalOrder`/hash, `min`/`max`, binary codecs, `@foreign`/`--c-library` export; preserving `--debug-nan-origin`), backed by a Lean 4 equivalence theorem.

### 6.2 Offline SMT / Lean 4 `bv_decide` & Self-Certifying Machine-Code Verification
- [ ] **ISA-generic `MOp` verification layer + thin per-ISA `IsaLowering`:** Lower emitted native instructions (`x86_64`, `aarch64`, `riscv64`) to a minimal deterministic `MOp` list (`set_reg`, `load`, `store`, `flags`, `branch`, `guard`, `opaque`, `sys`, `ite`) and prove checker soundness once in `verify/lean/ZedVerify.lean` over `MOp`, leaving each ISA only `lower_exact`, `lower_access`, and `lower_sys`.
- [ ] **Self-certifying pure-Zed backend:** Carry `EdgeFact` intervals/congruences, Perceus ownership/reuse tokens, `TerminationCert` measures, and `@cryptosafe` secret taint forward as untrusted per-PC hints + zero-search cutting-plane Presburger certificates re-checked directly on decoded linked binary `.text` words — removing the instruction selector, register allocator, stack layout, and linker from the TCB.
- [ ] **Relational equivalence (`Meets` + `PartialEquiv` => `TotalRefine` & `RelSim`) with offline SMT / Lean `bv_decide`:** Verify straight-line shared-DAG equivalence, cut-point affine/degree-2 loop invariants (`rowMajor`/`mulLe`), `bv_decide` on loop-free branch pairs and peephole/superoptimizer rewrites, and segment-by-segment whole-program replacement (certifying pure-Zed backend vs Cranelift/LLVM parity, `--cpu-tiers` multi-versioning equivalence, and `LivePatchEngine` hot-swaps).
- [ ] **Computed instruction encoding + oracle testing:** Enforce algorithmic REX/VEX/EVEX/ModRM/SIB and AArch64 encoding with `decode(encode(i)) == i` round-trips and single-bit-flip differential verification against `llvm-mc` and QEMU.
- [x] **Standalone zero-compiler-dep binary certificate verifier (`zed/tooling/zed_cert_verify/`):** Landed pure-Zed standalone ELF + `MOp` + Presburger + 1-bit `@cryptosafe` trace certificate verifier (`zed/tooling/zed_cert_verify/{main,verify_core,elf_reader,mop_check,presburger_check,cryptosafe_trace,cert_codec,cert_format,cert_verify_test,cert_verify_mop_test,cert_verify_pmu,cert_verify_pmu_neg}.zed`) with zero compiler crate dependencies, unit/parity suites, and hardware-PMU scaling + negative controls.
- [ ] **Opaque deterministic footprint (`unmodeledStep`), full Lean `MOp` `@cryptosafe` trace & multi-kernel replay:** Abstract register-only FP/SIMD steps by exact memory/PC footprint in Lean 4; extend `MOp` with full DOIT/DIT/`Zkt` whitelist proofs; pair `native_decide` with strict `--kernel-only` Lean reduction (`--trust=0`, banning `sorryAx`/`@[implemented_by]`/`@[extern]`) and optional multi-kernel replay (`leanchecker --fresh` / `lean4lean` / `nanoda`).

---

## 7. Full Rust Test & Benchmark Port into Pure Zed

- [x] **Port core unit, integration, diagnostic & negative-control tests to pure Zed (`zed/tests/`):** Landed pure-Zed `test { ... }` and `test reject` suites across `zed/tests/{syntax,types_domains,loops_gen,parallel_rc,stage_pe,ad_calculus,effects_caps,diagnostics}/` executed via `zedc test`.
- [x] **Port hardware-PMU scaling benchmarks to pure Zed (`zed/tests/bench_pmu/`):** Landed `1x -> 8x` dual-metric scaling suites and negative controls (`scaling_core.zed`, `scaling_collections.zed`, `scaling_subsystems.zed`, `negative_controls.zed`, `port_harness/pmu_scaling.zed`) on the capability-gated `port(Pmu)` harness.

---

## 8. 7-Target `libzed.sys.arch` + Zero-External-SDK Cross-Compilation + WASI vs. Native PMU Benchmark

Full normative engineering specification: [`design/05-compilation-and-runtime/04-codegen-and-targets.md` §7](../design/05-compilation-and-runtime/04-codegen-and-targets.md#7-zero-external-sdk-7-target-cross-compilation-architecture).

- [x] **Implement `libzed.sys.arch` (`S0`-selected via `TargetSpec` / `BuildEnv`):** *(Landed in `libzed/src/sys/arch/{os/{linux,macos,windows,wasi},isa/{x86_64,aarch64,wasm32}}/`; ongoing platform audit in progress)*
  - `arch/os/{linux,macos,windows,wasi}/`: `vm.zed`, `fs.zed` (capability-confined, zero symlink traversal across `openat2`/`O_NOFOLLOW`/`FILE_FLAG_OPEN_REPARSE_POINT`/WASI preopens), `proc.zed` (incl. Windows `PATH`-only & `cmd.exe` CVE-2024-43402 hardening, Linux `seccomp`/Landlock, macOS Seatbelt, Windows AppContainer), `net.zed` (`epoll`/`io_uring`, `kqueue`, Winsock2/IOCP, WASI), `time_sync.zed`, `console_args.zed` (UTF-8/UTF-16 transcoding), and `pmu.zed`.
  - `arch/isa/{x86_64,aarch64,wasm32}/`: `cryptosafe.zed` (DOIT/DIT/software branchless), `simd.zed`, `atomics.zed`, and `stack_probe.zed`.
- [x] **Implement all 6 ABI & FFI lowering profiles (`AbiSpec` in `zed/backend/abi/` & `zed/backend/link/abi_spec.zed`):** `SysV AMD64` (`x86_64-linux`, `x86_64-macos`), `Win64 x64` (32 B shadow space, `xmm6..15` callee-saved, `__chkstk`, SEH `.pdata`/`.xdata`), `AAPCS64 Linux`, `Apple ARM64` (reserved `x18`, leading `_`, `PAGE21`/`PAGEOFF12`, `MAP_JIT`/`sys_icache_invalidate`), `Windows ARM64` (reserved `x18`, `__chkstk`, ARM64 SEH `.pdata`/`.xdata`), and `Wasm32 WASI`.
- [x] **Implement built-in pure-Zed binary emitters & zero-external-linker linkers (`zed/backend/link/`):**
  - **ELF64** (`x86_64-linux`, `aarch64-linux`) static/dynamic linker (`< 1 MB`, `0` `PT_INTERP`/`DT_NEEDED` default).
  - **Mach-O 64** (`x86_64-macos`, `aarch64-macos`) linker with `LC_DYLD_CHAINED_FIXUPS`, thin `/usr/lib/libSystem.B.dylib` stub table, and built-in ad-hoc SHA-256 **`LC_CODE_SIGNATURE`** so Linux/Windows/`zedc.wasm` cross-compile runnable Apple Silicon binaries with zero macOS SDK or `codesign`.
  - **PE32+ / COFF** (`x86_64-windows`, `aarch64-windows`) linker with synthesized IAT (`kernel32.dll`/`ws2_32.dll`/`bcrypt.dll`/`ntdll.dll`), `.pdata`/`.xdata` SEH tables, and `.reloc` ASLR blocks with zero Windows SDK or `link.exe`.
  - **Wasm32 / WASI Preview 1** direct structured emitter (`wasm32-wasip1` / `wasm32-wasi`, optional `--simd128`).
- [x] **Native vs. WASI (`zedc-wasm32-wasi.wasm`) compile-speed PMU decision benchmark:** Run pinned single-core and `1..16`-core PMU benchmarks compiling full `zedc-Zed` + tests under native `zedc` vs. `zedc-wasm32-wasi.wasm` (`wasmtime`/V8), verify cross-host bit-identity across all 7 targets, and publish measurements.

---

## 9. Pre-Retirement Stub Closure, Rust Retirement Commit, `Bootstrapping` Wiki Page & `v0.0.1` 7-Artifact CI Release

- [ ] **Close EVERY remaining surface/runtime stub & implement the full Collection Query/Filter/Parallel-Short-Circuit spec ([`design/03-03 §3.4.1`](../design/03-core-calculus-and-semantics/03-collections-and-remapping.md#341-collection-quantifiers-parallel-temporal-short-circuiting-witness-search--query-combinators)):**
  - Implement, unit-test, 4-way verify, and hardware-PMU benchmark all collection quantifiers/filters/searches/combinators (`.any`/`.all`/`.none` with `|||`/`&&&` parallel temporal short-circuiting, `@cryptosafe` full-scan, flow-sensitive narrowing, and DBSP $`O(\lvert\Delta\rvert)`$ witness counters; `>< (&&&)` / `>< (|||)`; `.count(p)`, `.isEmpty`/`.nonEmpty` across all collections, `in`/`.contains` on `Array`/`Bytes`, `isSubsetOf`/`isDisjoint`; `.find`/`.findLast`/`.findAny`/`.findKey`/`.findEntry`/`.findMap`/`.only`/`.min`/`.max`/`.minBy`/`.maxBy`/`.minMax`/`.argMin`/`.argMax`/`.topK`/`.bottomK`, `.first`/`.last` non-empty narrowing, `.fold`/`.foldr`/`.reduce`/`.toArray`; `.whereMap`/`for ... where match [scrutinee] { ... }` (implicit + explicit scrutinee)/`.partition` complement-narrowing/`.partitionMap`/`.takeWhile`/`.dropWhile`/`.span`/`.splitWhen`/`.splitBy`/`.startsWith`/`.endsWith`/`.containsSubseq`/`.indexOfSubseq`/`.isSorted`/`.isSortedBy`/`.windows`/`.chunks`/`.chunksExact`/`.pairs`/`.distinct`/`.distinctBy`/`.dedup`/`.dedupBy`/`.frequencies`/`.countsBy`, deprecating `.filter` everywhere in favor of `.where`).
  - Wire runtime `::chars` and UAX #15 Unicode normalization `::nfc`/`::nfd`/`::nfkc`/`::nfkd` `ReadFacet` views, plus remaining `ElabError::UnsupportedExpr` gaps (`RemapReducerKind::CustomFn` on `as`/`into` and block-local `Decl::Method`).
- [ ] **Complete ALL thin / model-only pure-Zed selfhost mirrors (`zed/selfhost/**`):** Upgrade every non-Cranelift model-only mirror across `zed/selfhost/{check,codegen,rt,driver,opt,resolve,stage,verify,zedc}/` (~105 modules) to full executable pure-Zed implementations with complete unit tests, 4-way parity, and PMU scaling before Rust retirement so zero logic is lost when `crates/` is removed.
- [ ] **Fold all remaining compiler passes into unified self-hosted `zedc` & verify all 7 retirement criteria:** Complete `stage1 -> stage2 == stage3` hermetic (`PATH=/nonexistent`) bit-for-bit fixpoint, Wheeler Diverse Double-Compiling (`stage2 == alt-stage2`), post-link TCB machine-code audit, 31/31 corpus parity, all ported pure-Zed tests & PMU scaling benchmarks, and zero-Rust fresh-clone build verification ([Self-Hosting and Bootstrap §2.3](../design/06-tooling-and-architecture/02-self-hosting-and-bootstrap.md#rust-compiler-retirement-criteria)).
- [ ] **Archive `rust-bootstrap-v0.1` & land Rust retirement commit (point of quiescence):** Permanently preserve the Rust bootstrap host on tag/branch `rust-bootstrap-v0.1` and remove `crates/`, `Cargo.toml`, `Cargo.lock`, and temporary C/Rust bootstrap shims from `main`.
- [ ] **Pin & maintain the Trusting-Trust `Bootstrapping` Wiki & Breaking-Change Migration Ledger:** Pin the exact `rust-bootstrap-v0.1` genesis SHA, `v0.0.1` fixpoint SHA-256/BLAKE3 digests, and Wheeler DDC commands in [`docs/wiki/Bootstrapping.md`](wiki/Bootstrapping.md) (synced live to `ZedPL/zedc.wiki/Bootstrapping`), and enforce the **unbroken stepping-stone invariant**: every future breaking syntax, semantics, ABI, CLI, or self-hosting change in Zed-bootstrapped `zedc` MUST append a migration step (`bootstrap-step-N`, parent seed tag, breaking change summary, exact hermetic rebuild command, and fixpoint digest) so any auditor defending against Ken Thompson's *"Reflections on Trusting Trust"* can deterministically walk from `rust-bootstrap-v0.1` (zero prebuilt binaries) to any modern `zedc` release.
- [ ] **Ship `v0.0.1` 7-artifact CI release:** Publish hermetic cross-compiled release assets for all 7 targets (`{x86_64,aarch64}-{linux,macos,windows}` + `wasm32-wasi`) with cross-host bit-identity checks, native platform CI smoke suites, `SHA256SUMS.txt`, `BLAKE3SUMS`, and the signed `BOOTSTRAP.md` chain attestation ([`BOOTSTRAP.md`](../BOOTSTRAP.md)).

---

## 9.2 Post-Retirement Compiler Core Minimization & Standard-Library Pushdown via Universal PE *(FIRST Priority After Rust Retirement — Strictly Before §9.5 and §§10–14)*

*(Starts immediately once Rust is retired and `v0.0.1` reaches quiescence — BEFORE launching the §9.5 full-swarm speed/benchmark/tiny-binary sprint. Unleash parallel audit & refactoring agents across the entire pure-Zed `zedc` codebase.)*

- [ ] **Whole-Compiler Axiomatic Core vs. Library-Pushdown Audit:** Partition every feature, built-in operator, data structure, codec, and runtime helper in pure-Zed `zedc` into:
  1. **Irreducible Axiomatic Core (stays in `zedc`):** Core syntax & grammar, lambda/closure/let/match/loop/`fix`/pattern semantics, set-theoretic refinement/domain/unit/taint/effect/port/order/cost checking, Perceus RC/reuse/uniqueness analysis, built-in AD (`jvp`/`vjp`/`grad`/`hvp`), Universal Partial Evaluation (`S0` PE) & polyvariant specialization, `cross_fn_fuse` deforestation, parallel `CancelGroup`/`ParBool`/`ParFold` scheduling, formal proof/certificate verification, and native/Wasm/GPU codegen & linkers.
  2. **Derivable Language Semantics Pushed Down into Pure-Zed Prelude / Standard Library:** Move non-axiomatic data structures (`Map`, `Set`, dynamic `BiMap` co-indexed tables, `IntervalSet`, `Rope`/`Utf8String` high-level operations, `BTree`, `Deque`, `ZSet`/DBSP operators), collection query/transform/window/dedup/topK combinators, string/bytes normalization & formatting utilities, binary/text codecs, algebra/linalg helpers, and higher-level EOP/resource combinators out of compiler primitives into pure-Zed library modules resolved at compile time and specialized directly into user code via Universal PE (`S0`), polyvariant specialization, `cross_fn_fuse`, and Perceus `RC == 1` in-place reuse.
- [ ] **Strict Compile-Time Latency & Equivalence Guardrail (Judicious Pushdown Gate):**
  - Precompile and cache α-content-addressed `S0` ZIR summaries for embedded prelude and standard-library modules (`$ZED_CACHE_DIR` / `.zedi` interface-hash cutoff) so compiling library-backed language features NEVER re-parses or re-checks library source from scratch and NEVER materially regresses compile time.
  - Every individual pushdown refactoring MUST pass: (1) full before/after bit-identical equivalence across all tests (`stage2 == stage3`, `--interp == --opt release == stripped AOT ELF`), (2) Core-0 PMU compile-time budget verification (no significant compile-latency regression), and (3) `<= O(n log n)` runtime PMU scaling and zero runtime regression vs. the prior compiler primitive.

---

## 9.5 Full-Swarm Speed, Comprehensive Benchmark & Tiny-Binary Sprint *(Immediately After §9.2 Core Minimization — Strictly Before §§10–14)*

*(Starts immediately once §9.2 Core Minimization reaches quiescence — BEFORE starting additional post-pure-Zed feature work such as `libzed` consolidation, QSBR/backlinks, solver-class parity ports, or MCU/Arduino/Copper. Dispatch up to ALL available workers in parallel.)*

- [ ] **Expand `ZedPL/zed-benchmarks` to stress EVERY part of the Zed language — with an idiomatic, relatively naive C baseline for EVERY benchmark:**
  - Every benchmark MUST include a standard, clean, idiomatic C reference implementation written the way an expert C programmer writes to the spec without grinding away on hand-micro-optimizing every cycle (compiled with standard `gcc -O3` / `-march=native`). This C implementation is the baseline every Zed benchmark must beat — preferably by a wide margin where Zed's zero-allocation cross-function fusion, `S0` partial evaluation, Perceus in-place reuse, and auto-parallelization excel.
  - Cover every subsystem: collections/maps/BiMaps/sets/strings/ropes/UTF-8, ADTs & deep pattern matching, closures & zero-RAM cross-function producer-consumer fusion pipelines, DBSP reactive/incremental queries & $d$-D wavefront DP, `struct ... grammar` binary & text parsers/serializers, exact `int`/`BigInt`/`rat` + 15 GPU/CPU float formats + sub-byte ints, Hurwitz algebras (`complex`/`quat`/`oct`) + tensors/linalg/ML + built-in AD (`grad`/`jvp`/`vjp`/`hvp`), graph algorithms, SMT/concolic solver kernels, `@cryptosafe` crypto primitives, `EventLoop`/channels/HTTP/WebSocket/gRPC servers, `1..16`-core parallel work-stealing, `wasm32-wasip1`, and compile-time `S0` partial evaluation.
- [ ] **Full-swarm general-purpose compiled-code speed push (including full live pure-Zed cross-function fusion):** Optimize pure-Zed `zedc` across middle-end RVSDG/ZIR optimization — ensuring full live IR-rewriting cross-function producer-consumer collection fusion (`cross_fn_fuse`: vertical chains, horizontal fan-out, range generators, zipped producers, plus extending to map/nested/general producers), Weld loop fusion, `rec_fuse`, `stream_fuse`, Perceus `RC == 1` in-place reuse & unboxing, `S0` PE specialization, loop/SLP vectorization, register allocation, inlining, and native `x64_full` / `arm64_full` / `wasm_full` lowering (strictly general-purpose compiler optimizations, zero benchmark-specific hacks) to beat the idiomatic C baselines decisively across the entire expanded suite.
- [ ] **Full-swarm tiny-binary push across all 6 native targets + WASI:** Push interprocedural `S0` runtime tree-shaking, dead-code/dead-data elimination, Tier-0/Tier-1 static-syscall & minimal-runtime emission, symbol/`.rodata`/table deduplication, compact unwind/EH metadata, and linker compaction to make standalone compiled binaries as tiny as possible across small utilities, parsers, servers, and large programs.
- [ ] **Mandatory Equivalence & $\le O(n \log n)$ Scaling Gate on EVERY Change:** Every optimization and binary-size change MUST include:
  1. **Correctness & completeness unit tests + before/after equivalence verification:** Prove bit-for-bit identical results and identical test pass outcomes before vs. after across all execution tiers (`--interp == --opt off == --opt release == stripped AOT ELF` + selfhost `stage2 == stage3`).
  2. **Strict $\le O(n \log n)$ hardware-PMU scaling proofs (`ZED_BENCH_REQUIRE_PMU=1`):** Verify both the compiler pass and generated runtime code scale at **at most $O(n \log n)$** (`1x -> 8x` PMU instructions & heap bytes `<= 9.0x` preferred / `< 10.5x` hard cap for $`O(n)`$ / $`O(n \log n)`$, `<= 1.5x` for $`O(1)`$, `<= 2.0x` for $`O(\log n)`$) with fail-closed negative controls proving every check can fail, plus recorded before/after wall/instruction speedups and stripped ELF byte reductions.

---

## 10. Post-`v0.0.1` Compiler, Runtime, Verification & Deferred-Target Backlog *(After §9.5 Sprint)*

### 10.0 Two-Axis `S0` Compiler Specialization (`HostSpec × TargetProfile`), Modular Entry Points & Compact Release Matrix *(Immediately After §9.5)*
- Full normative specification: [`design/05-04 Part 2 §7.7`](../design/05-compilation-and-runtime/04-codegen-and-targets-part2.md#77-two-axis-s0-compiler-specialization-hostspec--targetprofile-modular-entry-points--compact-release-matrix).
- [ ] **Factor pure-Zed `zedc` into a `TargetProfile`-parameterized compiler library (`compile_with_profile`, `run_cli_with_profile`)** with orthogonal `S0` specialization along BOTH:
  1. **`HostSpec`** (the platform `zedc` itself runs on — e.g. native `{x86_64,aarch64}-{linux,macos,windows}` or `wasm32-wasip1`, specializing away single-core schedulers, atomic RC, unused OS adapters, and irrelevant host numeric implementations), AND
  2. **`TargetProfile`** (the exact set of output backends & capabilities compiled into that `zedc` build — independent of `HostSpec` — so `S0` PE + interprocedural tree-shaking strips every unrequested ISA lowerer, encoder, linker, GPU backend, MCU backend, and unused numeric emulation table down to `0` dead bytes).
- [ ] **Expose modular entry points:** `main` (`PROFILE_ALL` universal cross-compiler), `main_self` (`PROFILE_SELF` / `profile_same_as(HOST_SPEC)` compact same-arch-only compiler), `main_cpu_only` (GPU-less CPU+Wasm compute), `main_wasm_only` (tiny Wasm/playground build), and composable MCU/embedded profiles (`main_mcu_avr`, `main_mcu_cortex_m`, `main_mcu_rv32`) with fail-closed `#targetNotCompiledIn` diagnostics and bit-for-bit output equivalence (`zedc-<host>-self == zedc-<host>-full`).
- [ ] **Expand the CI release matrix** beyond `wasm32-wasi` to ship native builds for every OS/arch in BOTH flavors: `zedc-<host>-full` (fully general) AND `zedc-<host>-self` (same-arch-only specialized compact build), plus `zedc-wasm32-wasi.wasm` (`full` + compact `wasm-only`) and specialized CPU-only / MCU profiles.

### 10.1 Deferred Hardware Targets (`TargetBlocker` Fail-Closed Until Implemented)
- [ ] **Microcontrollers (`#mcu`):** FPU-less ARM Cortex-M / RISC-V RV32IMAC static-memory (`--total` + `@preallocated` + `@stack`) lowering with `Fixed(m, n)` auto-integerization, shift-add CORDIC transcendentals, ELF emission, and QEMU verification.
- [ ] **Hardware synthesis (`#hdl`):** Static-shape `--total` bounded-queue SDF pipeline synthesis, backward/forward bit-width inference, Bluespec guarded atomic rules, SystemVerilog/FIRRTL emission, and Verilator/Icarus RTL differential simulation.
- [ ] **Distributed cluster execution (`#cluster`):** Partitioned Naiad/DBSP workers, CALM barrier placement, 2-phase content-addressed missing-hash verified ZIR shipping (`MissingHashes` -> `zed-verify` -> local `UnitImage` JIT), and explicit `#lost` fault handling.

### 10.2 Runtime, Verification & Developer Experience Candidates (from Rain Comparative Analysis & EVCS 2023)
- [x] **Built-in parallel deterministic fault-injection simulator (`zedc sim` / VOPR style):** Landed multi-seed randomized fault injection over `RtPortHost`/`MockPortHost` with a durable-vs-pending torn-write WAL VFS double, event fault bitmasks, and 1-minimal delta-debugging trace shrinking verifying `live_objects() == 0 && open_resources() == 0` and `#transactional` vs `#idempotent(key)` durability (`crates/zed-rt/src/port_fault_{sim,wal}.rs`, `crates/zed-rt/tests/port_fault_sim_{tests,scaling}.rs`, `zed/lib/sim/{fault_sim,wal_vfs,shrink,sim_test}.zed`, and `zed/selfhost/rt/port_fault_{sim,wal}.zed`).
- [x] **Anti-cheating formal verification baseline gate & TLA+ runtime concurrency models:** Landed `crates/xtask/src/lean_gate{,_lex,_sha256,_tests}.rs` (`xtask check-lean-gate` locking `verify/lean/ZedVerify.lean`'s `374` verified kernel theorems, `374` `#print axioms` guards, `385` defs, and SHA-256 baseline with forbidden-bypass scanning for `sorry`/`admit`/`axiom`/`unsafe`/`@[implemented_by]`/`partial`/`opaque` and tamper self-tests) alongside pure-Zed TLA+ concurrency models with negative ablation (`ZedPL/libzed` `src/tla_model/{checker,pool_cancel,heap_iter_drop,tla_test,parity_driver,bench_pmu}.zed`).
- [ ] **Binary-level FFI static constructor ban & `-MMD` transitive header pinning:** Inspect ELF `.init_array`/`.preinit_array`/`.ctors`/`.fini_array`/`.dtors` and Mach-O `__mod_init_func`/`__mod_term_func` to block load-time capability escapes unless `isolate: true` or explicitly waived in `zed.manifest`.
- [ ] **Global content-addressed LRU-capped build cache (`$ZED_CACHE_DIR`) + `.zedi` interface-hash cutoff:** Precompile embedded prelude and cross-workspace `libzed` units behind a bounded LRU cache for instant warm compiles and `O(edited_units)` incremental rebuilds.
- [x] **Inline `SmallString` / `SmallBytes` (`0..=14` bytes) & flat unboxed collections (`FlatI64`/`FlatF64`/`FlatMap`):** Pack short UTF-8 strings and byte slices (`0..=14` bytes, `SMALL_INLINE_CAP = 14` in `crates/zed-rt/src/word_small.rs`) inline with zero heap allocation and zero Perceus RC traffic, and store dense numeric arrays and maps in unboxed `FlatI64`/`FlatF64`/`FlatMap` carriers (`flat_vec.rs`, `map_fast.rs`) while preserving identical value semantics.
- [x] **Scoped/mockable `Signal` port doubles & `EINTR`-safe absolute monotonic deadlines:** Landed and audited in `ZedPL/libzed` `src/sys/signal_deadline/{signal_port,deadline,sig_deadline_test}.zed` with deterministic signal port doubles and absolute `CLOCK_MONOTONIC` deadline recalculation across `EINTR`.
- [ ] **Cross-language FFI scope interface (EVCS 2023 Scope Graphs):** Reference: Aron Zwaan & Hendrik van Antwerpen, *"Scope Graphs: The Story so Far"* (OASIcs, Vol. 109, EVCS 2023), <https://aronzwaan.github.io/assets/evcs-scope-graphs.pdf>. Model imported `@foreign` C/Wasm/GPU ABI headers as read-only external scope nodes with pinned ABI signatures so hover, go-to-definition, capture-safe rename, and `zedc abi` share one cross-language resolution interface.
- [ ] **Situational optimizations worth profiling:**
  - PLDI 2025 Labeled Union-Find (`x = y + c`) $O(\alpha(n))$ fast-path inside `zed-domains`.
  - Hard polyvariant specialization budget with graceful fallback and PMU before/after measurement in `CompileDag`.
  - Executable Lean 4 differential oracle checking `ZedVerify.lean` computable certificate replayers directly against `zed-verify`.
  - Audited generation-tagged thin C-ABI handle-table kits as reference `@foreign` wrapper templates.
  - Robin Hood open-addressing hash tables with backward-shift deletion for Perceus-unique (`rc == 1`) transient maps in `libzed`.
  - Split-assertion lint and structured JSON depth-cap diagnostics in workspace tooling.

### 10.3 Offline SMT Codegen/GPU Static Optimizer, Structure-Aware Concolic Fuzzer, Pure-Zed `libzed.smt` & Extensible AST/ZIR Checker Plugins
*(Scheduled post-`v0.0.1` after current release stabilization, C-parity benchmarks, cross-review convergence, bijective maps, 4-space reformat, and Rust retirement — strictly keeping core `zed-check` free of NP-complete search and wall-clock timeouts.)*

- [ ] **Offline Symbolic Execution & SMT Optimizer/Validator for Native JIT, `--cpu-tiers`, and GPU Kernels (extending §6.2):**
  - **Path-sensitive ZIR/`MOp` symbolic equivalence & lowering synthesis:** Symbolically execute loop-free and cut-point segments across pre-opt ZIR, post-opt ZIR, and lowered x86-64/AArch64/Wasm32/PTX/SPIR-V `MOp` sequences to discover missing bitvector/algebraic rewrite rules, cost-model-guided lowering thresholds (`lea`/`cmov`/`bitselect`/BMI2/AVX-512VL/Lemire-`FastDiv`), and `--cpu-tiers` / `LivePatchEngine` relational equivalence proofs — emitting deterministic static lookup tables and Lean 4 `bv_decide` theorems (`verify/lean/ZedVerify.lean`).
  - **GPU kernel SMT optimization & verification:** Synthesize and verify bank-conflict-free GF(2)/affine `ZirLayout` shared-memory swizzles across warp/wavefront lanes, prove coalesced aligned warp memory transactions over packed `Quant`/low-bit float tensors (`f4e2m1`..`bf16`), check warp barrier-divergence freedom and intra-tile shared-memory race freedom, and tighten ULP/error bounds alongside `FPTaylor` for fused `@approx` / Ozaki II kernels.
  - **Constant-time & boundary-NaN relational checks:** Mechanically verify `@cryptosafe` 1-bit `#secret` PC/address non-interference and boundary-only NaN canonicalization equivalence across every offline-synthesized lowering rule.
- [ ] **Concolic & Structure-Aware Compiler + Binary Format Fuzzer (`zedc fuzz`):**
  - **Structure-aware, path-solving fuzzer for `zedc` (`zed-fuzz-smt`):** Track code and data flow (arithmetic, bitwise operations, comparisons, and conditional jumps) through `zed-domains`, `zed-opt`, `zed-verify`, `zed-codegen`, and `zed/backend/link/` (ELF/Mach-O/PE/Wasm linkers); negate uncovered branch guards and solve path constraints to synthesize edge-case `.zed` programs and ZIR graphs checked against the 4-way + `Stage2 == Stage3` differential oracle (`live_objects() == 0`), with automatic 1-minimal reproducer shrinking.
  - **Relational input-structure inference & grammar-guided format fuzzing:** Combine Zed's declarative `struct ... grammar` constraints (GGUF, ZIP/RAR5, HTTP/2, QUIC, Protobuf, TCP/IP, ELF/Mach-O/PE) with dynamic taint + SMT relation inference over opaque/FFI parsers to automatically discover inter-field input relationships — size/length fields, offsets/indices, counts, discriminated tags, and checksums (CRC32/Adler32/hash bypass + automatic recomputation) — enabling coherent structural mutations that reach deep parser/protocol paths on early iterations.
- [ ] **Pure-Zed SMT Solver Library (`libzed.smt`) with Pluggable SAT/MILP Backend:**
  - **Core engine:** Clean-room pure-Zed CDCL SAT core (2-watched literals, VSIDS/LRB, 1-UIP learning, Luby/EMA restarts, vivification, subsumption) using unboxed `FlatI64`/`FlatVec` clause arenas, Perceus `rc == 1` in-place watch-list mutation, deterministic `@fuel` step budgets (zero wall-clock nondeterminism), and deterministic `1-core == N-core` cube-and-conquer parallel search (`ParFork`/`CancelGroup`).
  - **Pluggable SAT/MILP core bridge:** Abstract the clause/solver kernel interface so `libzed.smt` can swap between its pure-Zed CDCL core and pluggable external SAT/MILP backends for head-to-head benchmarking and specialized workloads.
  - **Compiler & security CDCL(T) theories:** `QF_BV` (word-level rewriting + `zed-domains` interval/known-bits propagation + bit-blasting), `QF_LIA`/`QF_IDL` (exact rational Simplex + cutting planes), `QF_ABV` (arrays/memory buffers), `QF_FP` (IEEE-754 + GPU low-bit floats), and `QF_UFBV` (uninterpreted checksums/opaque calls), emitting independently checkable `LRAT`/`Farkas`/`Alethe` UNSAT proof certificates.
- [ ] **Extensible Zed Checker via Custom AST / ZIR Static Analysis Plugins (`@analyzer` & Rung-8 Certificates):**
  - **Strict complexity & soundness boundary:** Core `zed-check` remains inviolably $O(n \log n)$ with zero built-in SMT or NP-complete search; custom user analyzers run strictly opt-in (`zed.manifest` `[check.analyzers]`, `zedc check --analyzers`, `zedc verify --smt`, or a non-blocking background LSP lane) inside sandboxed `PortCaps = []` Wasm/native modules under deterministic `@fuel` budgets and content-addressed `(analyzer_hash, unit_interface_hash)` caching.
  - **Immutable compiler IR API (`libzed.meta`):** Expose versioned read-only views of the parsed/resolved AST (`AstModule`, spans, attributes, `struct ... grammar`), `ScopeGraph` (including FFI scopes), and typed ZIR + `EdgeFact` domains (intervals, congruences, known-bits, shapes, units, Perceus ownership, `PortCaps`, `@cryptosafe` taint, `ThetaWavefrontSpec`).
  - **Safe structured outputs:** Analyzers return ONLY (1) typed diagnostics (`Diagnostic` with machine-applicable `RepairEdit` menus surfaced uniformly across CLI, `zedc lsp`, VS Code, and `zedc mcp`) and/or (2) compact Rung-8 proof certificates (`Presburger`/`Farkas`, `LRAT`/`Alethe`, `RelSim`/`MOp`) independently verified in deterministic $O(|C|)$ time by the tiny trusted kernel `zed-verify` — allowing third-party `libzed.smt`-powered analyzers to discharge hard proof obligations without ever entering the TCB.

### 10.4 Post-Retirement Compiler-Pushdown Survey & Solver-Class Parity Benchmarking
*(Strictly scheduled **after** pre-`v0.0.1` quiescence, full Rust/spec/Zed/test/benchmark alignment, and full retirement of the Rust compiler, Rust tests, and Rust benchmarks — alongside §10.3.)*

- [ ] **Optimizer, Lowerer & Auto-Vectorizer Gap Survey (Compiler-Pushdown Pass):**
  - Audit representative hand-optimized Rust and C combinatorial/numerical solver kernels for target-specific optimizations, bit-parallel / SIMD vectorization patterns, branchless lowering idioms, memory-layout / cache-blocking strategies, and hot-loop specializations, cataloging any remaining gaps in `zedc`'s optimizer, lowerer, register allocator, and auto-vectorizer that would prevent a **simple, lightweight, hardware-agnostic pure-Zed implementation** from matching hand-tuned native performance.
  - Push every general optimization down into `zedc`'s middle-end and native backends (`--cpu-tiers`, SIMD/EVL/bit-manipulation lowering, in-place Perceus mutation, branchless `select`/predicate lowering, loop/prefetch/layout lowering) so *all* Zed programs benefit automatically without manual target-specific tuning.
- [ ] **Idiomatic Pure-Zed Solver Benchmarks & Head-to-Head PMU Parity:**
  - Benchmark clean, idiomatic, hardware-agnostic pure-Zed solver kernels directly against hand-tuned Rust/C baselines using Core-0 hardware-PMU counters and multi-core runs, iteratively closing compiler/backend gaps in `zedc` until pure-Zed achieves ~1.0× parity without unsafe pointers or target-specific intrinsics.

### 10.5 Post-`v0.0.1` Pure-Zed Native Backend Lowering & Lean 4 Encoder/Flag Verification Wave (from `clever-wasm` Study)
*(Scheduled post-`v0.0.1` alongside §10.3 and §10.4 to harden and accelerate the pure-Zed native `x64_full` / `arm64_full` / `wasm_full` backends and `verify/lean/ZedVerify.lean` after Rust/Cranelift retirement.)*

- [ ] **Early-Return Shrink-Wrapping Before Prologue (`zed/backend/x64_full/lower.zed`, `zed/backend/arm64_full/lower.zed`):**
  - Detect closed base-case early-return prefixes (`if arg cmp C { return base }`) with no other incoming CFG edges and emit them *before* callee-saved register pushes, frame setup, and stack-depth guards so recursive base cases and fast-path guard returns execute with zero prologue/epilogue overhead.
- [ ] **General 1- & 2-Target CFG If-Conversion to `CMOV`/`CSEL` (`zed/backend/x64_full/lower_ops.zed`, `zed/backend/arm64_full/lower_ops.zed`):**
  - Extend `x64_full`/`arm64_full` beyond DOIT `min`/`max`/`abs`/`cond_inc` peepholes to convert general short, pure, trap-free `if c { x = A } else { y = B }` (supporting `x == y`, `x != y`, and 1-arm `if-then`) into branchless `cmov`/`csel`, evaluating pure arms before the comparison so flags never spill and boolean values never materialize.
- [ ] **AArch64 `CCMP`/`CCMN` Predicate-Chain Fusion & 4-Instruction `div_s` Overflow Guard (`zed/backend/arm64_full/encode.zed`, `zed/backend/arm64_full/superopt_peephole.zed`):**
  - Add `CCMP`/`CCMN` (immediate and register) encoders and fuse multi-constant `&&`/`||` comparison chains (`(x == c1) || (x == c2) || ...`, including masked variants) into branchless `cmp; ccmp; ccmp` sequences; lower signed division overflow guards via `cbz; cmn wb, #1; ccmp wa, #1, #0, eq; b.vs`.
- [ ] **Associative-Accumulator TRE + 1-Level Base-Case Specialization (`zed-opt` / `zed/selfhost/opt/converge/`):**
  - Leverage Zed's statically certified associativity/commutativity facts (`+`, `*`, `&`, `|`, `^`, and general user-certified associative monoids) to lower `f(x) = base ? b : lhs(x) (+) f(step(x))` into a tail-accumulator loop and short-circuit 1 level of base-case check before remaining recursive calls.
- [ ] **Runtime Power-of-2 Fast Path for Dynamic Unsigned Remainder (`zed/backend/x64_full/lower_ops.zed`, `zed/backend/arm64_full/lower_ops.zed`):**
  - When an unsigned modulo divisor `d` is dynamic (not statically known constant/power-of-2), emit a branch-predicted `(d & (d - 1)) == 0 ? a & (d - 1) : a %u d` fast path for hash-table probing and ring-buffer indexing.
- [ ] **Single-Compare Signed Bounds Guard (`ea <=s len - 8`), Dynamic 1D/2D Loop Bounds Hoisting & Native Loop Idioms (`x64_full`, `arm64_full`, `wasm_full`):**
  - For runtime bounds checks that cannot be statically eliminated (dynamic slices, Wasm linear memory in `wasm_full` / Genie), use a single signed comparison against `len - 8` (covering both non-negativity and upper bound in one branch), hoist dynamic 1D/2D counted-loop bounds checks to the preheader, and recognize constant-fill (`vmovdqu` 32B / `stp xzr, xzr` 16B), 4×-unrolled strided fill, block copy (`xmm` / `ldp`/`stp`), and 2× straight-line counted-loop unrolling directly in the pure-Zed native backends.
- [ ] **ARM64 Logical Bitmask Immediate Encoder & Straight-Line Store-to-Load Forwarding (`zed/backend/arm64_full/encode.zed`, `zed/backend/x64_full/lower.zed`):**
  - Encode repeating-element ARM64 `N:immr:imms` bitmask immediates directly in single-instruction `AND`/`ORR`/`EOR`, and forward exact-width straight-line stores to immediately following loads in pure-Zed lowering.
- [ ] **Machine-Checked Lean 4 (`--trust=0`) Laws for Shipped Instruction Encoders, Branch-Displacement Fits & `RFLAGS`/`NZCV` Semantics (`verify/lean/ZedVerify.lean`):**
  - Extend `verify/lean/ZedVerify.lean` with bit-vector (`bv_decide`) theorems over our shipped `x64_full`/`arm64_full` encoders proving bit-exact encode/decode round-trips, fail-closed signed branch-displacement fit checks (preventing silent truncation), register-allocation disjointness, `ea <=s len - 8` bounds-guard equivalence, runtime power-of-2 remainder equivalence, and `RFLAGS`/`NZCV` condition-flag semantics for compare-branch fusion, `CCMP` chains, and `CMOV`/`CSEL` if-conversion.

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

### 11.4 `llama.cpp` (`llama-cpp`) — Lightweight Pure-Zed Port (`zed/lib/ml/llama/`, Landed) & Compiler-Pushdown CPU/GPU Benchmark
- **URL:** <https://github.com/ggml-org/llama.cpp>
- **Compiler-Pushdown Goal:** Keep the pure-Zed `llama-cpp` library itself **minimal and declarative** (a concise GGUF `struct ... grammar`, BPE/SentencePiece tokenizer, and readable mathematical transformer/attention recurrences). Push **every** low-level performance trick into `zedc` so all Zed programs benefit automatically:
  - **Fused block-quantized SIMD/GPU lowering in `zedc`:** Lower `Quant` (`i2`/`i4`/`i8`/`q4_k`/`q8_0`/`fp8`/MXFP/NVFP4) dot products and GEMV/GEMM directly into unpack-in-register AVX2/AVX-512 (`v3+`/`v4+`), NEON/SVE2, and multi-block CUDA/Vulkan Tensor-Core micro-kernels (paired with `@approx` + `FPTaylor` error bounds and strict IEEE reference parity).
  - **Automatic online-softmax / FlashAttention & KV-cache ring-buffer lowering in `zedc`:** Fuse nested `fam`/`fold` attention reductions into SRAM/cache-tiled single-pass kernels and lower sliding KV-cache generations via `ThetaRetentionSpec` + Perceus `rc == 1` in-place buffer reuse + zero-copy `VfsSlice` mmap views (`live_objects() == 0 && open_resources() == 0`).
  - **Universal PE (`S0`) target specialization:** Strip unused runtime/threading automatically on single-core/edge targets while guaranteeing exact `1-core == N-core` and CPU-vs-GPU deterministic token generation via canonical reductions and keyed `seededRandom`.
- **CPU & GPU benchmark targets (`ZedPL/zed-benchmarks`):**
  - Prompt-eval (`pp512` / `pp2048` GEMM) and token-gen (`tg128` / `tg512` memory-bandwidth-bound quantized GEMV + KV-cache FlashAttention) throughput (tok/s), time-to-first-token (TTFT), peak RSS, `1..16`-core CPU hardware-PMU scaling, and CUDA/Vulkan GPU speedups directly against upstream `llama.cpp`.

### 11.5 `PyTorch` (`pytorch`) — Lightweight Pure-Zed Port (`zed/lib/ml/torch/`, Landed) & Compiler-Pushdown CPU/GPU Benchmark
- **URL:** <https://github.com/pytorch/pytorch>
- **Compiler-Pushdown Goal:** Keep the pure-Zed `pytorch` port a **thin, ergonomic tensor/`nn`/`optim` API layer** with zero handwritten assembly kernels or custom graph-compiler runtime — push all PyTorch/TorchInductor/Triton-class optimizations directly into `zedc` so every Zed program gains them:
  - **General operator & epilogue fusion in `zedc`:** Fuse arbitrary elementwise, reduction, normalization, and contraction subgraphs (`matmul + bias + gelu + layernorm`, `AdamW` parameter updates) via Weld + e-graph + `ZirLayout` bank-conflict-free swizzles and auto-layout selection.
  - **Compiler-native AD & memory planning in `zedc`:** Built-in dependent-shape (`[T; d1, ..., dk]`) static checks, `vjp`/`jvp`/`hvp` differentiation, Griewank–Walther Revolve binomial checkpointing, `#notDifferentiable` kink propagation, Perceus `rc == 1` activation/gradient buffer reuse, and zero-copy DLPack v1.0 interop (extending §11.1 FrankenTorch).
  - **Deterministic multicore CPU & GPU lowering:** Reproducible forward/backward execution across cores and CUDA/Vulkan GPUs without nondeterministic atomic-add gradient drift by default.
- **CPU & GPU benchmark targets (`ZedPL/zed-benchmarks`):**
  - End-to-end forward + backward training step latency, fused attention/MLP/Conv2D/LayerNorm/AdamW microbenchmarks, memory footprint, `1..16`-core CPU hardware-PMU scaling, and CUDA/Vulkan GPU parity directly against PyTorch eager & `torch.compile`.

### 11.6 `JAX` (`jax`) — Lightweight Pure-Zed Port (`zed/lib/ml/jax/`, Landed) & Compiler-Pushdown CPU/GPU Benchmark
- **URL:** <https://github.com/jax-ml/jax>
- **Compiler-Pushdown Goal:** Keep the pure-Zed `jax` port an **ultra-thin NumPy/JAX-style surface wrapper** because JAX/XLA's core transformations belong natively inside `zedc`'s compiler pipeline and benefit every Zed program automatically:
  - **Native compiler-level transformations (`jit`, `grad`, `vmap`, `pmap`, `scan`):** Lower `jit` via Universal PE (`S0` `mix` staging — zero Python tracing leaks or tracer side-effect traps), `grad` via built-in symbolic/AD `grad`/`jacobian`/`vjp`/`jvp` (preserving physical units!), `vmap` via automatic `fam`/`reindex` batch-lifting & SIMD vectorization, `scan` via `Theta` retention & hyperplane wavefront tiling, and `pmap`/`shmap` via deterministic parallel-by-default CPU/GPU placement.
  - **XLA-class whole-graph fusion with `< 1 MB` AOT footprint:** Zero interpreter/tracer overhead, Ozaki II high-precision Tensor Core GEMM lowering, exact balanced-tree reductions, and certified `FPTaylor` numerical error bounds.
- **CPU & GPU benchmark targets (`ZedPL/zed-benchmarks`):**
  - Staged ODE/PDE stencils, batched `vmap(grad(f))` per-example gradients, `scan`-based RNN/state-space models (Mamba/SSM), batched linear algebra (Cholesky/QR/SVD/GEMM), compile-plus-run cold start vs steady-state throughput, `1..16`-core CPU hardware-PMU scaling, and CUDA/Vulkan GPU speedups directly against JAX/XLA.

---

## 12. Post-`v0.0.1` Pure-Zed Scientific, DataFrame, ML & Charting Stack (`libzed.tensor`, `libzed.ml`, `libzed.charting`)

Scheduled **strictly after `v0.0.1` bootstrap & Rust retirement** (pure-Zed library work built on the self-hosted `zedc` compiler, architected cleanly so application-level packages can later be split out of `ZedPL/libzed` into dedicated repositories without breaking imports).

### 12.1 `libzed.tensor` — Pure Reusable Core Tensor, Linear Algebra & Built-In AD Foundation
- **Scope (zero ML-application layers):** Unify the fragmented tensor & numeric code across `libzed/src/math/{tensor_ad*,num/tensor_ops.zed}`, `libzed/src/ml/torch_tensor.zed`, and `zed/lib/ml/{torch/tensor.zed,jax/linalg.zed}` into one cohesive, Zed-idiomatic **`libzed.tensor`** core layered directly over `zed/prelude/linalg.zed` and `zedc`'s compiler pushdown (`ZirLinalgOp`, `ml_view`, `online_reduce_fuse`, `vmap_batch_lift`, `quant_gemm_fuse`, `ZirLayout` GF(2) swizzles, DLPack v1.0).
- **100% Built-In Compiler AD (Zero Manual Wengert Tape / Zero FD Fallbacks):**
  - Wire all differentiation directly through `zedc`'s built-in forward + reverse AD (`jvp`, `vjp`, `grad`, `hvp` + Griewank–Walther Revolve checkpointing + `#notDifferentiable` kink policies).
  - Delete the manual software Wengert tape (`tensor_ad/vjp.zed`), hand-derived layer backprops (`LinearGrad`/`SdpaGrad`), and finite-difference `grad_fd` runtime fallbacks (retaining finite differences solely inside test suites as differential oracles).
  - Push any missing custom linalg VJP/JVP rules (e.g., adjoint `MatmulDense` / fused softmax / reductions) directly into `zedc` so every Zed program benefits automatically.
- **Core primitives:** Dependent-shape tensors (`[T; d1, ..., dk]`), zero-copy views/broadcast/einsum/reductions, dense & structured matrix decompositions (LU/QR/Cholesky/SVD/Eigen), low-bit & quantized dtype kernels (`bf16`/`f16`/`f8*`/`f6*`/`f4*`/`i4`/`Q4_0`/`Q4_K`/`Q8_0`), and physical-unit-preserving linear algebra.

### 12.2 Zed-Idiomatic DataFrames (Pandas / Polars-Class, on `libzed.tensor` + Zed Morphisms)
- **Status:** Initial columnar pure-Zed DataFrame stack landed in `ZedPL/libzed/src/dataframe/` (13 modules: `types`, `ops`, `groupby`, `join`, `reshape`, `sort`, `window`, `format`, `codec_csv`, `codec_json`, `driver`, `tests`, `bench_pmu`) and `zed/lib/dataframe/`; lazy query fusion, Parquet/Arrow codecs, and deeper `libzed.tensor` integration continue post-`v0.0.1`.
- **Architecture:** Build columnar, schema-typed DataFrames directly on **`libzed.tensor`** columns and Zed's native morphism & relational operators (`fam`, `rekey`, `revalue`, `join`, `fold`, DBSP incremental deltas), using explicit failure/missing unions (`T | #missing`) instead of sentinel `NaN` hacks:
  - Lazy query fusion & zero-intermediate deforestation via `zedc` (filter pushdown, projection pruning, fused group-by aggregations).
  - Full core ergonomics: `select`, `filter`, `with_col`, `groupby`/`agg`, `inner`/`left`/`outer`/`asof` joins, `pivot`/`melt`, `sort`, `rolling`/`expanding`/windowed time-series ops, categorical/dictionary encoding, and declarative lossless CSV/TSV/JSON/Parquet/Arrow codecs.
  - Deterministic `1-core == N-core` parallel execution over columnar partitions.

### 12.3 `libzed.ml` — Unified Zed-Idiomatic Machine Learning Suite (Calling `libzed.tensor`)
Move all ML-specific layers and models out of the fragmented `llama`/`torch`/`jax` modules (and retire duplicate `zed/lib/ml/*` inside `zedc`) into one clean **`libzed.ml`** package calling `libzed.tensor`:
- **Deep Learning, LLM Inference & Transforms (`nn`, `optim`, `llama`, `gguf`, `scan`, `ode`):**
  - Pure forward-only layers (`Linear`, `Conv2D`, `LayerNorm`, `RMSNorm`, `RoPE`, `Attention`/`SDPA`, `MLP`, `TransformerBlock`) + `AdamW`/`SGD`/`CosineLR` differentiated automatically via `zedc` built-in `vjp`/`grad`/`hvp` and Revolve checkpointing.
  - Declarative lossless GGUF codec & quantized Llama inference built directly on `libzed.tensor` + `libzed.ml.nn`.
  - Composable `vmap`, `scan`, and differentiable ODE/PDE integrators with compile-time physical units.
- **Scikit-Learn Port (`libzed.ml.sklearn` — Thin Zed-Idiomatic Classical ML Layer):**
  - Thin, zero-boilerplate layer atop `libzed.tensor`, DataFrames, and Zed's built-in math/solvers/AD:
  - Linear & generalized linear models (OLS, Ridge, Lasso, ElasticNet, LogisticRegression), decomposition (PCA, TruncatedSVD, NMF), clustering (k-Means++, DBSCAN, GMM, hierarchical), neighbors (k-NN, KD-tree/Ball-tree), SVM, Naive Bayes, Decision Trees & Random Forests, preprocessing/scalers/encoders, composable pipelines, stratified k-fold cross-validation, and metrics (ROC-AUC, PR-AUC, F1, confusion matrix, $`R^2`$, log-loss).
- **XGBoost Port (`libzed.ml.xgboost` — Gradient-Boosted Decision Trees):**
  - Exact, approximate quantile-sketch, and histogram (`hist`) split finding over columnar `libzed.tensor`/DataFrame features.
  - Second-order Newton leaf weights & split gain (`L1` $`\alpha`$, `L2` $`\lambda`$, pruning $`\gamma`$) with first/second derivatives ($`g_i, h_i`$) automatically derived via Zed's built-in `grad`/`hvp` for **any** user-supplied smooth loss function!
  - Native missing-value (`#missing`) optimal default-direction routing, feature/row subsampling (`seededRandom`), monotonic/interaction constraints, regression/binary/multiclass/ranking objectives, and deterministic `1-core == N-core` parallel histogram building.

### 12.4 `libzed.charting` — Pure-Zed Statistical Charting (v2 SVG Backend Landed; Live 2D/3D Views Future)
- [x] **Declarative, renderer-agnostic Scene IR & v2 "Beautiful by Default, by Construction" SVG backend (`ZedPL/libzed/src/charting/`):** Landed pure-Zed, zero-dependency publication-grade charting (`charting`, `scene`, `layout`, `metrics`, `audit`, `components`, `scale`, `stats`, `theme`, `svg`, `plots_rel`, `plots_dist`, `plots_cat`, `plots_matrix`, `tests`, `tests_audit`, `tests_cat_matrix`, `parity_driver`, `bench_pmu`) with a fail-closed `audit_scene` visual-quality gate, colorblind-safe palettes, crisp typography, and full dogfooding across `ZedPL/zed-benchmarks` generating all **22 audited pure-Zed SVGs** (retiring legacy external plotting scripts).
- [ ] **Live interactive 2D/3D reactive views (Phase 2):** Plug reactive `Scene2D` and `Scene3D` scene nodes into native 2D/3D renderers once available, expanding multi-panel `FacetGrid`/`PairGrid` interactivity over `libzed.dataframe` and `libzed.tensor`.

---

## 13. Post-`v0.0.1` Pure Collection-Scoped Backlinks, Perceus-QSBR Reclamation, Runtime Push–Pull Tiers 1–4 & Single-Arena Cyclic FFI

Scheduled **immediately post-`v0.0.1` Rust retirement** (keeping `v0.0.1` quiescence and bootstrap retirement undisturbed; symmetric `BiMap` `K <-> V` / `K <->? V` `.set` + `.try_set` lands pre-`v0.0.1` in Step 7).

### 13.1 Option A — Pure Collection/Graph-Scoped Backlinks with Perceus Reader Tracking + QSBR Generalization
- **Value-Scoped Keyspace Model (100% Pure, Deterministic, `@memoized`-Safe, Zero `#notFound`):**
  - Backlinks live inside an explicit value-typed container / keyed graph (`KeyedGraph(K, V)` / indexed collection keyspace `K`), never as raw non-owning pointers on arbitrary unowned structs.
  - Each upstream node `u: K` references already-existing child keys `c: K` (bottom-up DAG construction or checked keyspace insertion) and names the child's declared backlink set field where `u`'s reverse key is stored.
  - **Core Structural Invariant (mechanized in Lean 4):** For every live container version `G`, $`u \in G[c].\text{backlinks} \iff u \in \text{dom}(G) \land (u \to c) \in E(G)`$. Reading any backlink key `u` from `G[c].backlinks` and looking up `G[u]` is **statically total** — zero `#notFound` weak-ref checks, zero use-after-free, zero data races, and strict `1-core == N-core` determinism.
- **Two-Tier Perceus Uniqueness + Wave-Scoped QSBR Reclamation (Zero Per-Access RC):**
  1. **Unique Owner / Loop-End Fast Path (Perceus `rc(G) == 1`):** Just like Zed's existing Perceus in-place mutation (`array_set_reuse`, `map_fast`, `bimap`), when `rc(G) == 1` (statically proven at loop-end / wave-boundary / linear consumption, or checked via 1 non-atomic branch), adding/removing `u` updates each child's backlink set **in place in $`O(1)`$** using an intrusive dense slot handle (`swap_remove` + back-patch of the moved slot index), with zero locks, zero atomic ops, and zero allocations.
  2. **Multi-Reader Snapshot Path (Perceus `rc(G) > 1`):** Concurrent readers hold either an owned snapshot root `G` (`rc(G) >= 1`) or a structured `fork`/`join` borrow (0 per-access RC increments). Any update against a shared `G` produces a new version `G'` via Perceus structural sharing (COW on touched spine + backlink sets) without mutating `G`.
  3. **Wave-Scoped QSBR (Userspace RCU + Asymmetric `membarrier`) Generalization:** For high-throughput single-writer / multi-reader pipelines (DBSP arrangements, event-loop state, concurrent query tables) where workers advance `G -> G'` across bounded waves:
     - **Reader fast path:** **0 atomic RMWs, 0 refcount increments, 0 locks, 0 hardware memory barriers** per pointer or backlink follow. Workers publish a plain relaxed `tls_epoch = global_epoch` only at natural quiescent states (wave boundary, work-steal boundary, loop heartbeat) and set `tls_epoch = INACTIVE` before parking or blocking on any I/O port (eliminating stalled-thread memory pinning).
     - **Reclamation path:** Unlinked entries and superseded backlink-set chunks are pushed onto the current epoch bucket of Zed's existing zero-allocation intrusive `RetireQueue` (`zed-rt/src/iter_drop_retire.rs`). After one grace period synchronized by an infrequent reclaimer-side asymmetric barrier (`membarrier(MEMBARRIER_CMD_PRIVATE_EXPEDITED)` on Linux, `FlushProcessWriteBuffers` on Windows), the runtime proves **zero readers remain on the old epoch** (the multi-threaded generalization of Perceus `rc == 1`) and drains/recycles retired blocks in bounded $`O(1)`$ quanta.
     - **Escape Safety:** Because every epoch snapshot `G_e` is immutable and self-consistent, both borrowed traversals AND escaping snapshot captures (`rc(G_e) >= 1`) remain 100% valid with **zero `#notFound`** and zero resurrection races.
- **Transparent Spanning-DAG + Back-Edge Cyclic View (`NodeView(G, K)`):**
  - Over the pure Option-A container `G`, expose a zero-cost, lifetime-scoped 2-register cursor `NodeView(G, K)` (borrowing `G`'s immutable snapshot or QSBR epoch guard + node key/slot `K`) so callers traverse cyclic graphs with natural field/edge syntax (`n.next`, `n.parent`, `n.neighbors`) without manually distinguishing tree edges from cycle-closing chord/back edges.
  - **`S0` PE Hybrid Representation:** Specialize storage transparently per container shape: (a) **tree-dominant graphs** store spanning-DAG edges as direct Perceus pointers (zero indirection on hot tree walks) and cycle-closing back/chord edges as dense-slot keys into `G`'s keyspace; (b) **dense/general cyclic graphs** store every node in a single Perceus-managed flat slab with tagged 32-bit slot indices (preserving `O(1)` in-place edge reclassification on `rc == 1` and `O(V + E)` single-arena C-FFI export), while preserving exact cycle-free Perceus RC and zero `#notFound`.

### 13.2 Runtime 4-Tier Push–Pull Preimage Execution
- Wire runtime point-pull queries onto Zed's already-implemented 4-tier `EdgeInvertibility` lattice (`Bijective > Injective > FinitelyInvertible > Backlinked`):
  - **Tiers 1–3 (zero extra storage):** Answer `T[k']` pulls via closed-form inverse (`Bijective`), partial inverse / monotone $`O(\log n)`$ bisection (`Injective`), or bounded finite fiber enumeration (`FinitelyInvertible`).
  - **Tier 4 (`Backlinked`, demand-driven):** When a non-injective `group(f)` or hash-rekey edge has a reachable reverse consumer (pull query, dirty-cone invalidation, or explicit `.preimage(k')`), automatically materialize a shared Perceus-managed secondary backlink index (reusing DBSP `Arrangement` + Option-A backlink keyspace machinery), updated in $`O(1)`$ per delta and emitting a `--remarks` memory-cost note (plus `@indexed` opt-in policy where zero hidden $`O(n)`$ allocation is mandated); allocate **0 bytes** when no reverse consumer is reachable.

### 13.3 Single-Arena C-FFI Cyclic Graph Export
- Export any Option-A keyspaced Zed graph into a single flat C arena in $`O(V + E)`$ placement time with an $`O(1)`$ `<type>_free` destructor (zero cycle traversal, zero double-free, and zero heap cycles inside Zed's Perceus DAG).

---

## 14. Long-Term Embedded MCU Backends, Zed-Idiomatic Arduino & Copper Robotics Port

Scheduled **long-term (strictly post-`v0.0.1` bootstrap, Rust retirement, and core native/ML milestones)** to bring Zed's static proofs, zero-allocation deterministic execution, physical units, linear algebra, and built-in AD to microcontrollers and real-time robotics.

### 14.1 `zedc` Embedded Microcontroller Backends & Zero-Heap Bare-Metal Profile
- **Pure-Zed MCU Instruction Encoders, Lowering & Firmware Image Emitters (Zero External SDK):**
  - **ARM Cortex-M (`Thumb-1` / `Thumb-2` / `Armv6-M`, `Armv7E-M` + FPU, `Armv8-M`):** Covering Arduino Zero/Due/Nano 33/MKR/Portenta/Giga, RP2040/RP2350, STM32, nRF52/53, and Teensy 4.x.
  - **RISC-V Embedded (`RV32IMAC` / `RV32E` / `RV32IMFC` + `Zba`/`Zbb`/`Zcb`):** Covering ESP32-C3/C6/H2/P4, RP2350 Hazard3, CH32V003, and GD32V.
  - **AVR (`AVR8` / `ATmega328P` / `ATmega2560` / `ATtiny`):** Classic Arduino Uno / Nano / Mega targets, plus **Xtensa LX6/LX7** (ESP32 / ESP32-S3) where practical.
  - Self-contained bare-metal linkers emitting interrupt vector tables, linker-script flash/SRAM sections, and ready-to-flash ELF / Intel HEX / UF2 / raw BIN images with zero external GCC/LLVM toolchain required, built as pluggable `TargetProfile` backends (`design/05-04 Part 2 §7.7`) so compact MCU-only cross-compilers (`zedc-<host>-mcu-avr`, `zedc-<host>-mcu-cortex-m`, `zedc-<host>-mcu-rv32`) tree-shake away all desktop linkers, GPU backends, schedulers, and irrelevant numeric implementations.
- **Compile-Time Bare-Metal Safety Guarantees (`S0` PE + Static Resource Certification):**
  - `S0` partial evaluation strips all OS, allocator, and threading runtime code automatically for bare-metal targets, certifying zero heap allocation (`BytesExpectation::ExpectZero`), static SRAM/flash budgets, statically bounded call-stack depth (leveraging Zed's acyclic call-graph & loop-bound proofs), exact `Fixed(m, n)` / low-bit integer & FP arithmetic, and WCET-friendly branchless lowering.
  - Extend `verify/lean/ZedVerify.lean` (`--trust=0` `bv_decide`, §10.5) with encode/decode round-trip and branch-displacement fit proofs for `Thumb-2`, `RV32`, and `AVR`.

### 14.2 Zed-Idiomatic Arduino Port (`libzed.arduino` / `libzed.embedded`)
- **Capability-Typed Hardware Abstraction Layer (HAL) via `PortCaps`:**
  - Model every GPIO pin, PWM timer, ADC/DAC, UART/Serial, I2C, SPI, CAN, and DMA channel as a statically tracked Zed port capability (`PortCaps`) — eliminating pin-mode conflicts, shared-bus contention, and uninitialized peripheral errors at compile time while compiling down to single MMIO register instructions via `S0` PE.
- **Physical-Unit-Safe Embedded Programming:**
  - Enforce Zed's built-in dimensional units across durations (`ns`, `us`, `ms`, `s`), clock/PWM frequencies (`Hz`, `kHz`, `MHz`), electrical quantities (`mV`, `V`, `mA`, `Ohm`), and baud rates so `delay(100ms)`, timer prescalers, and ADC conversions cannot suffer silent scaling bugs.
- **Deterministic Interrupt-Safe Event Loops & Arduino Ergonomics:**
  - Connect hardware timers, pin-change IRQs, and UART/I2C/SPI DMA streams directly into Zed's bounded, zero-allocation concurrent event loops (`07-event-loops-and-multiplexed-io.md`) with static ring-buffer capacities.
  - Provide approachable, Zed-idiomatic Arduino ergonomics (`setup` / reactive `loop`, `digital_read`/`write`, `analog_read`/`write`, `serial`, `i2c`, `spi`, `pwm`, `servo`, precise-timing LED/sensor drivers) plus declarative board-support definitions for Uno/Nano/Mega, RP2040/RP2350, ESP32, STM32, and Teensy.

### 14.3 Copper Robotics Port (`copper-rs` -> `libzed.copper` / Real-Time Robotics Stack)
- **Reference URL:** <https://github.com/copper-project/copper-rs> (deterministic, zero-allocation Rust successor to ROS 2 compiling static task graphs into ultra-low-latency copperlists).
- **1-to-1 Compiler-Native Mapping onto Zed's Acyclic DDG & `S0` PE:**
  - Map Copper's static robotics task graph (`src` -> `task` -> `sink` + compiled `copperlist` execution schedule) directly onto Zed's typed acyclic DDG and `S0` partial evaluation — yielding zero dynamic dispatch, zero control-loop heap allocation (`0 -> 0` bytes), sub-microsecond deterministic scheduling jitter, and bit-identical `1-core == N-core` parallel execution of independent perception/planning branches.
- **Native Linear Algebra, Built-In AD, Dependent Shapes & Physical Units for Robotics:**
  - Layer kinematics/dynamics (`SO(3)`/`SE(3)` Lie groups, unit quaternions, spatial transforms, inverse kinematics), state estimation (EKF/UKF/factor-graph SLAM), control (PID/LQR/MPC), and trajectory optimization directly over `libzed.tensor` + `zed/prelude/linalg.zed` — gaining compile-time matrix dimension checks, physical-unit safety (`m`, `rad`, `m/s`, `rad/s`, `N`, `N*m`, `kg*m^2`), automatic exact analytical Jacobians/Hessians via Zed's built-in `jvp`/`vjp`/`hvp`, and certified `@approx` + `FPTaylor` numerical error bounds.
- **Zero-Overhead Deterministic Flight-Recorder Logging & Bit-Exact Replay:**
  - Combine Zed's declarative lossless binary codecs (`struct ... grammar`), pure deterministic execution (`seededRandom`, explicit `PortCaps`), and DBSP/stream primitives to implement Copper's unified binary copperlist logging and bit-exact offline replay/simulation out of the box.
- **Unified MCU-to-Autonomy Architecture:**
  - Bridge real-time deterministic `copperlist` control loops with Zed's multi-loop concurrent event loops & backpressure-bounded streams for telemetry, CAN-FD/EtherCAT/MAVLink/UDP/DDS bridges, and bare-metal MCU firmware nodes (§14.1–§14.2) — running one pure-Zed robotics stack from Cortex-M/RISC-V flight controllers to multi-core CPU/GPU autonomous systems.
