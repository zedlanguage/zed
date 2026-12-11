# Future Language, Tooling & Ecosystem Considerations (Backlog)

This backlog tracks high-value design ideas, verification hardening, runtime optimizations, and software porting targets identified for **post-current-milestone evaluation**. Nothing in this document is scheduled into the active v1 / self-hosting critical path (`docs/plan_dag.md`) unless explicitly promoted.

---

## 1. Future Compiler, Runtime & Verification Ideas (from Rain Comparative Analysis)

### High-Value Candidates
1. **Built-in parallel deterministic fault-injection simulator (`zedc sim` / VOPR style):**
   - Multi-seed randomized fault injection layered atop `RtPortHost` / `MockPortHost` with a durable-vs-pending torn-write WAL VFS double, event fault bitmasks, and 1-minimal delta-debugging trace shrinking to stress-test zero leaks (`live_objects() == 0 && open_resources() == 0`), failure-atom bubbling, and `#transactional` vs `#idempotent(key)` durability.
2. **Boundary-only IEEE-754 NaN canonicalization in `zed-codegen`:**
   - Move `canonicalize_f64_ssa` / `canonicalize_f32_ssa` off inner unboxed arithmetic (`fadd`/`fsub`/`fmul`/`fdiv`/`sqrt`/`fma`) strictly onto observation and boxing boundaries (`box_to_word`, `toBits`/`fromBits`, `signbit`/`copySign`, `totalOrder`/hash, `min`/`max`, binary codecs, `@foreign`/`--c-library` export; keeping `--debug-nan-origin` separate), backed by a Lean 4 equivalence theorem.
3. **Anti-cheating formal verification baseline gate & TLA+ runtime concurrency models:**
   - Extend `xtask` with automated `verify/lean/ZedVerify.lean` theorem-signature locking, definition SHA-256 locks, forbidden bypass scanning (`sorry`/`admit`/`axiom`/`unsafe`/`@[implemented_by]`/`partial`/`opaque`), and automated tamper self-tests; add TLA+ TLC models with negative ablation for `zed-rt`'s lock-free/concurrent protocols (`heartbeat_pool`, `cancel_group`, `heap_atomic`, `iter_drop`).
4. **Binary-level FFI static constructor ban (`.init_array` / `__mod_init_func`) & `-MMD` transitive header pinning:**
   - Inspect `.init_array`/`.preinit_array`/`.ctors`/`.fini_array`/`.dtors` (ELF) and `__mod_init_func`/`__mod_term_func` (Mach-O) in `zed-codegen/src/ffi_call/seal.rs` to block load-time capability escapes unless `isolate: true` or explicitly waived in `zed.manifest`.
5. **Global content-addressed LRU-capped build cache (`$ZED_CACHE_DIR`) + `.zedi` interface-hash cutoff:**
   - Precompile embedded prelude and cross-workspace `libzed` units behind a bounded LRU cache for instant warm compiles and `O(edited_units)` incremental rebuilds.
6. **Per-ring blind fresh-agent convergence trials:**
   - Periodically test a zero-context agent given only `design/ZED_AUTHORING_PROMPT.md` and `zedc` on real workloads to catch and fix diagnostic and specification friction early.
7. **Inline 14–15-byte small-string / small-bytes representation inside Zed's 16-byte `Word`:**
   - Pack short UTF-8 strings and byte slices directly into `Word` (`UnboxedScalar`) with zero heap allocation and zero Perceus RC traffic while preserving identical value semantics.
8. **Scoped/mockable `Signal` port doubles & `EINTR`-safe absolute monotonic deadlines:**
   - Add a `Signal` target to `port_mock` for deterministic `test with` signal testing, and enforce absolute `CLOCK_MONOTONIC` deadline recalculation across `EINTR` in network/policy wait loops.

### Medium / Situational Ideas Worth Watching
- PLDI 2025 Labeled Union-Find (`x = y + c`) $O(\alpha(n))$ fast-path inside `zed-domains` if profiling warrants it.
- Hard polyvariant specialization budget with graceful fallback and PMU before/after measurement in `CompileDag`.
- Executable Lean 4 differential oracle checking `ZedVerify.lean` computable certificate replayers against `crates/zed-verify`.
- *(Landed in `R9-04c`)* Machine-readable `capability_escalation: bool` flag in `zedc diff --json` (`crates/zedc/src/diff_commands.rs`, `agent_review_pack.rs`) when `readsExternal`, `writesExternal`, `PortCaps`, `@foreign`, `grants`, `@assume`, or `#bug` widen.
- Audited generation-tagged thin C-ABI handle-table kits as reference `@foreign` wrapper templates.
- Cross-platform `openat(..., O_DIRECTORY | O_NOFOLLOW)` symlink error portability (`ENOTDIR` on Linux vs `ELOOP` on macOS) in `port_fs/unix_at.rs`.
- Robin Hood open-addressing hash tables with backward-shift deletion for Perceus-unique (`rc == 1`) transient maps in `libzed`.
- Split-assertion lint and structured JSON depth-cap diagnostics in `xtask`.

---

## 2. Pure-Zed Native Backend Lowering & Machine-Code Verification Ideas (from NoCompiler)

Reference: [`h5i-dev/NoCompiler`](https://github.com/h5i-dev/NoCompiler) (see [`docs/reference_software.md`](reference_software.md) §3). Concrete architectural ideas to incorporate when building Zed's pure-Zed lowering backend (`R9-02c/pure-zed-be`, replacing Cranelift/LLVM) and post-link native verification (`R8-02/ddc-audit`):

1. **ISA-generic micro-operation (`MOp`) verification layer + thin per-ISA `IsaLowering`:**
   - Lower every emitted native instruction (`x86_64`, `aarch64`, `riscv64`) to a tiny deterministic `MOp` list (`set_reg`, `load`, `store`, `flags`, `branch`, `guard`, `opaque`, `sys`, `ite`) and prove checker soundness **once** in `verify/lean/ZedVerify.lean` over `MOp`, leaving each ISA only three instruction-local obligations (`lower_exact`, `lower_access`, `lower_sys`). Restricting to the clean instruction subset emitted by `pure-zed-be` keeps `IsaLowering` small across all three ISAs.
2. **Self-certifying `pure-zed-be` ("untrusted backend proposes, tiny-TCB checks linked ELF bytes"):**
   - Carry Zed's Low-ZIR static proofs (`EdgeFact` intervals/congruences, Perceus ownership/reuse tokens, `TerminationCert` loop measures, `@cryptosafe` secret taint) forward through instruction selection and Wimmer–Franz register allocation as untrusted per-PC typed-assembly hints + zero-search cutting-plane Presburger certificates attached to each `UnitImage`.
   - Re-check the **actual decoded `.text` words of the linked ELF** in `zed-verify` / `verify/lean/ZedVerify.lean` (removing our instruction selector, register allocator, stack-frame layout, and linker from the TCB and directly fulfilling `R8-02/ddc-audit` for TCB-critical `zed-verify`/`zed-rt` routines).
3. **Separate unary safety (`Meets`) from relational machine-code equivalence (`PartialEquiv` => `TotalRefine`):**
   - Combine unary safety/termination (`Meets`) with relational equivalence (`PartialEquiv`) via shared DAG normal forms (straight-line kernels), cut-point invariants (`k:1` visit ratios + affine/degree-2 inference + nonlinear hint lemmas `rowMajor`/`mulLe`), `bv_decide` on loop-free branch pairs, and segment-by-segment whole-program replacement (`RelSim` with dead-register and dead-stack maps).
   - High-value Zed applications: (a) proving `pure-zed-be` machine code equivalent to Cranelift/LLVM during backend bring-up, (b) certifying `--cpu-tiers` multi-versioning (`fn__tier_avx2 == fn__tier_baseline`) and `@intrinsic` overrides (`design/05-04 §5b`), and (c) certifying `LivePatchEngine` / `UnitImage` hot-swaps (`R9-00b`) and future superoptimizer/peephole rewrites.
4. **Computed instruction encoding + `decode(encode(i)) == i` + single-bit-flip `llvm-mc`/QEMU oracle:**
   - Follow `nocompiler-asm/src/x86.rs`'s rule in `zed/backend/native_x64.zed` and `zed/backend/native_arm64.zed`: compute REX (`W/R/X/B`), VEX/EVEX, ModRM, and SIB prefixes algorithmically from operand width and register numbers (never error-prone per-opcode REX tables), enforce canonical shortest round-trippable encodings (`decode(encode(i)) == i`), and test every encoded word plus every single-bit flip against `llvm-mc` and QEMU.
5. **Opaque deterministic footprint (`unmodeledStep`) for complex register-only instructions:**
   - Model complex register-only instructions outside the verified kernel (e.g., FP/FMA/AVX-512/NEON instructions) as a deterministic black-box step whose *footprint* (zero memory accesses, fixed `pc += len`, no fault) is exact, allowing immediate formal verification of integer/memory/RC/control-flow lowering without blocking on full SIMD/FP ISA formalization.
6. **1-bit `@cryptosafe` constant-time trace extension on `MOp` + dual proof mode (`native_decide` vs `--kernel-only`) + standalone zero-compiler-dep binary verifier (`aver-cert` ABC pattern):**
   - Extend `MOp`'s `access` + `branch` trace with a 1-bit `#secret` independence check (PC- and address-independence plus DOIT/DIT/`Zkt` instruction whitelist) to close the gap `NoCompiler` leaves for constant-time code.
   - Pair fast compiled checks for development with strict kernel-only Lean reduction (`propext`, `Classical.choice`, `Quot.sound` only; banning `sorryAx` and `@[implemented_by]`/`@[extern]` inside checkers) alongside Zed's `lean --trust=0` and `zed.proof.v2 --replay-only`.
   - Ship the binary certificate verifier as an independently versioned standalone crate/binary with **zero dependency** on compiler/runtime crates that hashes and decodes the supplied `.wasm`/ELF bytes directly and supports optional multi-kernel replay (`leanchecker --fresh` / `lean4lean` / `nanoda`, following Aver's `aver-cert` ABC pattern).

### 2.1 x86-64 Real-Hardware Microarchitecture Tiers & ISA Gating (from Daniel Lemire)

References:
- Post: <https://x.com/lemire/status/2130648109193552007>
- Full article: Daniel Lemire, *"The x86-64 levels do not match the hardware"* (December 9, 2026), <https://lemire.me/blog/2026/12/09/the-x86-64-levels-do-not-match-the-hardware/>

Concrete fixes tracked for Zed's CPU-tier registry (`crates/zed-zir/src/{intrinsics.rs, intrinsics_tiers.rs}`, `crates/zed-rt/src/cpu_features.rs`), SIMD/quantized lowering (`R7-02b`), and pure-Zed native backend (`R9-02c/pure-zed-be`):

1. **Replace plain `v3` / `SHA`-bundled `X86_CRYPTO` with `v2+` and `v3+` *(partially landed)*:**
   - Standard psABI `x86-64-v3` omits `PCLMULQDQ` and `AES`, even though Haswell-class (`v3`, 2013+) and AMD Bulldozer+ processors ship `pclmulqdq` (Westmere 2010+) and almost all ship `aesenc`. `pclmulqdq` is critical outside crypto for prefix-XOR string/quote masking in SIMD JSON/CSV/UTF-8 scanners (`simdjson` style) and fast CRC32.
   - **Status:** `X86_V2_PLUS` (`v2+`), `X86_V3_PLUS` (`v3+`), `X86_V4` SHA decoupling (`X86_V4` excludes `SHA`, keeping `SHA` independent / in `X86_CRYPTO`), and AArch64 `ARM_SVE2` / `AARCH64_SVE2` (`sve2`) are **now implemented** in `crates/zed-zir/src/{intrinsics,intrinsics_tiers}.rs` and `crates/zed-rt/src/cpu_features.rs`. Remaining follow-up: consider updating `--cpu-tiers=multi` default expansion from `baseline,v3,v4` to `baseline,v3+,v4+`.
2. **Gate 512-bit SIMD on **`v4+`** (Ice Lake / Zen 4 / Zen 5), never bare `AVX512F` / Skylake-X `v4` *(partially landed)*:**
   - Standard psABI `x86-64-v4` (`AVX-512 F/BW/CD/DQ/VL`) includes Skylake-X / Cascade Lake / Cooper Lake (2017), which suffer persistent core-frequency downclocking on heavy 512-bit instructions.
   - **Status:** All explicit `cpu_feat` bits (`AVX512BW`, `AVX512CD`, `AVX512DQ`, `AVX512VL`, `AVX512VBMI`, `AVX512VBMI2`, `AVX512BITALG`, `AVX512VPOPCNTDQ`, `AVX512VNNI`, `AVX512IFMA`, `GFNI`, `VAES`, `VPCLMULQDQ`) and composite `X86_V4_PLUS` (`v4+`) are **now implemented** in `crates/zed-zir` and `crates/zed-rt`. Remaining follow-up: make `v4+` the sole 512-bit auto-vectorization target in `--cpu-tiers=multi` so Skylake-X runs `v3+` at full clock speed.
3. **Decouple EVEX 128/256-bit (`AVX512VL`) from 512-bit lane width:**
   - In `pure-zed-be`, allow masked/EVEX 128-bit and 256-bit vector lowering (`AVX512VL`) independently from 512-bit ZMM emission so predicated tails avoid 512-bit frequency-license transitions on older Intel parts.
4. **Fix `SSSE3` (`pshufb`) capability bit accuracy *(landed)*:**
   - `cpu_feat::SSSE3` (`1 << 25`) is now defined and probed in `crates/zed-zir/src/intrinsics.rs` and `crates/zed-rt/src/cpu_features.rs`; remaining follow-up is migrating `SimdSwizzleU8x16` gating from `SSE41` to `SSSE3`.

---

## 3. Software to Port to Zed

See [`docs/reference_software.md`](reference_software.md) for detailed architecture notes and Zed capabilities exercised by each porting target:

1. **FrankenTorch** — <https://frankentorch.com/> (memory-safe tensor library and deterministic autograd engine).
2. **FrankenNetworkX** — <https://franken-networkx.com/> (high-performance, behavior-compatible graph algorithms and network analysis library).

---

## 4. Web Server Capabilities & HttpArena Benchmarks

Reference: **HttpArena** — <https://http-arena.com/>

Post-completion goal: build out the production web-server stack in pure Zed + `libzed` / `zed-rt` needed to implement and run **every** benchmark category in the [HttpArena](https://http-arena.com/) suite, and execute/publish the full reproducible benchmark runs:

1. **Core I/O & Concurrency Runtime (`zed-rt` / `libzed.sys.net`):**
   - High-concurrency non-blocking socket multiplexing (`epoll` / `io_uring` on Linux, `kqueue` on macOS) integrated with Zed's capability-gated `Net` port, `CancelGroup` structured cancellation, and Perceus zero-copy buffer reuse (`rc == 1` in-place receive/response buffers) for extreme connection scaling.
2. **Full Multi-Protocol Server Stack (`zed/lib/net/` & `libzed.proto`):**
   - **HTTP/1.1:** pipelining, keep-alive, chunked transfer encoding, streaming multipart file uploads, strict header parsing & DoS/slowloris bounds.
   - **HTTP/2:** binary framing, HPACK header compression, stream multiplexing, flow-control windows, ALPN over TLS 1.3 (`zed/lib/net/tls13.zed` / `zed-rt::tls_tcp`).
   - **HTTP/3 (QUIC):** UDP transport, QUIC connection/stream state machine, TLS 1.3 key schedule integration, QPACK header compression.
   - **gRPC:** HTTP/2 length-prefixed framing + Protobuf wire codec (`zed/lib/proto/`), unary and streaming RPCs.
   - **WebSockets (RFC 6455):** HTTP Upgrade handshake, masked frame parsing/emission, ping/pong/close control frames, concurrent broadcast fan-out.
3. **Workload Primitives & Full HttpArena Execution:**
   - Fast JSON serialization/deserialization, streaming on-the-fly response compression (`gzip`/`deflate`/brotli/zstd), static/upload file handling, database-backed endpoints (e.g. SQLite via `@foreign` or Zed `store(...)` under concurrent load), and mixed-traffic / resilience stress workloads.
   - Package containerized, CPU-pinned Zed server entries (Production & Tuned categories) and run the complete [HttpArena](https://http-arena.com/) benchmark matrix, capturing throughput, p50/p99/p99.9 latency, memory/RSS, and hardware-PMU profiles for optimization follow-ups.

---

## 5. Cross-Language FFI Scope Interface (from EVCS 2023 Scope Graphs)

Reference: Aron Zwaan & Hendrik van Antwerpen, *"Scope Graphs: The Story so Far"* (OASIcs, Vol. 109, EVCS 2023), <https://aronzwaan.github.io/assets/evcs-scope-graphs.pdf>.

- **Actively scheduled in [`docs/plan_dag.md`](plan_dag.md) (`R9-02c/scope-graph-resolver`):** (1) per-symbol / per-query incremental early cutoff in `IncrementalWorkspaceSession`, (2) immutable scope-parent + visibility edge index persisted on `ResolvedUnit` for type-directed LSP `textDocument/completion` and `O(depth)` capture-avoiding `--rename`, (3) concise normative name-binding reachability/visibility table in `design/02-lexical-and-syntax/02-grammar-and-surface.md` (mirrored in Lean 4), and (4) unified post-check field/method resolution table for LSP and refactoring.
- **Post-completion candidate:** Model imported `@foreign` C/Wasm/GPU ABI headers as read-only external scope nodes with pinned ABI signatures so hover, go-to-definition, capture-safe rename, and `zedc abi` share a single cross-language resolution interface without whole-program rule-set merging.
