# 5.4 Code Generation, Linking, Targets, Constant-Time Lowering, and 7-Target Cross-Compilation

This chapter specifies Zed's **code generation backends** (`zed-codegen` and pure-Zed `zed/backend/`), **content-addressed linking architecture**, **$`\mathbf{S}_0`$ partial-evaluation runtime specialization** (`< 1 MB` standalone binaries and `536 B` Tier-0 static-syscall Linux ELF64 executables), **15-float and sub-byte integer lowering family** (`low_float_emit`), **7 compilation targets**, **target port-kind capability matrix**, **`@cryptosafe` constant-time lowering guarantees**, and **zero-external-SDK 6-target native + `wasm32-wasip1` cross-compilation architecture**.

---

## 1. SSA Cranelift JIT and AOT Backend (`zed-codegen`)

In the Rust bootstrap host, Zed's primary native backend lowers legalized Low ZIR to machine code via **Cranelift** (`x86_64`, `aarch64`, `riscv64`). Native host emission in the bootstrap workspace targets the host **x86-64 Cranelift SSA JIT/AOT ELF** path while self-hosted pure-Zed backends live under `zed/backend/` (see [§3.1](#31-bootstrap-rust-zedc-vs-self-hosted-pure-zed-zedbackend-split)) and scale across all 7 zero-external-SDK release targets ([§7](#7-zero-external-sdk-7-target-cross-compilation-architecture)).

### 1.1 True SSA Lowering

**Normative:**
1. **No stack-slot spilling of SSA values:** Every ZIR `ValueId` maps directly to a Cranelift SSA `Value` (`SsaVal`) classified by `ValRepr` (unboxed `i64`/`f64`/`i8` register scalars, or 16-byte `(tag: i64, payload: i64)` `Word` pairs for `Mixed` tagged unions). Values live in virtual registers across uses and are lowered through Cranelift's block-parameter SSA without artificial alloca-style stack slots.
2. **Single lowering path for JIT and AOT:** Both `JitModule` (`cranelift-jit`, for `zedc run`, `zedc test`, and interactive REPL) and `AotObject` (`cranelift-object`, for `zedc build`) invoke the exact same SSA translator (`ssa_lower`), guaranteeing identical semantics between JIT and AOT execution.
3. **Optimization profiles (`OptLevel`):**
   - `OptLevel::Fast` (`opt_level = none`): sub-100 ms incremental edit-compile-run turnaround and strict DWARF 5 location fidelity.
   - `OptLevel::Speed` (`opt_level = speed`): full Cranelift backend instruction selection, GVN, LICM, and register optimization for release builds and benchmarks.

### 1.2 Proof-Driven Lowering (`proof_opts`)

Before emitting Cranelift IR, `analyze_module_opts` produces a `ModuleOptPlan` (`NodeOptInfo`, `ConstScalar`) directly from `EdgeFact` domain summaries:
- **Elided overflow & division guards:** Exact `Int` operations whose `IntInterval` fits strictly within `[i64::MIN..=i64::MAX]` lower directly to raw native `iadd`/`isub`/`imul` instructions without checked-overflow traps or `BigInt` fallback calls; divisors proved non-zero omit `#divByZero` branches.
- **Elided tag checks and dead `ElseHandle` arms:** `ValueRepr::UnboxedScalar` and narrowed union arms emit unboxed operations directly without runtime `Word.tag` dispatch.
- **Zero-frame tail-call lowering (`tail_call`):** Functions analyzed by `analyze_func_tail_calls` (`FuncTailPlan`) lower contified `Theta` loops and direct self-tail calls into SSA loop back-edges or `return_call` jumps, executing unbounded tail recursion in **`O(1)` native stack frames**.

### 1.3 DWARF 5 Debug Information (`dwarf5`)

AOT objects emit standard **DWARF 5** line-number programs (`.debug_line`), source file tables, and variable/frame descriptions, validated by `inspect_dwarf5_lines` (`DecodedLineEntry`, `DwarfSummary`). Debug builds preserve `zed_debug_task` and `zed_debug_keypath` metadata so native debuggers (`gdb`, `lldb`) inspect logical parallel tasks and keypath provenance.

### 1.4 Standalone `< 1 MB` Executables and Sealed Object Boundary

**Normative:**
1. The standalone native runtime crate (`zed-rt`) has **zero dependencies** on compiler, type-checker, solver, kernel, or Cranelift crates.
2. **Sealed Object Boundary:** Before linking foreign code — for both standalone executables and `--c-library` static/shared archives — the linker pipeline localizes **every** compiler-owned, runtime (`zed_rt_*`), and compiler-rt symbol to local ELF/Mach-O/COFF symbol binding (stronger than `STV_HIDDEN`) inside a single relocatable object verified against an **exact symbol allowlist** (`defined_global == @export("c")`, `undefined_global == @foreign ∪ fixed_os_abi`). This prevents symbol collisions with host C/C++ code or across multiple concurrently loaded Zed shared libraries and guarantees deterministic dead-section stripping (`--gc-sections`).
3. Every AOT build is additionally checked by `check_standalone_elf` against `COMPILER_SYMBOL_DENYLIST` (`find_disallowed_symbols`) to verify that zero compiler or Cranelift symbols leak into the emitted ELF/Mach-O/PE binary.
4. **$`\mathbf{S}_0`$ Runtime Specialization (`< 1 MB` Standalone Binaries & `536 B` Static-Syscall ELF64 Fast Path):** Minimal standalone Zed executables link to **well under 1 MB** stripped (typically tens to low hundreds of kilobytes), with unused runtime subsystems collapsed to `0 B` by $`\mathbf{S}_0`$ `TargetSpec` partial evaluation (§1.6). When $`\mathbf{S}_0`$ partial evaluation folds `main(m: MainArgs)` completely to constant `stdout`/`stderr` writes and a constant exit status (such as `Hello, World!`), Tier-0 static-syscall Linux ELF64 emission (`x86_64` and `aarch64`) elides `PT_INTERP`, `DT_NEEDED`, `libc`, and `zed-rt` altogether to emit a **`536 B` zero-dependency static executable** backed directly by raw `SYS_write` (with `EINTR` and short-write retry) and `SYS_exit_group` syscalls.

### 1.5 Dual-Strategy Lowering (Layout-Polymorphic Fast Path vs. Specialized Speed Path)

**Normative:** To combine sub-100 ms incremental edit-compile-check loops with peak specialized release throughput without code-size explosions across polymorphic libraries:

1. **Two lowering strategies behind one semantics:**
   - **Specialized path (`OptLevel::Speed`):** Monomorphizes polymorphic ZIR functions and `mix`-staged kernels for full register allocation, inlining, and SIMD/loop fusion.
   - **Layout-polymorphic witness-table path (`OptLevel::Fast`, `OptLevel::Size`, `zedc test`, `zedc check`, LSP):** Emits one shared machine-code body per polymorphic function parameterized by pointer-sized layout descriptors (`size`, `align`, `ownership_slots`, `drop_fn`, `dup_fn`, `eq_fn`, `cmp_fn`), avoiding `O(instantiations)` codegen blowup during interactive development and code-size-constrained builds.
2. **One Representation Per Type:** Concrete values keep the **exact same unboxed layout** in both strategies — caller-owned `desc.size` buffers passed by address to layout-polymorphic callees — eliminating boxing/unboxing conversion thunks across specialized/unspecialized call boundaries.
3. **Sealed Result Rows:** Open failure-atom return unions in positive position remain monomorphic at each concrete call site without layout-descriptor overhead.
4. **Differential equivalence invariant:** The permanent differential oracle verifies exact bit-for-bit equivalence between unspecialized layout-polymorphic execution and specialized monomorphized execution (`Unspecialized == Specialized`).

### 1.6 Post-Specialization Tree-Shaking Before Native Lowering

**Normative:** Before JIT (`JitModule`) or AOT (`AotObject`) SSA lowering in any backend (`cranelift`, `wami`, `mlir-llvm`, `pure-zed`), every `ResidualZir` module **must** pass interprocedural IR tree-shaking ([01-zir-and-memory.md §1.11](./01-zir-and-memory.md#111-post-specialization-ir-tree-shaking-zed-zirtree_shake)) against its active root set:

1. **Zero unreachable functions in lowered IR and binaries:** Standalone executables and libraries shake from `TreeShakeRoots::EntryAndExported` (`entry` plus `@export` definitions); targeted JIT invocations and single-entrypoint lowering shake from `TreeShakeRoots::Explicit(roots)`. Superseded unspecialized originals after `mix`/`spec_dedup` specialization and callees reachable exclusively along statically pruned `GuardSelect` or constant-folded `Gamma` arms **must** be absent (`0` dead functions) prior to register allocation and object emission.
2. **$`\mathbf{S}_0`$ Partial Evaluation Collapsing Runtime Components into Binaries (Universal PE Slim Runtime):** Implemented in `crates/zed-codegen/src/tree_shake_cg.rs` and `ffi_export/c_lib_build.rs` (with metrics exposed via `tree_shake_stats` in `crates/zed-driver/src/intrinsics_driver.rs`), native lowering consumes densely compacted `FuncId` (`0..funcs_after`) indices, remapped `ParForkPlan`/`DagSchedulePlan` tables, and a post-shake verified `ModuleRcPlan` (`tree_shake_with_rc`). Because Zed's runtime (`zed-rt` / `zed/selfhost/rt/` + `libzed.sys.arch`) is parameterized by an $`\mathbf{S}_0`$ `TargetSpec` record (`os`, `arch`, `cores`, `threads_allowed`, `freestanding`, `has_fpu`, `has_pmu`), passing `--single-core`, `--no-threads` (`#noThreads`), `--freestanding`, or targeting `wasm32-wasip1` (`wasm32-wasi`) folds `threads_allowed = false` at $`\mathbf{S}_0`$ — collapsing `SchedulerModel::SerialCooperative` forks inline with zero thread-pool references, downgrading Perceus reference-count updates from atomic (`lock xadd` / `ldaddal`) to plain non-atomic increments/decrements without maintaining a separate `no_std` fork, and pruning unused runtime subsystems (`pthreads`, work-stealing, `BigInt`, DBSP stream deltas, hardware PMU counters, FFI isolation) to **`0 B`** before instruction selection, DWARF emission, and linker `--gc-sections`.

---

## 2. Content-Addressed ZIR Linking and Native Linkers

### 2.1 ZIR-Level ThinLTO / WHOPR Linking

Rather than relying on slow whole-program LLVM bitcode LTO, Zed performs cross-unit optimization directly at the **content-addressed ZIR level**:

1. Each compiled unit exports a compact summary index plus α-invariant BLAKE3 hashes for every exported `FuncDef` and `Region`.
2. ThinLTO / WHOPR cross-unit importing pulls only the specific pure callees selected for inlining, specialization, or monomorphization by their BLAKE3 `ContentAddress`.
3. Duplicate monomorphizations across compilation units share the exact same BLAKE3 digest and are compiled to machine code **once**.

### 2.2 Object Emission, Patchable `UnitImage`s, Fast Dev Link, and Native Linkers

1. **Per-unit `.o` caching:** Each ZIR unit lowers to a cached object file keyed by `(unit_zir_hash, target_triple, opt_level, flags)`.
2. **Patchable `UnitImage`s and Prelinked-Host Fast Dev Link:** The pure-Zed backend caches one deterministic, format-neutral **`UnitImage`** per compiled module (containing relocatable code/data atoms, structured relocations, DWARF fragments, and a separate `CodeLocations` table outside content hashes). One cached `UnitImage` serves three consumers without invoking an external linker:
   - **In-process execution:** Direct memory mapping for `zedc test`, `zedc run`, and compile-time partial evaluation;
   - **Fast Dev Link:** Patches only reached module atoms in parallel directly onto a prelinked `libzed_rt` host base image (zero external `ld.lld` invocation on the edit-compile-run loop; `ld.lld --gc-sections --icf=safe` remains used for `--opt=speed` and release builds);
   - **Live sessions:** Hot-swappable `RunImage` updates for interactive `Continue` and `Replay` sessions ([Tooling and IDE §1.6](../06-tooling-and-architecture/01-tooling-and-ide.md#16-live-programming-sketchbook-and-reactive-documents)).
3. **Prelinked runtime archive (`rt_archive`):** `zed-rt` is compiled once per `(target, profile)` into `libzed_rt.a` (or a relocatable `-r --gc-sections` prelinked object) via `ensure_runtime_archive`, avoiding re-compiling runtime code on user builds.
4. **Linker selection (`LinkerKind`):**
   - Automatically selects **`ld.lld`** (`-fuse-ld=lld`) when present on `PATH`, passing `--gc-sections` and `--icf=safe` (identical code folding preserving distinct function-pointer identities where observable).
   - Supports **`mold`** and **GNU `ld`** / system `cc` driver (`LinkerKind::SystemDriver`) as fallbacks.
5. **Static vs. dynamic linking:**
   - Pure Zed programs (and static FFI dependencies) link into **fully static standalone binaries** (e.g., `musl` on Linux) with zero external shared-library dependencies.
   - Programs linking dynamic system libraries (e.g., `glibc`, Vulkan, SQLite, libcurl) link dynamically with explicit ABI version verification.
6. **Embedded launcher for isolated foreign libraries:** Executables that declare `isolate: true` on any `@foreign` library embed a small sealed worker launcher binary inside an ELF/Mach-O data section. At runtime, the parent spawns the isolated child via `memfd_create` + `execveat` (falling back to `/proc/self/exe` with an internal dispatch flag where `memfd_create` is disallowed), applying Landlock ABI 1–6 and seccomp anti-ptrace/signal isolation before loading the foreign `.so` (full protocol in [06-ffi-and-interoperability.md](./06-ffi-and-interoperability.md)).

---

## 3. Additional Backend Paths: MLIR/LLVM, WAMI, and Pure-Zed Self-Hosted

| Backend | Lifecycle / Scope | Architecture | Primary Role |
|---|---|---|---|
| **Cranelift SSA** | Bootstrap host | Flat-arena Low ZIR -> Cranelift CLIF SSA -> native JIT & AOT | Fast developer loop, JIT/REPL, compact AOT binaries, bootstrap host (`Zed₀`). |
| **Pure-Zed Self-Hosted Backend** | Self-hosted primary | Written 100% in Zed: **SSA with block parameters** (no phi nodes) + **Wimmer–Franz linear-scan register allocator** + built-in ELF64 / Mach-O 64 / PE32+ / Wasm32 emitters & linkers | Self-hosted `stage1 -> stage2 -> stage3` byte-identical compiler and zero-external-SDK 7-target cross-compilation with zero external Rust/C++/SDK/linker dependencies; validated on hardware and QEMU emulators (`x86_64`, `aarch64`, `riscv64`). |
| **MLIR / LLVM Optimizing Path** | Optimizing HPC / GPU | Mid/Low ZIR -> MLIR (`arith`, `scf`, `linalg`, `vector`, `gpu`, `llvm`) -> LLVM | Peak HPC SIMD/auto-vectorization, GPU PTX/SPIR-V/Metal kernels, and cross-language LLVM IR inlining with C/C++ libraries. |
| **WAMI / Direct Wasm** | Direct WebAssembly | Structured RVSDG `Gamma`/`Theta` -> Wasm structured `block`/`loop`/`if` directly | Zero Relooper/Stackifier overhead; emits compact Wasm32/WasmGC + WASI Preview 1 + SIMD128 modules. |

### 3.1 Bootstrap Rust `zedc` vs. Self-Hosted Pure-Zed `zed/backend/` Split

**Normative Implementation Architecture:** The four backend paths above are partitioned cleanly between the Rust bootstrap compiler (`crates/`) and the self-hosted pure-Zed backend modules (`zed/backend/`, `203` `.zed` files):

1. **Bootstrap Rust `zedc` (`crates/zed-codegen/src/`, `crates/zed-driver/src/`, `crates/zedc/src/`):**
   - **Active native multicore CPU (`cpu` / `pthreads`) Cranelift JIT & AOT ELF backend:** Compiles verified Low ZIR end-to-end on the host platform via `crates/zed-codegen/src/jit.rs` (`JitModule`), `obj_emit.rs` (`AotObject`, `emit_module_object`, `check_standalone_elf`), `lld_link.rs` (`link_executable`, `LinkerKind`), `rt_archive.rs` (`ensure_runtime_archive`), `dwarf5.rs` (`inspect_dwarf5_lines`), `code_inspect.rs` (`inspect_function_codegen`), `low_float_emit.rs` (`FloatTargetPlan`, `IntTargetPlan`, 15-float + sub-byte integer lowering), `intrinsics.rs` (`TargetIntrinsicLowering`, `--cpu-tiers` multi-versioning), `match_gen/interval_set.rs` (5-tier `IntervalSet` lowering), and `tree_shake_cg.rs`, backed by `zed-rt`'s `pthreads` heartbeat work-stealing scheduler (`heartbeat_pool`, `dag_exec`).
   - **Active WebAssembly (`wasm`), MLIR/LLVM (`mlir-llvm`), GPU (`gpu`: CUDA PTX + Vulkan SPIR-V), and C-library (`c-library`) paths:**
     - `--target wasm [--wasi|--standalone]` lowers directly via `wami` (`crates/zed-codegen/src/wasm/`).
     - `--backend mlir-llvm` lowers via MLIR/LLVM (`crates/zed-codegen/src/mlir/`), and `--target gpu [--gpu-backend cuda|spirv]` lowers to CUDA PTX or validated Vulkan SPIR-V (`crates/zed-codegen/src/gpu/`, including `vulkan_exec::{compile_spirv_with_launcher, compile_zir_vulkan_runner}`).
     - C11/C++11 ABI classification and layout (`crates/zed-codegen/src/c_abi.rs`, `c_abi/`), C header/wrapper/ABI-JSON emission (`crates/zed-codegen/src/ffi_export.rs`, `ffi_export/`: `emit_c_header`, `emit_c_wrappers`, `emit_abi_dump_json`), and foreign-call dispatch planning (`crates/zed-codegen/src/ffi_call.rs`, `ffi_call/`), paired with `crates/zed-check/src/ffi/`, power `--c-library` (`#c_library`).
   - **Fail-closed 7-target CLI capability matrix & 12-variant strategy manifest:**
     - `crates/zed-driver/src/agent_targets.rs` (`SEVEN_TARGETS`, `BACKEND_SPECS`, `validate_target_request`, `validate_target_with_toolchain`, `render_targets_report`) and `crates/zedc/src/{commands,gpu_commands,pkg_commands,inspect_commands,pure_zed_cmd}.rs` enforce fail-closed target/backend selection: active `release` targets are `cpu` (`cranelift` + `pthreads` and zero-Cranelift `--backend pure-zed` native x86-64/ARM64 ELF64/Mach-O 64), `wasm` (`wami`), `gpu` (`mlir-llvm` — CUDA + Vulkan SPIR-V), and `c-library` (`cranelift`), and active `release` backends are `cranelift`, `pure-zed`, `mlir-llvm`, and `wami`; planned/deferred targets (`cluster`, `hdl`, `mcu`) fail closed with a structured `zed_diag::TargetBlocker` across `TargetBlockerStage::{BackendSelection, TargetSelection, Lower, Buildability, Toolchain, Emit}` (`crates/zed-diag/src/target_blocker.rs`).
     - `crates/zed-codegen/src/strategy/targets.rs` and `profiles.rs` define the exhaustive, wildcard-free 12-variant `TargetKind` (`ALL_TARGETS`: `X86_64Avx2`, `X86_64Avx512`, `Arm64Neon`, `Arm64Sve`, `WasmSimd128`, `WasmScalar`, `McuCortexM`, `McuRv32im`, `HdlVerilog`, `GpuCuda`, `GpuRocm`, `GpuMetal`), 4-variant `BackendKind` (`Cranelift`, `MlirLlvm`, `Wami`, `PureZed`), 6-carrier `TargetHooks` (`NumericCarrier::{I64, F64, F32, Fp8, FixedPoint, QuantI4}` mapped to `LowerSupport::{Native, VerifiedEmulation, TargetBlocker}`), `TargetProfile` (`target_profile`, `manifest_digest`), and `CANONICAL_COMPLEXITY_FLOOR`. Lowering schedules and carrier admissibility are validated fail-closed by `crates/zed-codegen/src/strategy/validate.rs` (`validate_lowering_plan`, `validate_carrier_on_target`) and `pure_zed.rs` (`PureZedPassId`, `validate_pure_zed_plan`).

2. **Self-Hosted Pure-Zed Target Emitters & Linkers (`zed/backend/`, `203` `.zed` modules):**
   Self-hosted native, WASI, and multi-target emitters, register allocators, schedulers, `MOp` verifiers, and zero-external-SDK linkers implemented in pure Zed under `zed/backend/`:

| Target / Subsystem | Pure-Zed Modules (`zed/backend/`, `203` `.zed` files) | Responsibilities |
|---|---|---|
| **Shared Low-ZIR & bridge (`3`)** | `zed/backend/lowzir_common.zed`, `zed/backend/edge_tests.zed`, `zed/backend/edge_tests/cross_bridge.zed` | Shared Low-ZIR definitions and cross-target bridge tests |
| **Shared ABI, regalloc & scheduler (`17`)** | `zed/backend/abi/` (`17`) | Cross-target calling conventions, `O(N log N)` linear-scan regalloc, coalescing, and basic-block list scheduler |
| **Zero-external-SDK 7-target linkers (`20`)** | `zed/backend/link/` (`20`) | Direct ELF64, Mach-O 64 (chained fixups + ad-hoc `LC_CODE_SIGNATURE`), PE32+/COFF (`IAT`/SEH), and Wasm32 linkers |
| **Machine-Op (`MOp`) verification (`9`)** | `zed/backend/mop_verify/` (`9`) | Z3-verified ISA superoptimization rules and post-emit canonical decode verification |
| **Native x86-64 (`34`)** | `zed/backend/native_x64.zed`, `zed/backend/x64/` (`4`), `zed/backend/x64_full/` (`29`) | Direct x86-64 emission, full SSA/regalloc/reloc lowering, superopt peepholes, `IntervalSet`, intrinsics, switch LUTs |
| **Native AArch64 (`35`)** | `zed/backend/native_arm64.zed`, `zed/backend/arm64/` (`4`), `zed/backend/arm64_full/` (`30`) | Direct AArch64 emission, full SSA/regalloc lowering, superopt peepholes, `IntervalSet`, intrinsics, switch LUTs |
| **WebAssembly & Wasm-SIMD128 (`37`)** | `zed/backend/wasm.zed`, `zed/backend/wasm/` (`6`), `zed/backend/wasm_full/` (`26`), `zed/backend/wasm_simd.zed`, `zed/backend/wasm_simd/` (`3`) | Direct structured Wasm/WasmGC/WASI emission, `br_table`, superopt peepholes, full Wasm pipeline, SIMD128 `i4`/`t1_58` LUTs |
| **MLIR / LLVM & GPU (`23`)** | `zed/backend/mlir_llvm.zed`, `zed/backend/mlir_llvm/` (`6`), `zed/backend/gpu_full/` (`11`), `zed/backend/gpu_verify.zed`, `zed/backend/gpu_verify/` (`4`) | MLIR/LLVM text lowering, `DeviceTypeEncoder`, CUDA PTX + Vulkan SPIR-V pipelines, GPU error/NaN/Ozaki-II verification |
| **Approx & Quantized (`5`)** | `zed/backend/approx_quant.zed`, `zed/backend/approx_quant/` (`4`) | `@approx`/`@exactEmulate` Ozaki II, microscaled and quantized formats |
| **Distributed / Cluster (`6`, planned)** | `zed/backend/dist_exec.zed`, `zed/backend/dist_exec/` (`5`) | 2-phase missing-hash ZIR shipping, frontier scheduling, `UnitImage` cache |
| **Microcontrollers (`6`, planned)** | `zed/backend/mcu.zed`, `zed/backend/mcu/` (`5`) | FPU-less `Fixed(m, n)`, CORDIC pipelines, static stack/MCU emission |
| **Hardware Synthesis / HDL (`8`, planned)** | `zed/backend/hdl.zed`, `zed/backend/hdl/` (`7`) | Bit-width inference, SDF clocked pipelines, SystemVerilog emission |

---

## 4. The Seven Compilation Targets

**Normative:** Every valid Zed program has one mathematical semantics across all targets; targets differ only in their supported port kinds (Section 5), resource limits, and target-specific lowering strategies.

### 4.1 Target 1: Native Multicore CPU (`#cpu`)
- **Architectures:** `x86_64`, `aarch64`, `riscv64` (Linux, macOS, Windows).
- **Vectorization:** Canonical-tree vectorization over `Fam`/`Fold`/Weld loops targeting AVX2, AVX-512, NEON, SVE, and RVV.
- **Opt-in quantized kernels:** `Quant(...)`, `i4`, and ternary `t1_58` weights lower to SIMD byte-shuffle lookup tables (`vpshufb` / `vtbl`) and dot-product instructions (`vpdpbusd` / `sdot`) only when explicitly requested via type/facet annotations.
- **Parallelism:** Heartbeat work-stealing runtime with share-analyzed RC ([05-runtime-and-parallelism.md](./05-runtime-and-parallelism.md)).

### 4.2 Target 2: WebAssembly (`#wasm`)
- **Formats:** Wasm32 / Wasm64 with linear memory (and optional WasmGC interop), WASI capability ports matching Zed's capability model 1-to-1.
- **Structured lowering:** RVSDG `Gamma` and `Theta` regions emit structured Wasm `if`/`block`/`loop` instructions directly without CFG restructuring.
- **SIMD128:** Vectorizes canonical loops and `i4`/`t1_58` lookup tables via `i8x16.swizzle`.
- **Execution:** Deterministic single-thread cooperative runtime by default, with optional Wasm threads + shared-memory atomics when enabled.

### 4.3 Target 3: GPU (`#gpu`)
- **Backends:** SPIR-V (Vulkan / WebGPU), CUDA PTX, ROCm/AMDGPU, Metal Shading Language.
- **Multi-versioned segmented flattening (NESL / Futhark style):** Arbitrarily nested data-parallel `Fam` and `Fold` expressions undergo **incremental segmented flattening**, emitting multiple kernel versions (intra-warp, intra-workgroup, and multi-kernel segmented scan) selected dynamically at launch based on input dimensions and occupancy.
- **Recursion-free device tree folds:** Algebraic tree reductions on GPU sort nodes by **height and constructor tag** and execute level-by-level bottom-up parallel sweeps—eliminating device call-stack recursion completely.
- **Target-layout-aware host-to-GPU structural encoding (`DeviceTypeEncoder`):** Host-to-device argument marshaling computes struct field offsets, alignment, and flattened single-field capture layouts strictly against the **target device ABI** rather than host C ABI rules, preventing cross-architecture padding/alignment corruption (e.g., `i128` or vector alignment divergence between x86-64 hosts and PTX/SPIR-V/Metal kernels).
- **Vendor-abstracted asynchronous GPU `PipelineBackend`:** Declarative SDF producer-consumer streams, generational stencils, and hierarchical `#hint layout(...)` tiled pipelines lower through a compiler-internal **`PipelineBackend`** abstraction without exposing imperative GPU threads, raw barriers, or mutable shared-memory pointers in surface Zed — mapping cleanly to hardware `mbarrier` with warp-suspend wait ticks (NVIDIA Hopper/Blackwell), atomic ring counters (AMD ROCm/CDNA), or threadgroup barriers (Metal/Vulkan) while preserving deadlock freedom by construction.
- **Floating-point fidelity:** Strict IEEE `f64` uses native hardware `fp64` where available; on consumer/ML GPUs where native `fp64` is absent or severely throttled, Zed provides opt-in **Ozaki II** exact/high-precision `fp64` emulation over `fp32`/`int8` matrix cores alongside explicit `f32`/`f16`/`bf16`/`Quant` types (see [05-numerics-and-approx.md](../04-type-system-and-verification/05-numerics-and-approx.md)).

### 4.4 Target 4: Distributed Dataflow (`#cluster`)
- **Model:** Naiad / Timely / DBSP partitioned streaming and batch workers.
- **Coordination:** CALM analysis places cross-node shuffle and epoch barriers strictly at non-monotone operators (`count`, global aggregation, negation, `else #notFound`).
- **Content-addressed 2-phase missing-hash verified ZIR shipping:** On `#cluster` task dispatch or `Continue`-mode rolling upgrades, the coordinator sends `(root_zir_hash, closure_data, abi_hash)` without requiring pre-deployed homogeneous binaries:
  1. **Cache hit (`0` extra RTTs):** If the worker already holds the cached `UnitImage` for `root_zir_hash` under matching `abi_hash`, it executes immediately.
  2. **Cache miss (`MissingHashes([h_1..h_k])`):** The worker replies with only the transitive BLAKE3 ZIR hashes it lacks; the coordinator streams compact bounds-checked `zed-zir::codec_bin` ZIR chunks.
  3. **Fail-closed verification & native local JIT:** Before executing any received chunk, the worker verifies structural validity (`validate_module`), Perceus RC balance (`rc_verify`), `TraceOrderCert` (`zed-verify`), and manifest capability `grants` (rejecting unverified or unauthorized code with `#permissionDenied` / `#contractMismatch`). Verified ZIR is JIT-compiled locally to the worker's native ISA (`x86_64`, `aarch64`, or `#gpu`) via runtime `compile(...)` and cached in a `UnitImage` keyed by BLAKE3 hash. This protocol is strictly opt-in for `#cluster`, 100% open/self-hostable (zero cloud vendor lock-in), and adds zero bytes to `< 1 MB` standalone AOT binaries.
- **Fault explicitness:** Every cross-node edge or remote port call carries `#lost` in its static type so failure handling is statically verified across the whole cluster.

### 4.5 Target 5: Hardware Synthesis (`#hdl` / `#fpga`)
- **Admitted subset:** Strictly the **`--total` + static-shape (`@preallocated`)** subset (no unbounded recursion, no dynamic heap growth, no OS ports).
- **Bitwise backward bit-width propagation:** Uses `zed-domains` intervals backward and forward through the RVSDG to infer exact minimal bit widths on every wire, eliminating wasted LUTs and DSP slices.
- **Bluespec guarded atomic rules:** State-transition generations lower to conflict-free guarded atomic rules scheduled statically per clock cycle.
- **SDF statically sized FIFOs:** Stream edges between pipeline stages lower to Synchronous Dataflow (SDF) hardware FIFOs whose exact deadlock-free buffer depths are solved statically at compile time (sharing the same declarative SDF schedule lowered to GPU `PipelineBackend` rings in §4.3).
- **Output:** Synthesizable SystemVerilog / FIRRTL.

### 4.6 Target 6: C Library Export, Cross-Language Inlining, and Auto-RPC (`#c_library` / `#rpc`)
- **Symmetric C export (`--c-library`):** Emits an ABI-checked C11/C++11 header with explicit `_pad` fields, `_Static_assert` layout checks, entry validation (`invalidArgument`), and `O(N)` DAG-preserving single-arena result marshalling (detailed in [06-ffi-and-interoperability.md](./06-ffi-and-interoperability.md)).
- **LLVM IR cross-language inlining:** When compiling via the LLVM path alongside Clang bitcode (`.bc`), tiny foreign helpers can be inlined directly into Zed callers across the C boundary while retaining ownership/isolation semantics.
- **Auto-RPC cut edges:** Partitioning a program across process or network boundaries automatically synthesizes typed RPC stubs and a content-addressed schema handshake verifying matching ABI hashes (`#contractMismatch` on mismatch).

### 4.7 Target 7: Microcontrollers (`#mcu`)
- **Architectures:** ARM Cortex-M, RISC-V RV32IMAC, Xtensa/ESP32.
- **No-heap / bounded-stack guarantee:** Compiled in `--total` + `preallocated` mode with static stack-depth proofs (`@stack(bytes: b)`).
- **FPU-less auto-integerization and CORDIC:** On targets lacking hardware floating-point units, `Fixed(m, n)` types and bounded `@approx` transcendental functions (`sin`, `cos`, `atan2`, `exp`, `log`, `sqrt`) automatically lower to pure integer arithmetic and shift-add **CORDIC** pipelines with statically proved error bounds.

### 4.8 Unified 15-Float and Sub-Byte Integer Lowering Architecture (`low_float_emit`)

**Normative:** Across CPU, Wasm, and GPU targets, `crates/zed-codegen/src/low_float_emit.rs` and `zed/backend/{approx_quant,gpu_full}/` lower the complete numeric carrier spectrum specified in [05-numerics-and-approx.md §6–§7](../04-type-system-and-verification/05-numerics-and-approx.md#6-explicit-quantization-storage-and-compute-descriptors-quant) through $`\mathbf{S}_0`$ `TargetSpec` / `GpuArchProfile` dispatch with bit-identical cross-target semantics:

1. **Complete 15-Format Floating-Point Spectrum (`FloatFormat`):**
   - **IEEE & Standard Compute Carriers (`6`):** `f128` (binary128), `f64` (binary64 default), `f32` (binary32), `tf32` (19-bit TensorFloat-32, strictly opt-in via `@approx(..., strategy: #tf32)`), `f16` (binary16), and `bf16` (bfloat16, with AVX10.2 / PTX `.ftz` DAZ/FTZ instructions gated on `zed-domains` non-subnormal proofs).
   - **8-Bit, Sub-Byte & Microscaling Carriers (`9`):** `f8e4m3` (IEEE binary8 with Inf), `f8e4m3fn` (OCP MX / Hopper–Blackwell, no Inf), `f8e4m3fnuz` (AMD CDNA3 unsigned-zero), `f8e5m2` (alias `bf8`, IEEE / OCP MX), `f8e5m2fnuz` (AMD CDNA3 unsigned-zero), `f6e2m3` (`MXFP6`), `f6e3m2` (`MXFP6`), `f4e2m1` (`MXFP4` / `NVFP4`), and `e8m0` (alias `f8e8m0`, pure-exponent unsigned OCP MX shared block scale).
   - **Per-Target `FloatLoweringMode`:** `FloatTargetPlan` selects `NativeHardware` where the active ISA/GPU profile provides exact native instructions, or automatically falls back to `NarrowestHardwareWithRound` / `SoftwareExactEmulation` (enforcing exact per-format `NanPolicy` and `OverflowMode::{NonSaturate, Saturate}`, machine-checked in Lean 4 `Float15Overflow`).
2. **Complete Fixed-Width, Sub-Byte, and Balanced-Ternary Integer Family (`IntWidth`):**
   - **Unified `int[lo..=hi]` Widths:** Signed two's-complement `i1..=i128`, unsigned `u1..=u128`, and BitNet balanced ternary `t1_58` (`int[-1..=1]`), backed by exact packed-bit codecs (`zed-num::packed_int`).
   - **Static `storageOnly` Carrier Guard:** Sub-byte and scale-only carriers (`f4e2m1`, `f6e2m3`, `f6e3m2`, `e8m0`, `i1..i7`, `u1..u7`, `t1_58`) carry `storageOnly = true`; direct scalar arithmetic (`+`, `-`, `*`, `/`) is rejected at compile time in favor of explicit dequantization (`f32(x)`, `f16(x)`) or fused quantized `matmul`/dot kernels.
   - **Per-Target `IntLoweringMode` & Ozaki II `fp64` Emulation:** `IntTargetPlan` selects `NativeHardware` (`VPDPBUSD`, `SDOT`, `dp4a`, `IMMA`/`tcgen05`), `PackedSimdLut` (`XNOR`+`POPCNT` / `bmma` for `i1`; `PSHUFB`/`VPERMB`/`TBL`/`i8x16.swizzle` LUTs for `t1_58` and `i2..i7`), or `SoftwareBitPacked` over native registers. On GPUs lacking full-rate `fp64`, opt-in `@approx(..., strategy: #ozaki2)` and bounded-span `@exactEmulate(#ozaki2)` lower through `BilinearCert`-verified CRT GEMMs while blocking reduced-accumulator FP8 units (such as `sm_90` `wgmma`) fail-closed.

---

## 5. Target Port-Kind Capability Matrix and `TargetBlocker` Contract

**Normative:** Attempting to use an unsupported port kind, numeric carrier, feature, strictness tier, or backend on an explicitly selected target (outside a pruned `GuardSelect` branch) is a hard compile-time error:

1. **No-silent-fallback contract:** An explicit `--target` (such as `--target gpu` or `--target mcu`) or `--backend` (such as `--backend llvm`) **MUST NOT** silently fall back to `#cpu` or an alternate backend when a feature, strictness mode, or external toolchain is unavailable.
2. **Structured `TargetBlocker` diagnostics:** Pre-emission buildability rejects unsupported requests deterministically across six named pipeline stages (`crates/zed-diag/src/target_blocker.rs::TargetBlockerStage`) — `backend-selection`, `target-selection`, `lower`, `buildability`, `toolchain`, and `emit` — emitting a structured `TargetBlocker { target, backend, stage, unsupported_feature, required_mode }` payload rendered in both plain CLI diagnostics and `zed-diag` Agent JSON (`crates/zed-driver/src/agent_targets.rs`, [Diagnostics and Repairs §7](../04-type-system-and-verification/07-diagnostics-and-repairs.md#7-diagnostics-as-first-class-values-and-tooling-integration)).
3. **Exhaustive wildcard-free `TargetProfile` / `TargetHooks` manifest:** Every compilation backend (`cranelift`, `wami`, `mlir-llvm`, `pure-zed`) and target profile (`crates/zed-codegen/src/strategy/{targets,profiles,validate,pure_zed}.rs`, covering all `12` `TargetKind` profiles across the `7` surface targets `#cpu`, `#wasm`, `#gpu`, `#cluster`, `#hdl`, `#c_library`, `#mcu`) implements a compiler-internal **exhaustive, wildcard-free `TargetProfile` / `TargetHooks` manifest** declaring exact hardware predicates (`supports_f64`, `flushes_subnormals`, `fp8_support`, `simd_lane_bits`, `has_generic_addrspace`, `has_hw_fpu`, and exhaustive 6-carrier `TargetHooks`). Adding a new numeric carrier or backend intrinsic forces every backend to declare native lowering, verified emulation, or a deterministic `TargetBlocker` refusal — eliminating silent hardware hazards (such as reduced-accumulator FP8 units, Metal lacking native `f64` or generic address spaces, or FTZ subnormal flushing). Surface queries remain strictly bounded by `#hint` / `GuardSelect` (`P13(2)`), selecting verified `@equivalent` implementations without changing observable semantics.
4. **Read-only per-function IR & machine-code inspection (`zedc inspect --emit clif|vcode`):** `zed-codegen` and `zedc` expose a strictly read-only, compiler-side inspection hook (`zedc inspect --emit clif|vcode <file> [--fn <name>] [--json]` backed by `zed_codegen::inspect_function_codegen`) returning deterministic, byte-repeatable lowered CLIF IR and target native instruction disassembly (`vcode`) plus code-byte counts and optimization stats. This surface is **strictly outside language semantics** (never callable by user runtime code and never linked into standalone AOT binaries, keeping stripped ELFs `< 1 MB` with zero compiler symbols), enabling deterministic backend regression checks (e.g., verifying zero spills, zero runtime calls on unboxed scalars, loop-jump tail calls, SIMD instructions, and branchless `cmov` in `@cryptosafe`).

| Port Kind | `#cpu` | `#wasm` (WASI) | `#gpu` | `#cluster` | `#hdl` | `#c_library` | `#mcu` |
|---|---|---|---|---|---|---|---|
| `stdio` | Native | WASI | Reject | Coordinator / Bridged | Reject | Host Callback | UART / Serial |
| `fs` | Native | WASI Cap | Reject | Partitioned / Bridged | Reject | Capability Arg | Flash / SD Driver |
| `clock` | Native | WASI | Reject | Logical Epoch + Wall | Cycle Counter | Native | Hardware Timer |
| `net` | Native | WASI Sockets | Reject | Native + Auto-RPC | Reject | Capability Arg | lwIP / Driver |
| `process` / `signals` | Native | Reject | Reject | Cluster Supervisor | Reject | Reject | Reset / Watchdog |
| `@foreign` (C ABI) | Native + Isolate | Wasm Imports | Device Intrinsics | Per-Node Native | Reject | Native | Bare-Metal MMIO / C |
| `gpu_buffer` | Host Dispatch | WebGPU | Native | Per-Node GPU | Reject | Host Dispatch | Reject |
| `fifo_pin` / MMIO | Reject | Reject | Reject | Reject | Native SDF Pin | Reject | Native MMIO |

---

## 5b. Target-Overridable Intrinsics (`@intrinsic`)

**Normative:** Any compilation target (`#cpu`, `#wasm`, `#gpu`, `#cluster`, `#hdl`, `#c_library`, `#mcu`) **MAY** override any prelude or standard-library (`libzed`) function tagged with `@intrinsic("<canonical-id>")` with a native hardware instruction sequence — without altering Zed's target-independent semantics or duplicating library specifications.

### 5b.1 Declaration Contract & Pure-Zed Executable Fallback

1. **Normative pure-Zed body required:** Every `@intrinsic("<id>")` function **MUST** still provide a complete, type-checked, pure-Zed implementation body (never an external stub). `zed-kernel` **ALWAYS** evaluates the pure-Zed body as semantic ground truth, and any target lacking hardware support for `<id>` automatically lowers the pure-Zed body as its fallback.
2. **Restricted authority & signature validation (fail-closed):**
   - `@intrinsic("<id>")` is permitted exclusively inside compiler-trusted prelude and standard-library (`libzed`) units; user modules writing `@intrinsic(...)` fail closed (`E_INTRINSIC_RESTRICTED`).
   - Unknown `<id>` strings or parameter/return type mismatches against the compiler's canonical intrinsic registry fail closed at check time (`E_INTRINSIC_SIGNATURE_MISMATCH`).
3. **Zero surface target leakage:** Callers invoke ordinary prelude/`libzed` functions (`popcount(x)`, `clz(x)`, `fma(a, b, c)`, `aes_enc_round(s, k)`, `crc32c_step(c, b)`). Target override selection occurs purely during ZIR-to-target lowering, verifiable deterministically via `zedc inspect --emit vcode`.

### 5b.2 Exhaustive Wildcard-Free `TargetIntrinsicLowering` Manifest

Every backend (`cranelift`, `pure-zed` x86-64/AArch64, `wami`, `mlir-llvm`, `gpu`, `mcu`, `hdl`) **MUST** implement an exhaustive, wildcard-free `TargetIntrinsicLowering` dispatch over `IntrinsicId` (adding a new `IntrinsicId` forces every backend to declare either `NativeInst` or `FallbackToZedBody`):

| Category | Canonical `@intrinsic` IDs | x86-64 (`#cpu`) | AArch64 (`#cpu`) | Wasm (`#wasm`) | Fallback |
|---|---|---|---|---|---|
| **Bitwise** | `bit.popcount`, `bit.clz`, `bit.ctz`, `bit.rotl`, `bit.rotr`, `bit.bswap`, `bit.bitreverse` | `popcnt`, `lzcnt`/`bsr`, `tzcnt`/`bsf`, `rol`/`ror`, `bswap` (feature-gated) | `cnt`, `clz`, `rbit`+`clz`, `ror`, `rev`, `rbit` | `i64.popcnt`, `i64.clz`, `i64.ctz`, `i64.rotl`/`rotr` | Pure-Zed body |
| **Exact FP / Math** | `math.sqrt`, `math.fma`, `math.abs`, `math.floor`, `math.ceil`, `math.trunc`, `math.round_even`, `math.copysign`, `math.min_ieee`, `math.max_ieee` | `sqrtsd`/`ss`, `vfmadd*` (FMA3), `roundsd`/`ss` (SSE4.1) | `fsqrt`, `fmadd`, `fabs`, `frintm`/`p`/`z`/`n` | `f64.sqrt`, `f64.abs`, `f64.floor`/`ceil`/`trunc`/`nearest`, `f64.copysign` | Pure-Zed body / CORDIC (`#mcu`) |
| **Crypto & Integrity** | `crypto.crc32c_step`, `crypto.aes_enc_round`, `crypto.aes_dec_round`, `crypto.sha256_compress`, `crypto.clmul` | `crc32` (SSE4.2), `aesenc`/`dec` (AES-NI), `sha256rnds2` (SHA), `pclmulqdq` | `crc32c*`, `aese`/`aesd`, `sha256h`, `pmull` (ARMv8 Crypto) | Pure-Zed body (unless Wasm ext) | Pure-Zed CT body |
| **Bytes & SIMD** | `bytes.memchr`, `bytes.utf8_validate`, `simd.swizzle_u8x16`, `simd.dot_i8` | `pcmpeqb`+`pmovmskb`, `pshufb`, `vpdpbusd` | `cmeq`, `tbl`, `sdot` | `i8x16.swizzle` (SIMD128) | Pure-Zed body |

### 5b.3 Differential Parity, `@cryptosafe`, and IR Tree-Shaking Invariants

1. **Bit-identical parity (fail-closed):** Every `NativeInst` lowering **MUST** match the pure-Zed fallback body bit-for-bit across all inputs (including `0`, `-0.0`, `NaN`, `i64::MIN`, `u64::MAX`), continuously verified by Zed's 4-way differential oracle (`zed-kernel` executing the pure-Zed body == Pre-PE JIT / Post-PE JIT / stripped AOT ELF executing the hardware instruction). Non-bit-exact hardware approximations (such as reciprocal estimates) are permitted **only** when the call site carries explicit `@approx(...)` with a proved error bound.
2. **`@cryptosafe` / `#secret` constant-time gating:** Each `NativeInst` entry declares `const_time_safe: bool`. Inside `@cryptosafe` or on `#secret`-tainted operands, ONLY instructions verified `const_time_safe == true` AND present in the active target's DOIT / DIT / `Zkt` whitelist (§6.3) may fire; any variable-latency instruction (e.g., `fsqrt`, non-DOIT ops) is forbidden and falls back or fails closed per §6.
3. **Zero binary bloat via IR tree-shaking (§2.1):** When every live call site of an `@intrinsic` function is lowered to `NativeInst` on the active target, its pure-Zed fallback body becomes unreachable and is automatically pruned from `ResidualZir` and the stripped standalone AOT ELF.

### 5b.4 Multi-Target / Runtime Feature-Dispatched Binaries (Multi-Versioning)

**Normative:** `zedc build` supports compiling a single portable **multi-target binary** via `--cpu-tiers <tier1,tier2,...>` (or `--cpu-tiers multi`; `crates/zed-zir/src/{intrinsics,intrinsics_tiers}.rs`) spanning heterogeneous microarchitectures within an ISA family (always including the universal `baseline` tier at index `0`):
- **x86-64 (Intel & AMD):**
  - `baseline` (SSE2, 128-bit),
  - `v2+` (Lemire extended v2: SSE2, SSSE3, SSE4.1, SSE4.2, POPCNT, PCLMULQDQ, AES-NI; 128-bit),
  - `v3` (SSE2, SSSE3, SSE4.1, SSE4.2, POPCNT, LZCNT, BMI1, BMI2, AVX, AVX2, FMA — psABI `v3` strictly includes `v2`, hence `SSSE3`; 256-bit),
  - `v3+` (Lemire extended v3: `v3` + SSSE3, PCLMULQDQ, AES-NI — excluding `SHA`, which is probed independently; 256-bit),
  - `crypto` (`v3` + AES-NI, SHA, PCLMULQDQ; 256-bit),
  - `v4` (`X86_V4 = X86_V3 | AVX512F | AES | PCLMULQDQ` — excluding `SHA`, which is probed independently and included in `crypto`; **256-bit**: bare Skylake-X AVX-512F never auto-vectorizes at 512 bits, avoiding license-based frequency downclocking; masked 128/256-bit EVEX (`AVX512F | AVX512VL`) remains legal),
  - `v4+` (`X86_V4_PLUS`: Lemire extended v4 = `X86_V3_PLUS` + AVX-512 `{F, BW, CD, DQ, VL, VBMI, VBMI2, BITALG, VPOPCNTDQ, VNNI, IFMA}`, GFNI, VAES, VPCLMULQDQ — excluding `SHA`, which is probed independently so Ice Lake / Zen 4 / Sapphire Rapids machines without or with `SHA` never lose `v4+` vector acceleration; 512-bit — the **sole** x86-64 512-bit auto-vectorization target).
  - Dispatched strictly by **ISA feature bits** (never CPU vendor strings); `--cpu-tiers multi` expands to `baseline,v3+,v4+` (128/256/512-bit). `simd.swizzle_u8x16` (`pshufb`) is gated on `SSSE3`.
- **ARM / AArch64:** ARMv7 `softfp` (no FPU, integer/CORDIC fallback) + `vfpv4-neon` (hardware FPU + NEON); AArch64 `baseline` (ASIMD/NEON) + `crypto` (`AARCH64_CRYPTO = NEON | ARM_CRC32 | ARM_AES | ARM_SHA2 | ARM_PMULL | ARM_DOTPROD`; 128-bit) + `sve2` (`AARCH64_SVE2 = AARCH64_CRYPTO | ARM_SVE2`, bit `1 << 39`, 256-bit nominal EVL predication; `--cpu-tiers multi` expands to `baseline,crypto`).
- **WebAssembly (`wasm32`):** `baseline` (64-bit scalar) + `simd128` (`--cpu-tiers multi` expands to `baseline,simd128`).
- **RISC-V (`riscv64`):** `rv64imac` (no FPU) + `rv64gc_zbb_zkt` (hardware F/D FPU + bitmanip + constant-time `Zkt`; `--cpu-tiers multi` expands to `rv64imac,rv64gc_zbb_zkt`).

Normative compilation and runtime dispatch rules:

1. **Selective multi-versioning (minimal binary size):** Only functions whose lowered code actually differs across the requested feature tiers (because they invoke an `@intrinsic`, hardware FP/CORDIC switch, or target-dependent SIMD vectorization) are emitted as per-tier variants (`fn__tier0`, `fn__tier1`, ...); tier-invariant functions are emitted **once**.
2. **One-time startup hardware probing (zero hot-path cost):** At process startup (before `main`, or via ELF `STT_GNU_IFUNC` where supported), the minimal AOT runtime probes host hardware capabilities exactly once (`CPUID` + `XGETBV(0)` on x86-64; `getauxval(AT_HWCAP/AT_HWCAP2)` on Linux ARM/RISC-V; `ID_AA64ISAR0_EL1`/board config on bare-metal `#mcu`) into an immutable startup feature mask, and resolves each multi-versioned dispatch table slot in descending tier priority (`(host_mask & tier.req_mask) == tier.req_mask`), always ending in the universal `baseline` fallback.
3. **Cross-tier bit-identical equivalence & deterministic testing:** Every tier variant **MUST** be bit-identical to the pure-Zed `zed-kernel` specification (except under explicit `@approx`). Both the 4-way differential oracle and test harness support deterministic feature-mask injection (`CpuFeatureOverride`) to verify **every** compiled tier (e.g., baseline, Intel AVX2/FMA, AMD BMI2/SHA, soft-FP ARM without FPU, and FPU+NEON ARM) bit-for-bit on a single build host.
4. **`@cryptosafe` & tree-shaking safety:** Feature dispatch reads solely public CPU capability bits once at startup (never `#secret` data), and a `@cryptosafe` function selects an accelerated tier **only** when that tier's hardware DIT/DOIT/`Zkt` contract is also active; otherwise it selects the verified constant-time baseline tier. The IR tree-shaker retains a pure-Zed `@intrinsic` fallback body if and only if at least one compiled tier in the output binary still invokes `FallbackToZedBody`.

### 5b.5 Stage-Time & Auto-Vectorization Reasoning Over Active Intrinsics (`target::has_intrinsic`)

**Normative:** Reasoning about active intrinsics **SHALL NOT** be deferred solely to final instruction selection — both library wrapper code and compiler auto-vectorization passes **MUST** be able to branch on which intrinsics are active so they can stage, tile, unroll, and vectorize non-intrinsic wrapper code around intrinsic calls (e.g., 8-block pipelined AES-NI + `pclmulqdq` vs bitsliced AES, 32-byte AVX2 UTF-8 scanning vs 16-byte NEON vs SWAR, 4-way AVX2 SHA-256 vs SHA-NI vs scalar, or hardware-FPU vs CORDIC loop staging):

1. **First-class intrinsic queries gated by `@equivalent`:** Code may query or pattern-match active intrinsics via `target::has_intrinsic("<id>")` (returning `bool`) or `target::intrinsics` **exclusively** inside the condition/scrutinee of an **`@equivalent` switch** ([Contracts and Proofs §6.2](../04-type-system-and-verification/06-contracts-and-proofs.md#62-equivalent-algorithm-switches)) or inside compiler auto-vectorization/lowering passes. Querying active intrinsics outside `@equivalent` fails closed (`E_TARGET_QUERY_REQUIRES_EQUIVALENT`) with a verified repair wrapping the branch in `@equivalent(...)`, preserving Zed's strict target-independent semantics (`P13(2)`).
2. **Staging-time pruning & pre-codegen auto-vectorization (single-target builds):** In a single-target build, `zed-stage` evaluates `target::has_intrinsic("<id>")` to a compile-time constant via `GuardSelect` **before** `zed-opt` runs loop auto-vectorization, SLP vectorization, tiling, and unrolling — pruning inactive wrapper arms immediately, letting the optimizer vectorize the chosen wrapper at the exact active vector width, and letting the IR tree-shaker drop unused wrapper/fallback functions completely.
3. **Per-tier staging + auto-vectorization (multi-target `--cpu-tiers` binaries):** In a multi-target build, `zed-stage` specializes each function reaching a `target::has_intrinsic(...)` query (or auto-vectorizable loop whose vectorization strategy differs across tiers) **once per requested CPU tier**, substituting `true`/`false` statically inside each tier's RVSDG **before** `zed-opt` auto-vectorizes, tiles, and unrolls that tier's active wrapper. Final codegen binds all specialized tier kernels behind a single startup-resolved dispatch table slot (`CPUID`/`XGETBV`/`AT_HWCAP`/IFUNC), delivering **zero runtime feature branches inside hot loops** while switching entire vectorized wrapper implementations based on runtime hardware features.
4. **Dynamic `@equivalent` fallback:** When an `@equivalent` switch on `target::has_intrinsic(...)` is evaluated dynamically (outside per-tier specialization), it lowers to a single `O(1)` bitmask test against the immutable startup `AtomicU64` feature mask (never executing `CPUID` in hot code).

---

## 5c. Interval Sets, Range Membership, and Switch Lowering

**Normative:** Multi-interval integer membership tests (`x is int[0..<32, 92, 127, 128..=159, ...]`, `x is (int[0..<32] | 92 | ...)`, `match x { (0..<32 | 92 | 128..=159) -> ... }`, and first-class `IntervalSet` tests `x in s` / `x not in s`) lower through one unified, canonical sorted-disjoint-interval representation and adaptive backend strategy:

### 5c.1 Canonical Normalization & First-Class `IntervalSet`

1. **Canonical sorted coalesced form:** Every static interval union (in `zed-types` for `is` / `match`, or statically known `IntervalSet` folded by `zed-stage` partial evaluation) and every dynamic runtime `IntervalSet` value is normalized to a sorted, strictly disjoint, non-adjacent sequence of closed integer intervals `[lo_0, hi_0], ..., [lo_{K-1}, hi_{K-1}]` (`hi_i + 1 < lo_{i+1}`; e.g., `127` and `128..=159` merge into `127..=159`).
2. **First-class prelude `IntervalSet` (`in` / `not in`):**
   - Constructed from any combination of integer ranges (`lo..<hi`, `lo..=hi`) and singleton integers (`IntervalSet([0..<32, 92, 127, 128..=159, ...])`, `IntervalSet.empty()`, `IntervalSet.fromRange(r)`, or range `.union(...)`).
   - Supports `x in s`, `x not in s`, `s.contains(x)`, and `O(K_1 + K_2)` merge-pass `.union`, `.intersect`, and `.diff`; dynamic construction sorts and coalesces in `O(K log K)`.
   - **Compile-time PE folding:** Whenever `s` is statically known at `x in s`, `zed-stage` partial evaluation normalizes `s` at compile time and replaces the runtime `IntervalSet` lookup with the zero-allocation static lowering (§5c.2).
   - **Dynamic runtime membership:** For a dynamic `IntervalSet` with `K` disjoint intervals, `x in s` uses inline linear range checks for small `K` (`K <= 4`) and iterative `O(log K)` binary search over the sorted `[lo, hi]` array for `K > 4`.

### 5c.2 Adaptive Static Lowering (`is`, PE-Folded `in`, and `match`)

For any statically normalized set of `K` disjoint integer intervals (or constant-value / multi-arm `match` switches), `zed-codegen` and the self-hosted backends select the optimal lowering automatically (preserving bit-exact 4-way differential parity against `zed-kernel`):

| Case | Condition (after sorting & coalescing) | Lowered Codegen Strategy |
|---|---|---|
| **Trivial** | `K == 0` or universal | Constant `false` / `true` |
| **Single-word bitmask** | Membership test with total span `hi_{K-1} - lo_0 < 64` | Unsigned range guard `u = x - lo_0; u < 64 && ((MASK >> u) & 1) != 0` (zero internal branches) |
| **Small linear** | `K <= 4` disjoint intervals (not covered by single-word bitmask) | Inline unsigned-subtraction range checks `(x - lo_i) <=u (hi_i - lo_i)` |
| **Dense bounded LUT / bitset** | Bounded span `<= 4096` (or a dense low prefix such as `0..=159` split from sparse high ranges) | Zero-relocation `.rodata` compact bitset (`(LUT[u >> 3] >> (u & 7)) & 1`) for membership, `.rodata` scalar / packed `(off << 32 \| len)` string LUT for constant-arm `match`, or hardware `br_table` jump table for effectful/general `match` arms |
| **Sparse multi-range** | `K > 4` disjoint intervals | Iterative balanced `O(log K)` binary search decision tree over sorted `[lo_i, hi_i]` intervals |

**`@cryptosafe` / `#secret` exclusion:** Inside `@cryptosafe` regions or whenever the tested integer is `#secret`-tainted, `.rodata` bitset/LUT indexing, indirect `br_table` jump tables, and data-dependent binary-search branches are **forbidden**; membership lowers exclusively to constant-time branchless comparisons and `ctselect` (§6.1).

---

## 6. `@cryptosafe` Constant-Time Lowering and Security Verification

**Normative:** Programs carrying `#secret` facets or entering `@cryptosafe` regions (see [04-facets-units-and-security.md](../04-type-system-and-verification/04-facets-units-and-security.md)) must satisfy a formal **constant-time leakage model** (following FaCT, CT-Wasm, and `ct-verif`): observable execution traces (instruction addresses, branch outcomes, memory addresses, and data-dependent instruction latencies) must be **strictly independent** of `#secret` inputs.

### 6.1 Branchless and Cache-Oblivious Lowering Rules

1. **No secret-dependent control flow:** `if`, `match`, boolean short-circuiting (`and`/`or`), and comparisons involving any `#secret` value **must not** emit conditional jumps (`je`/`jne`/`b.eq`). Both arms execute eagerly (required to be pure and total) and merge through a constant-time mask/select primitive (`ctselect`).
2. **No secret-dependent memory indexing:** Indexing an array or table by a `#secret` index is statically rejected unless lowered via a **constant-time full linear scan** (touching every element in fixed order and selecting with `ctselect`).
3. **Fixed-iteration padded loops:** Loops whose trip count would depend on a `#secret` value are rejected unless given a public upper bound `N`; the loop always executes all `N` iterations and masks updates with `ctselect` once the secret stop condition triggers.
4. **Constant-time binary-grammar parsing:** Parsers executing on `#secret` wire buffers (e.g., padding checks, MAC/key unwrapping) run to fixed buffer length without early error exits, accumulating validity in a secret mask byte.
5. **Constant-time Euclidean `div` and `mod`:** Hardware integer division instructions (`idiv`, `div`, `sdiv`, `udiv`) have data-dependent cycle latencies on x86-64, AArch64, and RISC-V. Any division or remainder with a `#secret` dividend or divisor lowers to either:
   - constant-time Barrett/Montgomery multiplication (when the divisor is public), or
   - a fixed-width branchless binary restoring/non-restoring division loop using `ctselect` (when the divisor is secret).
6. **Floating-point prohibition on `#secret`:** Because IEEE floating-point hardware exhibits subnormal/denormal timing penalties and variable-latency `fdiv`/`fsqrt`, native `f32`/`f64` operations on `#secret` operands are **statically forbidden**; constant-time fixed-point `Fixed(m, n)` must be used instead.

### 6.2 Cranelift and Backend Codegen Mitigations

Compiler optimization passes can accidentally convert branchless IR back into conditional jumps (e.g., `select` lowering to compare-and-branch). Therefore `zed-codegen` enforces:
1. All secret selections lower exclusively through Cranelift's **`select_spectre_guard`** (guaranteed branchless `cmov` / `csel` + speculation barrier) or explicit bitwise `(mask & a) | (~mask & b)` arithmetic—never generic `select` or conditional branches.
2. Backend instruction-combining and if-conversion passes are locked against introducing secret branches or secret float-bitcast sequences.

### 6.3 Hardware Data-Independent Timing (Intel DOIT / Arm DIT)

| Architecture | Hardware Control | Normative Requirement Inside `@cryptosafe` |
|---|---|---|
| **x86-64 (Intel DOIT)** | `IA32_UARCH_MISC_CTL` (`DOITM` bit, OS/kernel-configured or verified at startup) | Only instructions in Intel's published **DOIT-safe** subset are permitted (basic ALU `add`/`sub`/`and`/`or`/`xor`/`shl`/`shr` with immediate or public shift, `imul`, `cmovcc`, fixed-address `mov`, vector `pand`/`por`/`pxor`/`padd*`/`pshufb` with public control). Variable-latency `div`/`idiv`, secret-index gathers (`vpgather*`), and non-DOIT ops are forbidden. |
| **AArch64 (Arm DIT)** | `PSTATE.DIT` (`msr dit, #1` on trampoline entry; restored on exit) | Only instructions in Arm's **FEAT_DIT** data-independent-timing subset (`add`, `sub`, `and`, `orr`, `eor`, `csel`, `mul`, `madd`, `lsl`/`lsr`/`asr`, NEON fixed-latency ops) are permitted. `sdiv`/`udiv` and variable-latency instructions are forbidden. |
| **Wasm / RISC-V** | Software branchless + `Zkt` (RISC-V data-independent execution latency extension) | Enforces `Zkt` subset on RISC-V where present; bitwise masking on Wasm (no `br_if` on secret operands). |

### 6.4 Post-Codegen and Post-Link Machine-Code Verification

**Normative:** After register allocation, instruction selection, and final linking, a dedicated machine-code verifier inspects emitted binary sections across two mandatory scopes:

1. **`@cryptosafe` functions:** Rejects the build if any `@cryptosafe` function contains:
   - any conditional branch depending on a `#secret`-tainted register or flag,
   - any memory load/store whose effective address depends on a `#secret`-tainted register,
   - any emitted opcode outside the target's DOIT / DIT / `Zkt` constant-time instruction whitelist, or
   - missing `zed_wipe` + register-scrubbing epilogue on exit from the locked trampoline stack ([01-zir-and-memory.md](./01-zir-and-memory.md)).
2. **TCB-critical compiler & runtime functions:** Inside self-hosted `zedc` and release runtime binaries, post-link binary inspection additionally audits TCB-critical functions (`zed-verify` certificate replayer, `zed-rt` Perceus RC / `zed_rt_stack_enter` / FFI FP-state save-restore shims, and `pure-zed-be` branch-displacement encoders) for ABI calling-convention compliance, relocation/PLT integrity (zero unexpected dynamic indirections), and stack-guard entry/exit invariants ([Self-Hosting and Bootstrap §2.3](../06-tooling-and-architecture/02-self-hosting-and-bootstrap.md#rust-compiler-retirement-criteria)).

### 6.5 Taint Enforcement Boundary and Explicit Threat-Model Exclusions

1. **Taint lattice & provenance boundary:** Taint facets (`#clean < #untrusted`) are verified statically by the type system up to explicitly audited `@sanitizer` boundaries; runtime binaries carry zero taint-tag overhead unless dynamic provenance logging is explicitly requested via the 4-face provenance engine (see [04-facets-units-and-security.md](../04-type-system-and-verification/04-facets-units-and-security.md)).
2. **Explicit threat-model exclusions:** `@cryptosafe` guarantees software-level constant-time execution, cache/branch-address independence, and memory/register zeroization against local co-resident and remote timing attackers under an honest OS/hardware ISA contract. It explicitly does **not** claim defense against:
   - physical power/electromagnetic side channels (DPA/SPA/EM) or fault-injection (Rowhammer, voltage glitching),
   - a compromised OS kernel, hypervisor, or malicious debugger with root privileges, or
   - undocumented CPU microarchitectural errata beyond published Intel DOIT, Arm DIT, RISC-V `Zkt`, and `select_spectre_guard` mitigations.

---

## 7. Zero-External-SDK 7-Target Cross-Compilation Architecture

**Normative:** Every self-hosted `zedc` binary running on **any host** — across all **6 native OS/ISA platforms** (`{linux, macos, windows} x {x86_64, aarch64}`) or running portably as **`zedc-wasm32-wasi.wasm`** (`wasm32-wasip1` / `wasm32-wasi`) inside a WASI Preview 1 runtime — **MUST** cross-compile pure-Zed programs to all **7 release targets** (6 native OS/ISA binaries + `wasm32-wasip1`) with **ZERO external C compiler, ZERO external OS SDK/sysroot, and ZERO external linker** (`ld`, `lld`, `link.exe`, Apple `ld64`, `codesign`, or `wasm-ld`).

### 7.1 The Seven Release Targets (6 Native + `wasm32-wasip1`) and Host-Independent Determinism

| # | Target Triple | Published `v0.0.1` Artifact | OS / Runtime Substrate | ISA | Output Binary Format | External SDK |
|---|---|---|---|---|---|---|
| 1 | `x86_64-linux` | `zedc-x86_64-linux` | Linux syscalls (static default; optional dynamic glibc/musl) | `x86_64` | ELF64 (`ET_EXEC` / static `ET_DYN` PIE, `536 B` Tier-0 fast path) | **None** |
| 2 | `aarch64-linux` | `zedc-aarch64-linux` | Linux syscalls (static default; optional dynamic glibc/musl) | `aarch64` | ELF64 (`ET_EXEC` / static `ET_DYN` PIE, `536 B` Tier-0 fast path) | **None** |
| 3 | `x86_64-macos` | `zedc-x86_64-macos` | System `/usr/lib/libSystem.B.dylib` (stable macOS ABI) | `x86_64` | Mach-O 64 + `LC_DYLD_CHAINED_FIXUPS` + ad-hoc `LC_CODE_SIGNATURE` | **None** |
| 4 | `aarch64-macos` | `zedc-aarch64-macos` | System `/usr/lib/libSystem.B.dylib` (Apple Silicon) | `aarch64` | Mach-O 64 + `LC_DYLD_CHAINED_FIXUPS` + ad-hoc SHA-256 `LC_CODE_SIGNATURE` | **None** |
| 5 | `x86_64-windows` | `zedc-x86_64-windows.exe` | `kernel32.dll`, `ws2_32.dll`, `bcrypt.dll`, `ntdll.dll` | `x86_64` | PE32+ / COFF + IAT + SEH `.pdata`/`.xdata` + `.reloc` | **None** |
| 6 | `aarch64-windows` | `zedc-aarch64-windows.exe` | `kernel32.dll`, `ws2_32.dll`, `bcrypt.dll`, `ntdll.dll` | `aarch64` | PE32+ / COFF ARM64 + IAT + SEH `.pdata`/`.xdata` + `.reloc` | **None** |
| 7 | `wasm32-wasip1` (`wasm32-wasi`) | `zedc-wasm32-wasi.wasm` | `wasi_snapshot_preview1` capability imports | `wasm32` | Wasm32 binary (optional `--simd128`) | **None** |

**Cross-Host Bit-Identity Invariant:** Selecting `--target <triple>` constructs an immutable `S0` `TargetSpec` / `BuildEnv` record containing zero host-environment paths, host timestamps, or host endianness leakage. Compiling the same pure-Zed workspace for `--target aarch64-macos` (or any other triple) on Linux `x86_64`, macOS `aarch64`, Windows `x86_64`, or `zedc-wasm32-wasi.wasm` **MUST** produce a **bit-for-bit identical** SHA-256 and BLAKE3 digest.

### 7.2 `libzed.sys.arch` Modular Directory Layout and `S0` Target Selection

All OS-specific and ISA-specific runtime primitives live in **`libzed.sys.arch`** (paired with the in-repo compiler-stdlib PE adapter mirror in **`zed/lib/arch/`**: `target.zed`, `linux.zed`, `macos.zed`, `windows.zed`, `wasi.zed`, `ffi_bridge.zed`, and `arch_test.zed`), cleanly factored along two orthogonal axes (`arch/os/` and `arch/isa/`) and selected at stratum `S0` via Universal Partial Evaluation over `TargetSpec` / `BuildEnv` ([07-reactivity-and-staging-theory.md §1.1](./07-reactivity-and-staging-theory.md#11-universal-partial-evaluation-across-every-layer-of-zed)). Because every module is ordinary type-checked Zed (zero `#ifdef` / `#[cfg]` token deletion), **every OS and ISA adapter is type-checked on every build** and non-selected target branches are erased cleanly by `S0` PE + interprocedural tree-shaking (`0` dead bytes emitted).

```text
libzed/src/sys/arch/
├── spec.zed                  # S0 TargetSpec, BuildEnv, OsKind, IsaKind, AbiKind
├── os/                       # Uniform capability-gated OS substrate
│   ├── linux/
│   │   ├── vm.zed            # mmap/munmap/mprotect/madvise/mlock, guard pages
│   │   ├── fs.zed            # openat2(RESOLVE_BENEATH|RESOLVE_NO_SYMLINKS) / O_NOFOLLOW
│   │   ├── proc.zed          # clone3/fork+execve/pidfd, pipe2(O_CLOEXEC), seccomp + Landlock
│   │   ├── net.zed           # non-blocking sockets, epoll_create1/ctl/wait (+ io_uring)
│   │   ├── time_sync.zed     # clock_gettime, getrandom, clone/futex threads
│   │   ├── console_args.zed  # raw UTF-8 argv/envp, stdin/stdout/stderr FD I/O
│   │   └── pmu.zed           # perf_event_open(HW_INSTRUCTIONS), fail-closed multiplex check
│   ├── macos/
│   │   ├── vm.zed            # mmap/mprotect/mlock, MAP_JIT + jit_write_protect + icache flush
│   │   ├── fs.zed            # openat(O_NOFOLLOW|O_DIRECTORY), ELOOP/ENOTDIR, F_GETPATH check
│   │   ├── proc.zed          # posix_spawn, pipe + FD_CLOEXEC, Seatbelt sandbox profiles
│   │   ├── net.zed           # BSD sockets + kqueue/kevent readiness multiplexing
│   │   ├── time_sync.zed     # clock_gettime/mach_absolute_time, getentropy, __ulock_wait
│   │   ├── console_args.zed  # UTF-8 argv/envp, POSIX FD console I/O
│   │   └── pmu.zed           # kpc/KPERF where permitted, else #pmuUnavailable + RtHeap bytes
│   ├── windows/
│   │   ├── vm.zed            # VirtualAlloc/Free/Protect/Lock, 4 KiB guard commits
│   │   ├── fs.zed            # CreateFileW/NtCreateFile reparse-point ban + \\?\ UTF-16 paths
│   │   ├── proc.zed          # CreateProcessW (PATH-only, .bat/.cmd dot ban, AppContainer)
│   │   ├── net.zed           # Winsock2 WSAStartup/WSASocketW/WSAPoll + IOCP readiness loop
│   │   ├── time_sync.zed     # QPC/PreciseFileTime, BCryptGenRandom, WaitOnAddress
│   │   ├── console_args.zed  # GetCommandLineW/EnvironmentStringsW, ConsoleW vs pipe handles
│   │   └── pmu.zed           # QueryThreadCycleTime/ETW PMC or #pmuUnavailable + RtHeap bytes
│   └── wasi/
│       ├── vm.zed            # Wasm linear memory.grow bump/slab allocator
│       ├── fs.zed            # wasi_snapshot_preview1 path_open over preopened dirs (no symlinks)
│       ├── proc.zed          # fail-closed #unsupported for spawn; proc_exit for exit codes
│       ├── net.zed           # WASI sock_accept/sock_recv/sock_send + poll_oneoff
│       ├── time_sync.zed     # clock_time_get, random_get, single-thread SerialScheduler
│       ├── console_args.zed  # args_get, environ_get, fd_read/fd_write
│       └── pmu.zed           # deterministic #pmuUnavailable + exact RtHeap byte counters
└── isa/                      # Uniform ISA-specific hardware substrate
    ├── x86_64/
    │   ├── cryptosafe.zed    # Intel DOIT whitelist, cmovcc/select_spectre_guard, XMM wipe
    │   ├── simd.zed          # baseline SSE2, v2+, v3 AVX2/FMA, v3+, crypto, v4, v4+ AVX-512
    │   ├── atomics.zed       # lock xadd/cmpxchg, mfence (S0 non-atomic when single-threaded)
    │   └── stack_probe.zed   # zed_rt_stack_enter + 4 KiB guard probe / Win64 __chkstk
    ├── aarch64/
    │   ├── cryptosafe.zed    # Arm FEAT_DIT (msr dit, #1 trampoline), csel, stack/NEON wipe
    │   ├── simd.zed          # ASIMD/NEON baseline, crypto (AES/SHA2/PMULL/DOTPROD), SVE2
    │   ├── atomics.zed       # LSE ldaddal/casal + LL/SC (S0 non-atomic when single-threaded)
    │   └── stack_probe.zed   # zed_rt_stack_enter + 4 KiB probe / WinARM64 __chkstk (x15)
    └── wasm32/
        ├── cryptosafe.zed    # software branchless masking (no secret br_if/br_table/index)
        ├── simd.zed          # Wasm SIMD128 (i8x16.swizzle, i32x4.dot) + scalar fallback
        ├── atomics.zed       # S0-erased non-atomic RC default (optional memory.atomic.*)
        └── stack_probe.zed   # linear-memory $__stack_pointer bounds check vs guard limit
```

**Capability-Confined Filesystem Invariant (All 4 OS Adapters):** Every `arch/os/*/fs.zed` implementation enforces symlink-free directory confinement with normalized `IoReason` error atoms (`#notFound`, `#notADirectory`, `#denied`, `#badName`, `#unsupported`):
- Linux uses `openat2(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS)` with component-wise `openat(O_NOFOLLOW | O_DIRECTORY)` fallback on older kernels.
- macOS uses component-wise `openat(O_NOFOLLOW | O_DIRECTORY)`, normalizing `ELOOP` vs. `ENOTDIR` identically to Linux, and verifies final path containment via `F_GETPATH`.
- Windows opens handles component-wise relative to the root directory handle (`FILE_FLAG_OPEN_REPARSE_POINT`, rejecting `FILE_ATTRIBUTE_REPARSE_POINT` symlinks/junctions fail-closed), normalizes UTF-8 internal paths to UTF-16 `\\?\` extended-length paths, and rejects reserved DOS device names (`CON`, `NUL`, `AUX`, `PRN`, `COM1`..`LPT9`).
- WASI opens strictly beneath host-preopened directory descriptors via `path_open` with `LOOKUPFLAGS = 0` (no symlink follow).

### 7.3 Per-OS / Per-ISA ABI and FFI Call-Lowering Architecture

Both internal Zed calls (which may optimize private calling conventions freely after whole-module analysis) and OS/FFI (`@foreign` / `@export("c")`) call boundaries are driven by one declarative `AbiSpec` covering all **6 ABI profiles**:

| ABI Profile | Targets | Arg Registers | Return Registers | Callee-Saved Registers | Shadow / Stack / Alignment | Platform-Specific Mandatory Rules |
|---|---|---|---|---|---|---|
| **SysV AMD64** | `x86_64-linux`, `x86_64-macos` | GPR: `rdi, rsi, rdx, rcx, r8, r9`; FP: `xmm0..xmm7` (`al` = XMM count for varargs) | `rax, rdx` (16 B `Word` direct) / `xmm0, xmm1` | `rbx, rbp, r12..r15` | `0 B` shadow; `rsp % 16 == 0` before `call`; 128 B red zone (disabled in `@cryptosafe`) | Leading `_` symbol prefix on `x86_64-macos`; raw `syscall` (`rax, rdi, rsi, rdx, r10, r8, r9`) on Linux. |
| **Win64 x64** | `x86_64-windows` | 4 shared register slots (`rcx/xmm0, rdx/xmm1, r8/xmm2, r9/xmm3`); rest on stack | `rax` / `xmm0`; 16 B `Word` & aggregates `> 8 B` via hidden caller pointer in `rcx` (shifting args to `rdx, r8, r9`) | `rbx, rbp, rdi, rsi, r12..r15` **AND `xmm6..xmm15`** (160 B!) | **Mandatory 32 B shadow (home) space** above return address on every call; `rsp % 16 == 0`; `0 B` red zone | Synthesized pure-Zed **`__chkstk`** invoked for frames `>= 4096 B` (probing every 4 KiB guard page downward); mandatory **SEH `.pdata` (`RUNTIME_FUNCTION`) + `.xdata` (`UNWIND_INFO` / `UNWIND_CODE`)** on every non-leaf function with canonical epilogue sequence. |
| **AAPCS64 Linux** | `aarch64-linux` | GPR: `x0..x7`; FP/SIMD: `v0..v7`; indirect struct ptr in `x8` | `x0, x1` (16 B `Word` direct) / `v0..v3` (HFAs) | `x19..x28, x29 (fp), x30 (lr), d8..d15` | `0 B` shadow; hardware-enforced 16 B `sp` alignment; `0 B` red zone | Raw Linux `svc #0` (`x8` = syscall nr, `x0..x5` args); LSE atomics feature-gated with LL/SC baseline. |
| **Apple ARM64** | `aarch64-macos` | GPR: `x0..x7`; FP/SIMD: `v0..v7`; indirect ptr in `x8`; **all variadic args on stack** | `x0, x1` (16 B `Word` direct) / `v0..v3` | `x19..x28, x29, x30, d8..d15` | `0 B` shadow; 16 B `sp` align; stack args `< 8 B` pack to natural alignment | **`x18` strictly reserved** (excluded from allocatable set); **leading `_` symbol prefix**; `ADRP` + `ADD`/`LDR` `PAGE21`/`PAGEOFF12` (and `GOT_LOAD_PAGE21`/`PAGEOFF12` via `__got`); JIT pages use `MAP_JIT` + `pthread_jit_write_protect_np` + `sys_icache_invalidate`. |
| **Windows ARM64** | `aarch64-windows` | GPR: `x0..x7`; FP/SIMD: `v0..v7`; indirect ptr in `x8` | `x0, x1` (16 B `Word` direct) / `v0..v3` | `x19..x28, x29, x30, d8..d15` | `0 B` shadow; 16 B `sp` align; `0 B` red zone | **`x18` strictly reserved** for Windows TEB (excluded from allocatable set); **`__chkstk`** invoked for frames `>= 4096 B` (`x15 = bytes / 16`); mandatory **ARM64 SEH `.pdata`/`.xdata`** (packed 1-word `RUNTIME_FUNCTION` where eligible or full ARM64 unwind codes). |
| **Wasm32 WASI** | `wasm32-wasip1` / `wasm32-wasi` | Typed Wasm value-stack params (`i32`/`i64`/`f32`/`f64`/`v128`) | Multi-value `(i64, i64)` for 16 B `Word` or linear-memory out-pointer | Structured Wasm locals (no physical spill registers) | Linear-memory shadow stack via global `$__stack_pointer` (16 B aligned) | Direct `wasi_snapshot_preview1` imports; zero raw syscalls or hardware unwind tables. |

**Win64 16-Byte `Word` ABI Note:** On SysV AMD64 and all AArch64 ABIs, Zed's 16-byte `Word { tag: u64, payload: u64 }` passes and returns in two registers (`(rax, rdx)` or `(x0, x1)`). On Win64 x64, external C ABI functions (`@export("c")` / `@foreign`) strictly follow Microsoft's rule (16-byte structs pass and return by hidden pointer in `rcx`), while Zed-internal `fastcc` functions keep `(rax, rdx)` register-pair returns with zero stack round-trip!

### 7.4 Parameterized Lowerer, `ArchRegModel`, and `ArchSchedModel`

To prevent N-target code duplication and divergence across `x86_64`, `aarch64`, and `wasm32`, the pure-Zed backend shares one SSA block-parameter lowerer, one `O(N log N)` Wimmer–Franz SSA linear-scan register allocator, and one list instruction scheduler parameterized purely by declarative per-target tables:

1. **Parameterized MIR Lowerer (`AbiSpec` + `IsaLowering`):**
   - Lowers legalized Low ZIR (post-tree-shake, post-contification, post-Perceus RC) into SSA block-parameter MIR (`zed/backend/x64_full/`, `zed/backend/arm64_full/`, `zed/backend/wasm_full/`).
   - Call/return/prologue/epilogue synthesis reads `AbiSpec` directly (`shadow_space_bytes`, `callee_saved_gpr`, `callee_saved_vec`, `reserved_regs`, `stack_probe_threshold`, `symbol_prefix`, `emit_seh_unwind`), so Linux, macOS, and Windows share the exact same x86-64 or AArch64 instruction selection rules.
   - All instruction encoders compute encodings algorithmically (REX/VEX/EVEX/ModRM/SIB on x86-64; 32-bit fixed instruction fields on AArch64; LEB128/bytecode on Wasm32) and enforce `decode(encode(inst)) == inst` round-trip verification.
2. **Wimmer–Franz SSA Linear-Scan Register Allocator (`ArchRegModel`):**
   - Operates strictly in `O(N log N)` using a start-position min-heap for unhandled intervals and per-register balanced interval trees for active/inactive intervals, parameterized by `ArchRegModel`:
     - **`allocatable_gpr` / `allocatable_vec`:** Computed as `isa_regs & ~abi.reserved_regs` (automatically removing `rsp`/`rbp` on x86-64, `sp`/`x29`/`x30` on all AArch64 targets, and **`x18`** on `aarch64-macos` and `aarch64-windows`).
     - **`operand_form`:** Handles x86-64 two-address destructive ops (`dst == src0`, inserting minimal coalesced moves only when `src0` remains live) vs. AArch64 three-address non-destructive ops (`add xd, xn, xm`).
     - **`fixed_constraints`:** Pre-colors fixed-register operands (x86-64 `idiv` in `rax:rdx`, variable shift count in `cl`, call argument/return registers, callee-saved clobber masks including `xmm6..xmm15` on Win64).
     - **`par_copy` resolution:** Lowers SSA block-parameter parallel copies cycle-safely using a dedicated scratch register (`r11` on x86-64, `x16`/`x17` IP0/IP1 on AArch64) or register swap without corrupting live values.
     - **`spill_layout`:** Assigns `8 B` aligned GPR spill slots and `16 B` aligned vector spill slots, reserving `32 B` below frame locals on Win64 for outgoing shadow space and emitting exact SEH `UNWIND_CODE` / DWARF CFI frame offsets simultaneously.
3. **Register-Pressure-Aware Instruction Scheduler (`ArchSchedModel`):**
   - Runs a deterministic `O(N log N)` list scheduler per basic block parameterized by `ArchSchedModel`:
     - **Latency & critical-path ranking:** Hides load-to-use (`3–5` cycles), integer multiply (`3–4` cycles), and FP/FMA (`4–5` cycles) latencies by prioritizing nodes on the longest downward latency chain.
     - **Pressure throttling:** Tracks live GPR and vector counts against `ArchRegModel` headroom (`14` allocatable GPRs on x86-64 vs. `26–27` on AArch64), immediately preferring value-killing instructions when live pressure approaches `allocatable - 2` to prevent avoidable spills.
     - **ISA macro-fusion & pairing:** Keeps `cmp`/`test` adjacent to `jcc` on x86-64; keeps `adds`/`subs`/`cmp` adjacent to `b.cc` and pairs adjacent stack/frame loads & stores into `ldp`/`stp` on AArch64.
     - **`@cryptosafe` barrier:** Forbids hoisting or reordering secret-tainted operations across `DOIT`/`DIT` boundaries or breaking `select_spectre_guard` sequences.

### 7.5 Built-In Pure-Zed Binary Emitters and Zero-External-Linker Linkers

Implemented as the pure-Zed package **`zed/backend/link/`** (`PortCaps = []`, 20 `.zed` modules + `zed.manifest`), format-neutral `UnitImage` caches (`unit_image.zed`, `reloc_apply.zed`, `reg_sched_model.zed`, `link_bytes.zed`) are dispatched through `dispatch.zed` (`link_for_target`, `link_demo_by_index`, `link_all_seven_demos`) and `abi_spec.zed` (`TargetTriple`: `#x86_64Linux`, `#aarch64Linux`, `#x86_64Macos`, `#aarch64Macos`, `#x86_64Windows`, `#aarch64Windows`, `#wasm32Wasi`) into four built-in pure-Zed binary emitters & linkers (`elf64_link.zed`, `macho64_link.zed` + `macho64_lc.zed` + `macho64_fixups.zed` + `macho64_codesign.zed` + `sha256.zed`, `pe_coff_link.zed` + `pe_coff_tables.zed`, and `wasm32_wasi_link.zed`, verified by canonical target demos in `link_demos.zed` and `link_demos_win.zed`) — eliminating every external system linker and OS SDK on the cross-compilation path:

1. **ELF64 Emitter & Static/Dynamic Linker (`x86_64-linux`, `aarch64-linux`):**
   - Performs `--gc-sections` atom reachability mark-sweep from `_start` / `@export` roots and deterministic section layout (`PT_LOAD` RX `.text`, RO `.rodata`, RW `.data`/`.bss`, `PT_GNU_STACK` non-executable).
   - Resolves all x86-64 (`R_X86_64_PC32`, `PLT32`, `64`, `GOTPCREL`) and AArch64 (`R_AARCH64_CALL26`, `JUMP26`, `ADR_PREL_PG_HI21`, `ADD_ABS_LO12_NC`, `LDST64_ABS_LO12_NC`) relocations directly into linked section bytes, synthesizing branch veneers/islands automatically when call distance exceeds AArch64's `±128 MiB` `BL` range.
   - Emits pure-Zed Linux syscall startup `_start` (`argc`/`argv`/`envp` extraction -> `main` -> `exit_group`), producing **zero-`PT_INTERP`, zero-`DT_NEEDED` fully static ELF64 binaries `< 1 MB`** with optional `.debug_line` DWARF 5 sections and Sealed Object Boundary local symbol binding.
2. **Mach-O 64 Emitter, Chained-Fixups Linker & Built-In Ad-Hoc SHA-256 Code Signer (`x86_64-macos`, `aarch64-macos`):**
   - Emits 64-bit Mach-O executables (`MH_MAGIC_64`, `CPU_TYPE_X86_64` / `CPU_TYPE_ARM64`, `MH_EXECUTE`, `MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE`) laid out on 16 KiB Apple Silicon page alignment (compatible with both 4 KiB x86-64 and 16 KiB ARM64 macOS kernels!):
     - Segments: `__PAGEZERO` (`0..4 GiB`), `__TEXT` (RX: `__text`, `__stubs`, `__const`, `__cstring`), `__DATA_CONST` (RO-after-fixup: `__got`), `__DATA` (RW: `__data`, `__bss`), and `__LINKEDIT` (RO).
     - Load commands: `LC_SEGMENT_64`, `LC_DYLD_CHAINED_FIXUPS`, `LC_DYLD_EXPORTS_TRIE`, `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER` (`/usr/lib/dyld`), `LC_LOAD_DYLIB` (`/usr/lib/libSystem.B.dylib` only — no macOS SDK `.tbd` files required because Zed embeds the minimal typed symbol table for POSIX/Mach primitives in `libSystem.B.dylib`), `LC_BUILD_VERSION`, `LC_MAIN`, deterministic BLAKE3-derived `LC_UUID`, and `LC_CODE_SIGNATURE`.
   - **Chained fixups (`LC_DYLD_CHAINED_FIXUPS`):** Encodes modern `dyld_chained_fixups_header`, `dyld_chained_starts_in_image`, and `DYLD_CHAINED_PTR_64_BIND` / `DYLD_CHAINED_PTR_64_REBASE` chains directly inside `__DATA_CONST.__got` and `__DATA`, linking `__stubs` trampolines (`adrp x16, slot@GOTPAGE; ldr x16, [x16, slot@GOTPAGEOFF]; br x16` on ARM64; `jmp [rip + got_slot]` on x86-64) with zero Apple `ld64` dependency.
   - **Built-in ad-hoc SHA-256 `LC_CODE_SIGNATURE`:** Because Apple Silicon enforces mandatory code signatures on every executed Mach-O image, the Mach-O linker computes and appends a complete `CS_MAGIC_EMBEDDED_SIGNATURE` SuperBlob containing a `CS_MAGIC_CODEDIRECTORY` (`version = 0x20400`, `flags = CS_ADHOC | CS_LINKER_SIGNED`, `hashType = CS_HASHTYPE_SHA256`, `pageSize = 12` [4 KiB], `execSegBase`/`execSegLimit`/`execSegFlags = CS_EXECSEG_MAIN_BINARY`) hashing every 4 KiB code page from offset `0` to the signature offset. Cross-compiled binaries from Linux, Windows, or `zedc.wasm` execute immediately on macOS ARM64/x86-64 with zero `codesign` step.
3. **PE32+ / COFF Emitter & Linker (`x86_64-windows`, `aarch64-windows`):**
   - Emits DOS stub + `PE\0\0` signature + COFF header (`IMAGE_FILE_MACHINE_AMD64` `0x8664` / `IMAGE_FILE_MACHINE_ARM64` `0xAA64`) + PE32+ Optional Header (`Magic = 0x20B`, `Subsystem = IMAGE_SUBSYSTEM_WINDOWS_CUI | GUI`, `DllCharacteristics = HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT | TERMINAL_SERVER_AWARE`, deterministic zero `TimeDateStamp`, computed PE checksum).
   - Sections: `.text` (RX), `.rdata` (RO: `.rodata` constants, `.xdata` SEH unwind tables, and synthesized Import Directory Table / ILT / IAT / Hint-Name entries importing strictly standard OS DLLs `kernel32.dll`, `ws2_32.dll`, `bcrypt.dll`, `ntdll.dll`), `.pdata` (RO: address-sorted `RUNTIME_FUNCTION` array registered in Data Directory #3 `Exception Table`), `.data` (RW), and `.reloc` (RO: base relocation directory enabling full 64-bit ASLR).
   - Emits indirect IAT call thunks (`call [rip + iat_rva]` on x64; `adrp + ldr + blr` on ARM64) directly from declarative OS import tables — requiring zero Windows SDK `.lib` files, zero `link.exe`, and zero MinGW toolchain.
4. **Wasm32 / WASI Preview 1 Emitter (`wasm32-wasip1` / `wasm32-wasi`):**
   - Emits validated Wasm32 binaries directly from structured RVSDG `Gamma`/`Theta` regions (Type, Import `wasi_snapshot_preview1`, Function, Table, Memory, Global `$__stack_pointer`, Export `memory`/`_start`, Element, Code, and Data sections) with optional `--simd128` vector lowering and zero external `wasm-ld` invocation.

### 7.6 Native vs. WASI (`zedc-wasm32-wasi.wasm`) PMU Benchmark Methodology and 7-Artifact CI Release Pipeline (`v0.0.1`)

#### Empirical Native vs. WASI (`zedc-wasm32-wasi.wasm`) Compile-Speed PMU Decision Benchmark

Because self-hosted `zedc` compiles to `wasm32-wasip1` (`wasm32-wasi`, published as `zedc-wasm32-wasi.wasm`) as well as all 6 native OS/ISA binaries, compiler distribution policy is grounded in reproducible hardware-PMU measurements comparing native host `zedc` against `zedc-wasm32-wasi.wasm` (executed under `wasmtime` and V8/Node):

1. **Benchmark Workloads:**
   - **Workload A (Full Self-Compilation):** Compiling the entire self-hosted `zedc` compiler (`zed/selfhost/` + `zed/backend/`) from scratch to native `stage3`.
   - **Workload B (Corpus & Pure-Zed Verification Suites):** Compiling and checking all 31 falsification corpus programs plus the 15-part pure-Zed selfhost verification suite (94 modules), 9-module `selfhost_bench_suite` (103 modules total), and 11-module `pure_zed_gap_closure` suite.
   - **Workload C (Incremental Edit Latency):** Single-module dirty-cone re-check and `UnitImage` relink (modeling LSP / `zedc dev` turnaround).
2. **Pinned Hardware-PMU & Scaling Protocol:**
   - Executed on a quiet, CPU-pinned host with `ZED_BENCH_REQUIRE_PMU=1` (failing closed on counter multiplexing), recording wall-clock time, hardware `RetiredInstructions`, peak RSS, cold startup latency, and **multi-core scaling at `1, 2, 4, 8, 12, 16` cores** (`Speedup(p)` and parallel efficiency vs. single-threaded WASI Preview 1).
   - **Distribution policy:** Native hosts receive minimal peak RSS (`~2.4 MiB` vs. `~21 MiB` for Wasm runtimes), full 1-to-16 core work-stealing speed, and zero external runtime dependency via the 6 native release binaries, while **`zedc-wasm32-wasi.wasm`** ships alongside them as the universal zero-install portable compiler, interactive browser playground compiler, and independent Diverse Double-Compiling (DDC) cross-check host.

#### Seven-Artifact CI Release Pipeline (`v0.0.1`)

Every tagged release (`v0.0.1` onward) executes a deterministic, self-tested 5-stage release pipeline:

1. **Hermetic Fixpoint & Wheeler DDC Verification:** Build `stage1 -> stage2 == stage3` on Linux `x86_64` under `env -i PATH=/nonexistent SOURCE_DATE_EPOCH=0` across distinct directories (`dir_a` vs. `dir_b`), assert bit-for-bit SHA-256 and BLAKE3 equality (`stage2.o == stage3.o` and `stage2 == stage3`), and verify Wheeler DDC (`stage2_A == stage2_B` via diverse host compilation and `zedc-wasm32-wasi.wasm`).
2. **Seven-Target Build & Zero-SDK Cross-Compilation (`6 Native + wasm32-wasip1`):** Produce and validate all **7 release binaries** with zero external platform SDKs:
   - `zedc-x86_64-linux` (ELF64, SysV AMD64)
   - `zedc-aarch64-linux` (ELF64, AAPCS64 Linux)
   - `zedc-x86_64-macos` (Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE`, SysV AMD64)
   - `zedc-aarch64-macos` (Mach-O 64 + chained fixups + ad-hoc SHA-256 `LC_CODE_SIGNATURE`, Apple ARM64)
   - `zedc-x86_64-windows.exe` (PE32+ / COFF + IAT + SEH `.pdata`/`.xdata` + `.reloc`, Win64 x64)
   - `zedc-aarch64-windows.exe` (PE32+ / COFF ARM64 + IAT + SEH `.pdata`/`.xdata` + `.reloc`, Windows ARM64)
   - `zedc-wasm32-wasi.wasm` (`--target wasm32-wasip1 --wasi`, Wasm32 WASI Preview 1)
3. **Cross-Host Bit-Identity Attestation:** Cross-compile identical pure-Zed target workspaces across Linux, macOS, Windows, and `zedc-wasm32-wasi.wasm` (`wasmtime`) and assert **identical SHA-256 and BLAKE3 digests across all 7 outputs** regardless of host OS or ISA.
4. **Native Self-Test & Pure-Zed Suite Matrix:** Execute every artifact natively on its platform runner (`ubuntu-latest`, `ubuntu-24.04-arm`, `macos-15-intel`, `macos-15` Apple Silicon, `windows-latest` x64, `windows-11-arm`, and `wasm-validate` + live `wasmtime` for `zedc-wasm32-wasi.wasm`), running `zedc --version`, `zedc info --json`, `zedc targets`, `zed/lib/arch/arch_test.zed`, and all 103 pure-Zed selfhost verification and benchmark modules (`zedc check --deny-warnings --dot-assign` + `zedc test --no-cache --dot-assign` + `zedc bench --dot-assign --size 64`) with `live_objects() == 0`.
5. **Checksums & Bootstrap Chain Attestation:** Publish all 7 release binaries alongside deterministic `SHA256SUMS.txt` and machine-verifiable `zed.bootstrap.zed0.v1` bootstrap chain records ([`BOOTSTRAP.md`](../../BOOTSTRAP.md), [`docs/BOOTSTRAPPING.md`](../../docs/BOOTSTRAPPING.md)).
