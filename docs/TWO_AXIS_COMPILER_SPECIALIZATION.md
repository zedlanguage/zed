# §10.0 Two-Axis Compiler Specialization (`HostSpec × TargetProfile`)

> **Status:** Authoritative Executable Architecture Specification (Pre-v0.0.1)
> **Normative References:**
> - `design/05-compilation-and-runtime/04-codegen-and-targets-part2.md` (§7.7 Two-Axis `S0` Compiler Specialization)
> - `docs/TODO.md` (§10.0 Two-Axis Compiler Specialization, §14.1–§14.3 Release Matrix & Zero-SDK Cross-Compilation)
> **Scope:** Pure-Zed self-hosted `zedc` (`zed/selfhost/zedc/**`, `zed/backend/**`, `zed/selfhost/stage/**`, `zed/lib/arch/**`) and bootstrap Rust verification/codegen bridges (`crates/zed-codegen/src/tree_shake_cg.rs`, `crates/zed-codegen/src/obj_emit.rs`, `crates/zed-codegen/src/strategy/target_spec.rs`, `crates/zed-driver/src/pure_zed_be/{cross,audit,fixpoint}.rs`).

---

## 1. Executive Architectural Invariant

A single pure-Zed compiler codebase (`zed/selfhost/**` + `zed/backend/**` + `zed/lib/arch/**`) produces every official and custom `zedc` binary—from a full cross-compiling workstation toolchain to a sub-megabyte single-target compiler or a browser-embedded `wasm32-wasi` compiler—with **zero C preprocessor `#ifdef` directives, zero Cargo feature-flag combinatorial explosion, and zero runtime dispatch overhead for excluded targets**.

Instead, `zedc` is parameterized by two orthogonal compile-time (`S0`) records:

$$\text{CompilerBuild} = \text{HostSpec} \times \text{CompilerTargetProfile}$$

1. **Axis 1 (`HostSpec`)** — *Where `zedc` itself executes*: host OS, CPU ISA, ABI, page size, core/thread budget, scheduler model, atomic vs. non-atomic RC, W^X JIT memory policy, hardware PMU support, and host SIMD tier.
2. **Axis 2 (`CompilerTargetProfile`, referred to as `TargetProfile` in §7.7 / CLI)** — *What `zedc` is compiled to emit and run*: the exact subset of output ISA backends, container linkers, GPU/HDL/MLIR/MCU emitters, and optional CLI subsystems (LSP, MCP, REPL, DWARF, live debug, proof/ABI tools).

Because both records are concrete `S0` constants at the chosen compiler entry point (`zedc build --entry <name> --target <host>`), `S0` partial evaluation (`zed/selfhost/stage/pipeline_pe.zed`) statically folds every host/target dispatch branch and prunes dead match arms (`PePrunedArms`), after which interprocedural tree-shaking (`zed/selfhost/stage/tree_shake.zed` and `crates/zed-codegen/src/tree_shake_cg.rs`) eliminates every unreachable backend, linker, scheduler, and CLI subsystem down to **0 bytes** in the emitted binary.

### 1.1 Naming Disambiguation: `CompilerTargetProfile` vs. Codegen `TargetProfile`

The repository already defines a per-target *hardware capability* struct named `TargetProfile` in `crates/zed-codegen/src/strategy/targets.rs` (instantiated across 12 `const` profiles in `crates/zed-codegen/src/strategy/profiles.rs` and specialized by `TargetSpec` in `crates/zed-codegen/src/strategy/target_spec.rs`). To avoid symbol collisions across Rust and pure-Zed modules, this specification enforces the following separation:

| Concept | Rust / Pure-Zed Symbol | Owner Module | Responsibility |
| :--- | :--- | :--- | :--- |
| **Per-Target Hardware Capability Profile** | `strategy::targets::TargetProfile` | `crates/zed-codegen/src/strategy/{targets,profiles,target_spec}.rs` | Describes *one* hardware target's SIMD width, FPU, scheduler (`HeartbeatWorkStealing` vs. `SerialCooperative`), `tau_fork_us`, and DIT support during lowering. |
| **Compiler Host Specification (Axis 1)** | `HostSpec` | `zed/lib/arch/target.zed` (extending `ArchTarget` + `RuntimeProfile`) | Describes the platform and runtime constraints under which the `zedc` executable itself runs. |
| **Compiler Build Target Profile (Axis 2)** | `CompilerTargetProfile` (CLI flag `--target-profile`, §7.7 `TargetProfile`) | `zed/selfhost/zedc/zedc_profiles.zed` (new) | Describes the *set* of output targets, container linkers, and optional compiler subsystems compiled into a `zedc` binary. |

---

## 2. Axis 1: `HostSpec` (Where `zedc` Runs)

`HostSpec` builds directly on the existing canonical 7-target platform taxonomy in `zed/lib/arch/target.zed` (`ArchTarget`, `OsKind`, `IsaKind`, `AbiKind`, `RuntimeProfile`, `TargetInfo`, `PeSubsystemMask`) and mirrors the serial-collapse semantics of `crates/zed-codegen/src/strategy/target_spec.rs` (`CoreBudget`, `ThreadSupport`, `HostEnv`, `ParLowering`).

### 2.1 Pure-Zed `HostSpec` Type Definition

Target module: `zed/lib/arch/host_spec.zed` (pure `SyntaxMode::DotAssign`, `PortCaps = []`).

```zed
import lib.arch.target.{
  AbiKind,
  ArchTarget,
  IsaKind,
  JitWxMode,
  OsKind,
  PeSubsystemMask,
  PmuMode,
  RuntimeProfile,
  TargetInfo,
};

/// Host parallel execution budget (mirrors `strategy::target_spec::CoreBudget`).
type HostCoreBudget = #unbounded | #singleCore | #maxCores(int[1..=1024]);

/// Host reference-counting atomicity mode derived at S0 from `HostSpec`.
type HostRcMode = #nonAtomicRc | #atomicRc;

/// Host SIMD tier available to the compiler itself (lexer, UTF-8 scan, hashing, bitsets).
type HostSimdTier = #scalarOnly | #x64Sse42 | #x64Avx2 | #arm64Neon | #wasmSimd128;

/// Host numeric representation policy for internal compiler passes.
type HostNumericPolicy = #nativeF64AndI64 | #deterministicSoftF64;

/// Axis 1: Compile-time specification of the platform on which `zedc` executes.
struct HostSpec {
  arch: ArchTarget,
  runtime: RuntimeProfile,
  core_budget: HostCoreBudget,
  simd_tier: HostSimdTier,
  numeric_policy: HostNumericPolicy,
}
```

### 2.2 Derived `S0` Host Invariants & Folding Rules

Every `HostSpec` resolves at `S0` time to a deterministic set of boolean/enum constants that control host runtime lowering:

1. **Scheduler Collapse (`SerialCooperative` vs. `HeartbeatWorkStealing`):**
   Consistent with `crates/zed-codegen/src/strategy/target_spec.rs` (`TargetSpec::single_core`, `ThreadSupport::Forbidden`, `HostEnv::Freestanding`), the host scheduler collapses to `SerialInline` whenever:
   ```zed
   host_is_serial(h: HostSpec) -> bool =
     h.runtime.single_core
     || !h.runtime.threads_allowed
     || h.runtime.kernel_mode
     || h.core_budget == #singleCore
     || h.arch == #wasm32Wasip1;
   ```
   When `host_is_serial(h) == true`:
   - `PeSubsystemMask.include_threads = false` and `PeSubsystemMask.include_scheduler = false`.
   - Every `ParFork`, `ParBool`, `DagSchedule`, and `ParFold` inside the compiler itself (e.g., parallel module checking or parallel function codegen) lowers inline with **zero** thread-pool, work-stealing deque, or mutex runtime calls.
2. **Non-Atomic RC Collapse (`HostRcMode`):**
   ```zed
   host_rc_mode(h: HostSpec) -> HostRcMode =
     if host_is_serial(h) then #nonAtomicRc else #atomicRc;
   ```
   On single-core or `wasm32-wasi` compiler builds, every compiler-internal heap object (`UnitImage`, `ZirModule`, AST arenas, interner tables) uses plain non-atomic `inc`/`dec` instead of `lock xadd` (x86-64) or `ldaddal` (AArch64), eliminating atomic bus traffic and cutting code size in hot compiler loops.
3. **OS Substrate Selection (`zed/lib/arch/{linux,macos,windows,wasi}.zed`):**
   Matching `h.arch` selects exactly one OS substrate module; the other three OS modules become dead code and are pruned to 0 bytes:
   - `#linuxX86_64` / `#linuxAarch64` -> `zed/lib/arch/linux.zed` (raw Linux syscalls / ELF64, `openat2` path confinement, `mprotect` W^X, `perf_event_open` PMU).
   - `#macosX86_64` / `#macosAarch64` -> `zed/lib/arch/macos.zed` (`libSystem.B.dylib`, `MAP_JIT` + `pthread_jit_write_protect_np`, `kperf` / best-effort PMU, 16 KiB pages on arm64, `x18` reserved).
   - `#windowsX86_64` / `#windowsAarch64` -> `zed/lib/arch/windows.zed` (`kernel32.dll`, `VirtualProtect` W^X, 32 B shadow space on Win64 x64, `__chkstk` probe at 4 KiB, `x18` TEB reserved on arm64).
   - `#wasm32Wasip1` -> `zed/lib/arch/wasi.zed` (`wasi_snapshot_preview1` imports `fd_write` / `proc_exit` / `path_open`, `jit_wx_mode = #jitDisabled`, `pmu_mode = #pmuDisabled`, `supports_threads = false`, `supports_process = false`).

### 2.3 Canonical 7-Host Matrix (`zed/lib/arch/target.zed`)

| Host Triple | `ArchTarget` | `OsKind` | `IsaKind` | `AbiKind` | Page Size | Default `JitWxMode` | Default `PmuMode` | Default `HostSimdTier` | Serial Collapse? |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `x86_64-linux` | `#linuxX86_64` | `#linux` | `#x86_64` | `#sysvX64` | 4 KiB | `#jitMprotect` | `#pmuHardware` | `#x64Sse42` | Opt-in (`--single-core`) |
| `aarch64-linux` | `#linuxAarch64` | `#linux` | `#aarch64` | `#aapcs64Linux` | 64 KiB | `#jitMprotect` | `#pmuHardware` | `#arm64Neon` | Opt-in (`--single-core`) |
| `x86_64-macos` | `#macosX86_64` | `#macos` | `#x86_64` | `#sysvX64` | 4 KiB | `#jitMapJit` | `#pmuBestEffort` | `#x64Sse42` | Opt-in (`--single-core`) |
| `aarch64-macos` | `#macosAarch64` | `#macos` | `#aarch64` | `#aapcs64Darwin` | 16 KiB | `#jitMapJit` | `#pmuBestEffort` | `#arm64Neon` | Opt-in (`--single-core`) |
| `x86_64-windows` | `#windowsX86_64` | `#windows` | `#x86_64` | `#win64X64` | 4 KiB | `#jitVirtualProtect` | `#pmuBestEffort` | `#x64Sse42` | Opt-in (`--single-core`) |
| `aarch64-windows` | `#windowsAarch64` | `#windows` | `#aarch64` | `#aapcs64Win` | 4 KiB | `#jitVirtualProtect` | `#pmuBestEffort` | `#arm64Neon` | Opt-in (`--single-core`) |
| `wasm32-wasi` | `#wasm32Wasip1` | `#wasi` | `#wasm32` | `#wasiImport` | 64 KiB | `#jitDisabled` | `#pmuDisabled` | `#scalarOnly` / `#wasmSimd128` | **Always** (`#nonAtomicRc`) |

---

## 3. Axis 2: `CompilerTargetProfile` (What `zedc` Can Emit)

### 3.1 Measured `zed/backend/**` Subsystem Inventory

A direct audit of `zed/backend/**` (at base commit `origin/main`) yields **18 backend subdirectories totaling ~66,300+ LOC** of pure-Zed lowering, encoding, ABI, linking, and verification code. Every subdirectory maps cleanly to a boolean predicate on `CompilerTargetProfile`:

| `zed/backend/` Subdirectory | Files | Measured LOC | Retained When (`CompilerTargetProfile` Predicate) |
| :--- | ---: | ---: | :--- |
| `x64_full/` (+ `x64/`, `native_x64.zed`) | 50+ | 14,606+ | `targets.x86_64_linux \|\| targets.x86_64_macos \|\| targets.x86_64_windows` |
| `arm64_full/` (+ `arm64/`, `native_arm64.zed`) | 47+ | 15,322+ | `targets.aarch64_linux \|\| targets.aarch64_macos \|\| targets.aarch64_windows` |
| `wasm_full/` (+ `wasm/`, `wasm_simd/`, `wasm*.zed`) | 42+ | 11,787+ | `targets.wasm32_wasi` |
| `link/` (`elf64`, `macho64`, `pe_coff`, `wasm32_wasi`, `icf`, `unit_image`) | 25 | 8,403 | Always retains `unit_image` + `icf`; per-format linkers gated by target OS (`elf64` / `macho64` / `pe_coff` / `wasm32_wasi`) |
| `abi/` (`inst_x64`, `inst_arm64`, `seh_arm64`, `seh_cfi`, `regalloc*`, `sched*`) | 24 | 8,004 | Core `regalloc`/`sched` retained for any native ISA; `inst_x64` gated on x64, `inst_arm64` + `seh_arm64` gated on arm64 |
| `gpu_full/` (`cuda_emit`, `spirv_emit`, `ozaki_*`, `quant_*`, `tile_schedule`) | 11 | 4,633 | `targets.gpu_cuda \|\| targets.gpu_spirv \|\| targets.gpu_metal` |
| `gpu_verify/` (+ `gpu_verify.zed`) | 5 | 1,427+ | `subsystems.gpu_verify && any_gpu_target(targets)` |
| `mop_verify/` | 10 | 2,684 | `subsystems.mop_verify` |
| `hdl/` (+ `hdl.zed`) | 8 | 2,375+ | `targets.hdl_verilog` |
| `mlir_llvm/` (+ `mlir_llvm.zed`) | 7 | 2,130+ | `targets.mlir_llvm` |
| `mcu/` (`cordic`, `emit`, `fixed`, `layout`, `targets`) | 6 | 1,845+ | `targets.mcu_cortex_m0 \|\| targets.mcu_cortex_m4 \|\| targets.mcu_rv32im \|\| targets.mcu_avr \|\| targets.mcu_xtensa` |
| `dist_exec/` (+ `dist_exec.zed`) | 6 | 1,626+ | `subsystems.dist_exec` |
| `approx_quant/` (+ `approx_quant.zed`) | 5 | 1,449+ | `subsystems.numeric_emulation \|\| any_gpu_target(targets) \|\| any_mcu_target(targets)` |
| `edge_tests/` (+ `edge_tests.zed`) | 4 | 567+ | Test-only root (`zedc_entry_smoke`), **0 B in all release profiles** |

**Key quantitative takeaway:** A `x86_64-linux-self` build needs only `x64_full` + `x64` + `link/{unit_image,icf,elf64_*}` + `abi/{core,inst_x64}`. It strips **~45,000+ LOC** of unreachable backend code (`arm64_full`, `wasm_full`, `gpu_full`, `gpu_verify`, `hdl`, `mlir_llvm`, `mcu`, `dist_exec`, `approx_quant`, `macho64_link`, `pe_coff_link`, `wasm32_wasi_link`, `inst_arm64`, `seh_arm64`, and `edge_tests`)—**over 68% of `zed/backend/**` source volume**—plus optional CLI subsystems (LSP, MCP, REPL, live debug, proof/ABI tools) when configured for ultra-compact mode.

### 3.2 Pure-Zed `CompilerTargetProfile` Type Definition

Target module: `zed/selfhost/zedc/zedc_profiles.zed` (pure `SyntaxMode::DotAssign`, `PortCaps = []`).

```zed
import lib.arch.target.{ArchTarget};

/// Exact closed bitset-as-struct of output targets compiled into `zedc`.
/// Every field is an S0 constant when constructed by a profile preset.
struct TargetEnableSet {
  // Canonical 7 release targets (`pure_zed_cmd.zed::ReleaseTargetTriple`)
  x86_64_linux: bool,
  aarch64_linux: bool,
  x86_64_macos: bool,
  aarch64_macos: bool,
  x86_64_windows: bool,
  aarch64_windows: bool,
  wasm32_wasi: bool,
  // Accelerators, HDL, and IR bridges (`zed/backend/{gpu_full,hdl,mlir_llvm}`)
  gpu_cuda: bool,
  gpu_spirv: bool,
  gpu_metal: bool,
  hdl_verilog: bool,
  mlir_llvm: bool,
  // Embedded MCU targets (`zed/backend/mcu/targets.zed` + extensibility)
  mcu_cortex_m0: bool,
  mcu_cortex_m4: bool,
  mcu_rv32im: bool,
  mcu_avr: bool,
  mcu_xtensa: bool,
}

/// Optional compiler & CLI subsystems compiled into `zedc`.
/// Maps 1-to-1 onto `zed/selfhost/zedc/zedc_lib_types.zed::SubcommandKind`.
struct CompilerSubsystemMask {
  jit: bool,
  lsp: bool,
  mcp: bool,
  repl: bool,
  dwarf: bool,
  gpu_verify: bool,
  mop_verify: bool,
  numeric_emulation: bool,
  dist_exec: bool,
  live_debug: bool,
  bench_pmu: bool,
  doc_and_diff: bool,
  proof_and_abi: bool,
}

/// Axis 2: Complete compiler-build target and subsystem profile.
struct CompilerTargetProfile {
  profile_id: Utf8String,
  targets: TargetEnableSet,
  subsystems: CompilerSubsystemMask,
}
```

### 3.3 Standard Profile Presets

| Preset Constant | `profile_id` | Enabled Targets | Enabled Subsystems | Primary Use Case |
| :--- | :--- | :--- | :--- | :--- |
| `PROFILE_ALL` | `"full"` | All 7 hosted/WASI + GPU (CUDA/SPIR-V/Metal) + HDL + MLIR + all MCUs | All (`jit` disabled automatically on `wasm32-wasi` host) | General-purpose developer & CI release (`zedc-<host>-full`) |
| `PROFILE_SELF(host)` | `"self"` | **Only** the single `ReleaseTargetTriple` matching `host.arch` | Core build/check/test/fmt/targets/info/size/explain + host `jit` (if native) + `dwarf`; **strips** LSP, MCP, REPL, GPU, HDL, MLIR, MCU, `dist_exec`, `live_debug` | Ultra-compact native compiler (`zedc-<host>-self`), CI runners, containers, self-hosting fixpoint |
| `PROFILE_CPU_ONLY` | `"cpu-only"` | All 6 native CPU triples + `wasm32-wasi` | Core + `jit` + `dwarf` + `lsp` + `mcp` + `repl` + `doc_and_diff` + `proof_and_abi`; **strips** `gpu_full`, `gpu_verify`, `hdl`, `mlir_llvm`, `mcu`, `dist_exec`, `approx_quant` | Cross-compiling workstation CLI without GPU/HDL/MCU weight |
| `PROFILE_WASM_ONLY` | `"wasm-only"` | `wasm32-wasi` only | Core build/check/fmt/targets/info/explain; **strips** all native ISAs, all native linkers, `jit`, `lsp`, `mcp`, `repl`, GPU, MCU | Browser playground, edge workers, WASI sandboxes (`zedc-wasm32-wasi-wasm-only.wasm`) |
| `PROFILE_LINUX_X64_ONLY` | `"linux-x64-only"` | `x86_64-linux` only | Core + `jit` + `dwarf` + `bench_pmu` | Minimal Linux x86-64 CI/server compiler |
| `PROFILE_DARWIN_ARM64_ONLY` | `"darwin-arm64-only"` | `aarch64-macos` only | Core + `jit` + `dwarf` | Minimal Apple Silicon compiler |
| `PROFILE_MCU_CORTEX_M` | `"mcu-cortex-m"` | `mcu_cortex_m0` + `mcu_cortex_m4` | Core build/check/fmt/targets/info/size + `numeric_emulation` (`fixed`/`cordic`); **strips** all 64-bit OS linkers, GPU, Wasm, `jit`, `lsp` | Embedded ARM Cortex-M firmware toolchain |
| `PROFILE_MCU_RV32IM` | `"mcu-rv32im"` | `mcu_rv32im` | Core + `numeric_emulation` (`fixed`/`cordic`) | Embedded RISC-V RV32IM firmware toolchain |
| `PROFILE_MCU_AVR` | `"mcu-avr"` | `mcu_avr` | Core + `numeric_emulation` | Embedded AVR / Arduino toolchain (extensible) |

### 3.4 Fail-Closed Diagnostics (`#targetNotCompiledIn` & `#subsystemNotCompiledIn`)

When a specialized `zedc` binary is asked to compile for an excluded target (e.g., `zedc-x86_64-linux-self build --target aarch64-macos app.zed`) or invoke an excluded subsystem (e.g., `zedc-x86_64-linux-self lsp`), it MUST fail closed at argument validation time—**before** reading or lowering the program—with a deterministic diagnostic:

```zed
/// Fail-closed specialization error returned before any compilation stage runs.
type ProfileGateError = #targetNotCompiledIn(
    requested: Utf8String,
    profile_id: Utf8String,
    enabled_targets: [Utf8String],
    suggested_profile: Utf8String,
  )
  | #subsystemNotCompiledIn(
    subsystem: Utf8String,
    profile_id: Utf8String,
    suggested_profile: Utf8String,
  );
```

- **Exit Code:** `2` (usage/capability mismatch, distinct from `1` compile error and `0` success).
- **Plain-Text Diagnostic Format:**
  ```text
  error[E-TARGET-NOT-COMPILED-IN]: target `aarch64-macos` is not compiled into this `zedc` binary (profile: `self`, host: `x86_64-linux`)
    enabled targets: x86_64-linux
    help: use a `full` or `cpu-only` zedc build (e.g., `zedc-x86_64-linux-full`), or rebuild with `--entry main_full`
  ```
- **JSON Diagnostic Format (`--json`, `zedc.error.v1` via `zed/selfhost/zedc/commands.zed::format_json_error_payload`):**
  ```json
  {
    "schema": "zedc.error.v1",
    "code": "E-TARGET-NOT-COMPILED-IN",
    "kind": "targetNotCompiledIn",
    "requested_target": "aarch64-macos",
    "profile_id": "self",
    "host": "x86_64-linux",
    "enabled_targets": ["x86_64-linux"],
    "suggested_profile": "full"
  }
  ```

### 3.5 `zedc targets` and `zedc info --json` Introspection Extensions

Both `zed/selfhost/zedc/inspect_commands.zed` (`cmd_targets_pure`, `zedc.targets.v1`) and `zed/selfhost/zedc/info_and_test.zed` (`render_info_output`) are parameterized by `(host: HostSpec, profile: CompilerTargetProfile)`:

- **`zedc targets` / `zedc targets --json`** emits every known target in canonical order with an explicit `"compiled_in": true | false` boolean alongside `"host_native": true | false`, plus top-level `"host_spec"` and `"target_profile"` metadata.
- **`zedc targets --check <triple>`** checks `profile_allows_target(profile, triple)` first: if `false`, it reports `"ready": false`, `"blocker": "targetNotCompiledIn"`, and exits with code `2`.
- **`zedc info --json`** adds a `"specialization"` object:
  ```json
  "specialization": {
    "host": "x86_64-linux",
    "host_serial": false,
    "host_rc_mode": "atomicRc",
    "host_simd_tier": "x64Sse42",
    "target_profile": "self",
    "enabled_targets": ["x86_64-linux"],
    "enabled_subsystems": ["jit", "dwarf", "bench_pmu"]
  }
  ```

---

## 4. Entry-Point Architecture & `S0` PE + Tree-Shaking Mechanics

### 4.1 Pure-Zed Entry-Point Layout (`zed/selfhost/zedc/zedc_profiles.zed` & `zedc_entry.zed`)

Currently, `zed/selfhost/zedc/zedc_entry.zed` defines `zedc_entry_smoke()`, which eagerly imports and references *every* CLI subsystem (`gpu_commands`, `lsp_commands`, `mcp_patch_rpc`, `repl`, `bench_cmd`, etc.), and `zed/selfhost/zedc/zedc_main.zed` dispatches directly to `zedc_main_run`.

Under §10.0, **every production entry point passes constant `(HostSpec, CompilerTargetProfile)` values into `run_cli_with_profile` and `compile_with_profile`**, while `zedc_entry_smoke` remains strictly a test-only root excluded from production `--entry` roots:

```zed
// zed/selfhost/zedc/zedc_profiles.zed (pure S0-specializable entry points)

/// Core parameterized CLI driver. All target & subsystem branches depend ONLY on
/// S0-known `host` and `profile` fields so `pipeline_pe.zed` folds them statically.
run_cli_with_profile(
  host: HostSpec,
  profile: CompilerTargetProfile,
  argv: [Utf8String],
) -> CliRunOutcome {
  // 1. Parse argv (lightweight, shared across all profiles)
  // 2. Gate subcommand against `profile.subsystems` -> #subsystemNotCompiledIn
  // 3. Gate requested target against `profile.targets` -> #targetNotCompiledIn
  // 4. Dispatch ONLY to statically-enabled backend / linker / subsystem arms
  ...
}

/// Core parameterized compilation entry point (used by CLI, library API, and self-hosting).
compile_with_profile(
  host: HostSpec,
  profile: CompilerTargetProfile,
  req: CompileRequest,
) -> CompileOutcome | ProfileGateError { ... }

/// Zero-arg entry points selectable via `zedc build --entry <name> --target <host>`.
/// `BuildEnv.host_spec` is injected as an S0 constant from `--target <host>` + host flags.
main() -> int = run_entry_exit(HOST_FROM_BUILD_ENV, PROFILE_ALL);
main_full() -> int = run_entry_exit(HOST_FROM_BUILD_ENV, PROFILE_ALL);
main_self() -> int =
  run_entry_exit(HOST_FROM_BUILD_ENV, profile_self_for(HOST_FROM_BUILD_ENV));
main_cpu_only() -> int = run_entry_exit(HOST_FROM_BUILD_ENV, PROFILE_CPU_ONLY);
main_wasm_only() -> int = run_entry_exit(HOST_FROM_BUILD_ENV, PROFILE_WASM_ONLY);
main_linux_x64_only() -> int = run_entry_exit(HOST_FROM_BUILD_ENV, PROFILE_LINUX_X64_ONLY);
main_darwin_arm64_only() -> int =
  run_entry_exit(HOST_FROM_BUILD_ENV, PROFILE_DARWIN_ARM64_ONLY);
main_mcu_cortex_m() -> int = run_entry_exit(HOST_FROM_BUILD_ENV, PROFILE_MCU_CORTEX_M);
main_mcu_rv32im() -> int = run_entry_exit(HOST_FROM_BUILD_ENV, PROFILE_MCU_RV32IM);
main_mcu_avr() -> int = run_entry_exit(HOST_FROM_BUILD_ENV, PROFILE_MCU_AVR);

/// Generic custom host x profile factory for programmatic / CI matrix builds.
main_target_spec(host: HostSpec, profile: CompilerTargetProfile) -> int =
  run_entry_exit(host, profile);
```

### 4.2 Profile-Guarded Linker & Backend Dispatch (`zed/backend/link/dispatch.zed`)

In `zed/backend/link/dispatch.zed`, `link_for_target` and `build_program_image` currently match all 7 `TargetTriple` variants unconditionally. Adding a profile-specialized wrapper `link_for_target_profiled` ensures that when `profile.targets.<triple> == false`, `S0` partial evaluation replaces the arm with `#targetNotCompiledIn` and **severs the static call edge** to `elf64_link`, `macho64_link`, `pe_coff_link`, or `wasm32_wasi_link`:

```zed
link_for_target_profiled(
  profile: CompilerTargetProfile,
  target: TargetTriple,
  img: UnitImage,
  ident: Utf8String,
) -> [int] | #linkError | ProfileGateError = match target {
  #x86_64Linux ->
    if profile.targets.x86_64_linux then elf64_link(target, img, ident)
    else target_not_compiled_in("x86_64-linux", profile),
  #aarch64Linux ->
    if profile.targets.aarch64_linux then elf64_link(target, img, ident)
    else target_not_compiled_in("aarch64-linux", profile),
  #x86_64Macos ->
    if profile.targets.x86_64_macos then macho64_link(target, img, ident)
    else target_not_compiled_in("x86_64-macos", profile),
  #aarch64Macos ->
    if profile.targets.aarch64_macos then macho64_link(target, img, ident)
    else target_not_compiled_in("aarch64-macos", profile),
  #x86_64Windows ->
    if profile.targets.x86_64_windows then pe_coff_link(target, img, ident)
    else target_not_compiled_in("x86_64-windows", profile),
  #aarch64Windows ->
    if profile.targets.aarch64_windows then pe_coff_link(target, img, ident)
    else target_not_compiled_in("aarch64-windows", profile),
  #wasm32Wasi ->
    if profile.targets.wasm32_wasi then wasm32_wasi_link(img, ident)
    else target_not_compiled_in("wasm32-wasi", profile),
};
```

The identical pattern applies to ISA lowering (`x64_full`, `arm64_full`, `wasm_full`, `gpu_full`, `hdl`, `mlir_llvm`, `mcu`) and to CLI subcommand dispatch in `zed/selfhost/zedc/zedc_lib.zed` (`#toolLsp` gated by `profile.subsystems.lsp`, `#toolMcp` by `profile.subsystems.mcp`, `#toolProof`/`#toolAbi` by `profile.subsystems.proof_and_abi`, etc.).

### 4.3 End-to-End 5-Stage Dead-Code Elimination Pipeline

When building `zedc-x86_64-linux-self` via `zedc build --entry main_self --target x86_64-linux zed/selfhost/zedc/zedc_profiles.zed`:

1. **Stage 1 — Entry Root Seeding (`zed/selfhost/stage/tree_shake.zed`):**
   `executable_entry_roots` seeds the root set with **only** `main_self` (and runtime bootstrap hooks), omitting `main_full`, `main_cpu_only`, `main_wasm_only`, `main_mcu_*`, and `zedc_entry_smoke`.
2. **Stage 2 — `S0` Partial Evaluation & Dead-Arm Pruning (`zed/selfhost/stage/pipeline_pe.zed`):**
   - `run_unit_specialization` (`specialize_unit_with_config`) binds `host = HOST_X86_64_LINUX` and `profile = PROFILE_SELF(HOST_X86_64_LINUX)` as `S0` compile-time constants.
   - `eval_bind_pe_node` propagates field projections (`profile.targets.aarch64_macos -> false`, `profile.subsystems.lsp -> false`, `host_is_serial(host) -> false` or `true`).
   - `eval_guard_pe_node` evaluates every `if profile.targets.<X>` and `if profile.subsystems.<Y>` guard statically, recording pruned branches in `PePrunedArms` so dead arms are **never emitted into residual ZIR**.
   - As a result, the specialized residual body of `link_for_target_profiled` contains **zero** references to `macho64_link`, `pe_coff_link`, or `wasm32_wasi_link`, and the specialized `run_cli_with_profile` contains **zero** references to `lsp_commands`, `mcp_patch_rpc`, `gpu_commands`, or `repl`.
3. **Stage 3 — Selfhost Interprocedural Residual Tree-Shaking (`zed/selfhost/stage/tree_shake.zed`):**
   - `shake_residual_module` / `shake_deduplicated_residual` traverses the call graph + constant-table references from the specialized `main_self` root in $O(V + E)$ time.
   - Every unreachable function, module, static table, and string literal belonging to excluded backends or subsystems is dropped; `compose_func_remap` compacts function IDs and updates `TreeShakeStats` (`compose_tree_shake_stats`).
4. **Stage 4 — Codegen Defensive Tree-Shake & Stack/Leaf Preparation (`crates/zed-codegen/src/tree_shake_cg.rs`):**
   - `defensive_shake_if_needed` verifies that no dead functions survived post-PE lowering and prunes any newly orphaned helpers after `maybe_inline_leaf_calls` and `contify_module_in_place` inside `run_prepare_module`.
   - `compute_func_stack_guards_and_leaves` runs iterative $O(V + E)$ Tarjan SCC (with `MAX_BOUNDED_ACYCLIC_DEPTH = 16`) over the compacted residual call graph, remapping `share_roots` (`remap_share_roots`), `jit_overrides` (`remap_jit_overrides`), and `backend_bundle` (`remap_backend_bundle_opt`) into the final `PreparedModule`.
5. **Stage 5 — Linker ICF & Zero-SDK Container Emission (`zed/backend/link/{icf,dispatch}.zed`):**
   - `ui_safe_icf` (`zed/backend/link/icf.zed`) merges identical read-only functions and constant blobs in `UnitImage`.
   - The host's native container linker (`elf64_link`, `macho64_link`, `pe_coff_link`, or `wasm32_wasi_link`) emits a stripped standalone executable with zero external SDK or libc bloat, verified by `crates/zed-driver/src/pure_zed_be/audit.rs`.

### 4.4 Crucial Soundness Invariant: No Eager Static Registration Tables

For `S0` PE + tree-shaking to achieve 0-byte retention of excluded backends, **no module imported by `zedc_profiles.zed` may construct a top-level constant array or map of function pointers to all backends or all subcommands**. Specifically:
- `zedc_lib.zed` subcommand dispatch MUST use explicit `match` arms guarded by `if profile.subsystems.<S>` rather than a static jump table of closures.
- `zed/selfhost/zedc/zedc_entry.zed::zedc_entry_smoke` MUST NOT be transitively reachable from any `main_*` production entry point.
- Constant metadata tables (such as `zed/selfhost/zedc/inspect_commands.zed` target descriptions) carry only plain strings/integers (a few hundred bytes), never backend function pointers, so `zedc targets` can accurately list `"compiled_in": false` targets without retaining their codegen modules.

---

## 5. Canonical Release Matrix & Binary Size Budgets

### 5.1 Official Release Artifacts (17 Canonical Builds)

Binary size budgets are grounded in `crates/zed-driver/src/pure_zed_be/audit.rs` (`MAX_STANDALONE_AOT_BYTES` for minimal user binaries, stripped ELF64/Mach-O 64/PE32+/Wasm32-WASI container audits) and the measured 66.3 kLOC `zed/backend/**` distribution in §3.1.

| Artifact Name | Axis 1 (`HostSpec`) | Axis 2 (`CompilerTargetProfile`) | Entry Point | Stripped Target Budget | Expected Reduction vs. `full` |
| :--- | :--- | :--- | :--- | ---: | ---: |
| `zedc-x86_64-linux-full` | `x86_64-linux` (multi-core) | `PROFILE_ALL` | `main_full` | $\le 3.5\text{ MB}$ | baseline (`100%`) |
| `zedc-x86_64-linux-self` | `x86_64-linux` (multi-core) | `PROFILE_SELF` | `main_self` | $\le 1.2\text{ MB}$ | $\approx 65\text{--}72\%$ smaller |
| `zedc-aarch64-linux-full` | `aarch64-linux` (multi-core) | `PROFILE_ALL` | `main_full` | $\le 3.5\text{ MB}$ | baseline |
| `zedc-aarch64-linux-self` | `aarch64-linux` (multi-core) | `PROFILE_SELF` | `main_self` | $\le 1.2\text{ MB}$ | $\approx 65\text{--}72\%$ smaller |
| `zedc-x86_64-macos-full` | `x86_64-macos` (multi-core) | `PROFILE_ALL` | `main_full` | $\le 3.6\text{ MB}$ | baseline (includes ad-hoc `LC_CODE_SIGNATURE`) |
| `zedc-x86_64-macos-self` | `x86_64-macos` (multi-core) | `PROFILE_SELF` | `main_self` | $\le 1.3\text{ MB}$ | $\approx 64\text{--}70\%$ smaller |
| `zedc-aarch64-macos-full` | `aarch64-macos` (multi-core) | `PROFILE_ALL` | `main_full` | $\le 3.6\text{ MB}$ | baseline (16 KiB segment align + `LC_CODE_SIGNATURE`) |
| `zedc-aarch64-macos-self` | `aarch64-macos` (multi-core) | `PROFILE_SELF` | `main_self` | $\le 1.3\text{ MB}$ | $\approx 64\text{--}70\%$ smaller |
| `zedc-x86_64-windows-full.exe` | `x86_64-windows` (multi-core) | `PROFILE_ALL` | `main_full` | $\le 3.6\text{ MB}$ | baseline (includes `.pdata` SEH unwind) |
| `zedc-x86_64-windows-self.exe` | `x86_64-windows` (multi-core) | `PROFILE_SELF` | `main_self` | $\le 1.3\text{ MB}$ | $\approx 64\text{--}70\%$ smaller |
| `zedc-aarch64-windows-full.exe` | `aarch64-windows` (multi-core) | `PROFILE_ALL` | `main_full` | $\le 3.6\text{ MB}$ | baseline |
| `zedc-aarch64-windows-self.exe` | `aarch64-windows` (multi-core) | `PROFILE_SELF` | `main_self` | $\le 1.3\text{ MB}$ | $\approx 64\text{--}70\%$ smaller |
| `zedc-wasm32-wasi-full.wasm` | `wasm32-wasi` (serial, non-atomic RC) | `PROFILE_ALL` (no host JIT) | `main_full` | $\le 2.8\text{ MB}$ | $\approx 20\%$ smaller than native `full` (no threads/JIT) |
| `zedc-wasm32-wasi-wasm-only.wasm` | `wasm32-wasi` (serial, non-atomic RC) | `PROFILE_WASM_ONLY` | `main_wasm_only` | $\le 0.9\text{ MB}$ | $\approx 74\%$ smaller than native `full` |
| `zedc-x86_64-linux-cpu-only` | `x86_64-linux` (multi-core) | `PROFILE_CPU_ONLY` | `main_cpu_only` | $\le 2.4\text{ MB}$ | $\approx 31\%$ smaller (strips GPU/HDL/MLIR/MCU) |
| `zedc-x86_64-linux-mcu-cortex-m` | `x86_64-linux` (single-core opt) | `PROFILE_MCU_CORTEX_M` | `main_mcu_cortex_m` | $\le 1.0\text{ MB}$ | $\approx 71\%$ smaller |
| `zedc-x86_64-linux-mcu-rv32im` | `x86_64-linux` (single-core opt) | `PROFILE_MCU_RV32IM` | `main_mcu_rv32im` | $\le 1.0\text{ MB}$ | $\approx 71\%$ smaller |

### 5.2 Single-Host Zero-SDK Cross-Build Pipeline

Using `zed/backend/link/dispatch.zed` and `crates/zed-driver/src/pure_zed_be/cross.rs` (`CrossLinkerSession`, `build_cross_target_with_session`, `audit_cross_binary`), a single Linux x86-64 CI host builds and structurally audits all 17 release artifacts with **zero** external cross-compilers, **zero** macOS SDKs, and **zero** Windows SDKs:

```bash
# Example single-host matrix build (pure-Zed self-hosted zedc):
ENTRY=zed/selfhost/zedc/zedc_profiles.zed
HOSTS="x86_64-linux aarch64-linux x86_64-macos aarch64-macos"
HOSTS="$HOSTS x86_64-windows aarch64-windows"
for host in $HOSTS; do
  zedc build --entry main_full --target "$host" -o "dist/zedc-${host}-full" "$ENTRY"
  zedc build --entry main_self --target "$host" -o "dist/zedc-${host}-self" "$ENTRY"
done
zedc build --entry main_full --target wasm32-wasi \
  -o dist/zedc-wasm32-wasi-full.wasm "$ENTRY"
zedc build --entry main_wasm_only --target wasm32-wasi \
  -o dist/zedc-wasm32-wasi-wasm-only.wasm "$ENTRY"
```

Every emitted binary passes `audit_cross_binary` (`crates/zed-driver/src/pure_zed_be/audit.rs`):
- `audit_elf64`: ELF64 magic, machine (`62` x64 / `183` arm64), `PT_LOAD` bounds & alignment (4 KiB / 64 KiB), executable segment, zero `DT_RPATH`/`DT_RUNPATH`.
- `audit_macho64`: Mach-O 64 magic `0xFEED_FACF`, CPU type (`0x0100_0007` / `0x0100_000C`), page-aligned `LC_SEGMENT_64`, `LC_MAIN`, `/usr/lib/libSystem.B.dylib`, `LC_DYLD_CHAINED_FIXUPS` leading `_` imports, and valid `LC_CODE_SIGNATURE` CodeDirectory (`0xFADE_0CC0` / `0xFADE_0C02`).
- `audit_pe32plus`: `MZ` + `PE\0\0`, machine (`0x8664` / `0xAA64`), `0x020B` PE32+, 4 KiB section / 512 B file alignment, `.text`/`.rdata`/`.pdata` and valid Exception/Import directory RVAs.
- `audit_wasm32_wasi`: valid Wasm binary magic/version and `wasi_snapshot_preview1` imports only.

---

## 6. Verification, Parity, Fixpoint & PMU Audit Plan

All four verification invariants below are mandatory release gates before §10.0 is marked complete in `docs/TODO.md`:

### 6.1 Invariant 1 — Specialization Bit-Identity (`zedc-<host>-self == zedc-<host>-full`)

For every host $H$ and every canonical test program $P$ targeting $H$:

$$\text{BLAKE3}\bigl(\text{compile}(\texttt{zedc-}H\texttt{-self}, P, H)\bigr) = \text{BLAKE3}\bigl(\text{compile}(\texttt{zedc-}H\texttt{-full}, P, H)\bigr)$$

and identically for SHA-256. Furthermore, `zedc-<host>-self` must satisfy the Stage-2 == Stage-3 deterministic self-hosting fixpoint attestation (`crates/zed-driver/src/pure_zed_be/fixpoint.rs::attest_stage2_stage3_bytes` + `write_fixpoint_attestation_sidecar` + `verify_fixpoint_sidecar` using domain `"zed.bootstrap_fixpoint.v1"`):
- `stage2_self` (compiled by `stage1_full` with `--entry main_self`) compiles `stage3_self` (with `--entry main_self`) and proves `stage2_self == stage3_self` byte-for-byte.

### 6.2 Invariant 2 — Zero Dead-Backend & Dead-Subsystem Symbols (`BackendSymbolDenylist`)

Extending `COMPILER_SYMBOL_DENYLIST` and `check_standalone_elf` in `crates/zed-codegen/src/obj_emit.rs`, every specialized binary is audited against a profile-specific forbidden symbol & rodata denylist:

| Profile | Mandatory Forbidden Symbol / Substring Denylist (0 Matches Required) |
| :--- | :--- |
| `x86_64-linux-self` | `arm64_full`, `inst_arm64`, `seh_arm64`, `wasm_full`, `wasm32_wasi_link`, `macho64_link`, `pe_coff_link`, `gpu_full`, `cuda_emit`, `spirv_emit`, `ozaki_`, `hdl_`, `mlir_llvm`, `mcu_`, `lsp_session`, `mcp_patch`, `repl_multiline`, `dist_exec` |
| `aarch64-macos-self` | `x64_full`, `inst_x64`, `elf64_link`, `pe_coff_link`, `wasm_full`, `wasm32_wasi_link`, `gpu_full`, `hdl_`, `mlir_llvm`, `mcu_`, `lsp_session`, `mcp_patch`, `repl_multiline` |
| `wasm32-wasi-wasm-only` | `x64_full`, `arm64_full`, `elf64_link`, `macho64_link`, `pe_coff_link`, `gpu_full`, `hdl_`, `mlir_llvm`, `mcu_`, `jit_wx`, `heartbeat_steal`, `pthread_` |
| `*-cpu-only` | `gpu_full`, `cuda_emit`, `spirv_emit`, `ozaki_`, `gpu_verify`, `hdl_`, `mlir_llvm`, `mcu_`, `cordic_`, `dist_exec` |
| `*-mcu-cortex-m` | `x64_full`, `arm64_full`, `wasm_full`, `elf64_link`, `macho64_link`, `pe_coff_link`, `gpu_full`, `hdl_`, `mlir_llvm`, `mcu_rv32im`, `lsp_session`, `mcp_patch` |
| Any `--single-core` host | `heartbeat_work_steal`, `zed_rt_par_fork`, `zed_rt_thread_spawn` |

### 6.3 Invariant 3 — Fail-Closed `#targetNotCompiledIn` Negative Matrix

Automated integration tests invoke every non-`full` binary against every excluded target and subsystem in both plain-text and `--json` modes, asserting:
1. Process exit code is strictly `2`.
2. JSON output validates against `zedc.error.v1` with `"kind": "targetNotCompiledIn"` (or `"subsystemNotCompiledIn"`) and exact `enabled_targets`.
3. Zero partial output files are created on disk.
4. `zedc targets --json` and `zedc info --json` accurately reflect the compiled-in target set and host specialization flags.

### 6.4 Invariant 4 — Core-0 Hardware PMU Scaling Gate (`ZED_BENCH_REQUIRE_PMU=1`)

Pinned to Core 0 with hardware PMU counters required (`ZED_BENCH_REQUIRE_PMU=1`):
1. **Linear Specialization Complexity ($`1\times \to 8\times`$):** Scaling the input module graph size from $1\times$ to $8\times$ through `run_unit_specialization` (`pipeline_pe.zed`), `shake_residual_module` (`tree_shake.zed`), and `compute_func_stack_guards_and_leaves` (`tree_shake_cg.rs`) must exhibit linear $O(V + E)$ instruction-count scaling (ratio $`\le 10.5\times`$ at $`8\times`$ input, zero quadratic blowup).
2. **Startup & Footprint Advantage:** `zedc-x86_64-linux-self --version` / `zedc-x86_64-linux-self check` must retire strictly fewer instructions and map strictly fewer `.text`/`.rodata` pages than `zedc-x86_64-linux-full` on the same workload.

---

## 7. Implementation Roadmap (Disjoint Phased Workstreams)

Each phase is scoped to disjoint files so parallel workers can execute and land cleanly on `origin/main`:

| Phase | Owned Files | Deliverable & Exit Criteria |
| :--- | :--- | :--- |
| **Phase 1 — Axis 1 `HostSpec` Foundation** | `zed/lib/arch/host_spec.zed` (new), `zed/lib/arch/arch_test.zed` | Define `HostSpec`, `HostCoreBudget`, `HostRcMode`, `HostSimdTier`, `host_is_serial`, `host_rc_mode`, and canonical constructors for all 7 hosts; 100% pure-Zed unit tests. |
| **Phase 2 — Axis 2 `CompilerTargetProfile` & Fail-Closed Diagnostics** | `zed/selfhost/zedc/zedc_profiles.zed` (new), `zed/selfhost/zedc/inspect_commands.zed`, `zed/selfhost/zedc/info_and_test.zed` | Define `TargetEnableSet`, `CompilerSubsystemMask`, `CompilerTargetProfile`, all 9 presets, `#targetNotCompiledIn` / `#subsystemNotCompiledIn` formatters, and `zedc targets` / `zedc info --json` specialization fields. |
| **Phase 3 — Profile-Guarded Backend & CLI Dispatch** | `zed/backend/link/dispatch.zed`, `zed/selfhost/zedc/zedc_lib.zed`, `zed/selfhost/zedc/zedc_main.zed`, `zed/selfhost/zedc/zedc_entry.zed` | Route `link_for_target_profiled`, ISA lowering, and CLI subcommands through S0-guarded `if profile.*` branches; decouple `zedc_entry_smoke` from production `main_*` roots. |
| **Phase 4 — Driver `--entry` & `--target-profile` Wiring** | `crates/zed-driver/src/pure_zed_be/{cross,audit,fixpoint}.rs`, `crates/zedc/src/cli_args.rs` | Wire `zedc build --entry <name> --target <host>` into `executable_entry_roots` + `run_unit_specialization` + `defensive_shake_if_needed`; add `BackendSymbolDenylist` checks to `audit_cross_binary`. |
| **Phase 5 — Release Matrix, Bit-Identity & PMU Verification** | `crates/zed-driver/tests/two_axis_specialization_parity_pmu.rs` (new), `zed/tests/two_axis_specialization_e2e/` (new) | Verify `zedc-<host>-self == zedc-<host>-full` BLAKE3/SHA-256 bit-identity, Stage-2 == Stage-3 fixpoint, 0 forbidden symbols, `#targetNotCompiledIn` negative matrix, binary size budgets, and Core-0 PMU $1\times \to 8\times$ linear scaling. |
