# Two-Axis `HostSpec × TargetProfile` Specialization Plan (§10.0)

`zedc` is a single self-hosted compiler codebase that can specialize itself at compile time for any
`(HostSpec, TargetProfileSet)` pair. Instead of shipping one monolithic compiler binary containing
every CPU backend, GPU lowering pipeline, desktop linker, multithreaded runtime scheduler, and
arbitrary-precision numeric implementation, `S0` partial evaluation (PE) and compile-time feature
gating tree-shake all unreachable compiler subsystems away.

## 1. Two-Axis Data Model

Compiler specialization is factored along two orthogonal axes:

```math
\mathcal{S} = \text{HostSpec} \times \mathcal{P}^{+}(\text{TargetProfile})
```

where $\text{HostSpec}$ describes the execution environment of the `zedc` binary itself and
$\text{TargetProfileSet} \in \mathcal{P}^{+}(\text{TargetProfile})$ is a non-empty set of target
profiles ($`1 \le k \le 16`$) that the specialized `zedc` binary is capable of compiling for.

### 1.1 Axis 1: `HostSpec` (Where `zedc` Runs)

| Field | Domain | Purpose |
| --- | --- | --- |
| `os` | `Linux`, `MacOs`, `Windows`, `Wasi` | Host operating system / sandbox ABI |
| `arch` | `X86_64`, `Aarch64`, `Riscv64`, `Wasm32` | Host instruction set architecture |
| `wasm` | `None`, `WasiPreview2`, `BrowserWasm` | WebAssembly host runtime contract |
| `features` | Bitmask (`SIMD`, `THREADS`, `MMAP`, `NATIVE_LINKER`) | Optional host capabilities |

**Validation invariants (`HostSpec`):**
1. `os == Wasi` requires `arch == Wasm32`, `wasm != None`, and `NATIVE_LINKER` unset.
2. `wasm != None` requires `arch == Wasm32`.
3. Only defined host feature bits (`0x0F`) may be set.

### 1.2 Axis 2: `TargetProfile` (What `zedc` Emits)

| Field | Domain | Purpose |
| --- | --- | --- |
| `arch` | `X86_64`, `Aarch64`, `Riscv64`, `Riscv32`, `CortexM`, `Avr`, `Wasm32` | Output machine ISA |
| `abi` | `SysV`, `Darwin`, `Win64`, `Eabi`, `WasiP2`, `Freestanding` | Calling convention & object ABI |
| `os` | `Linux`, `MacOs`, `Windows`, `Wasi`, `None` | Target operating system |
| `cores` | `SingleCore`, `MultiCore` | Concurrency / scheduler requirement |
| `gpu_caps` | Bitmask (`VULKAN`, `METAL`, `WEBGPU`, `CUDA`) | Required GPU codegen backends |
| `numeric_reprs` | Bitmask (`I64`, `F64`, `BIGINT`, `DECIMAL`, `F32`, `I32_ONLY`) | Required runtime numeric families |
| `alloc_mode` | `HeapRc`, `ArenaOnly`, `StaticNoAlloc` | Memory management model |

**Validation invariants (`TargetProfile`):**
1. MCU architectures (`Avr`, `CortexM`, `Riscv32`) must use `os == None` and `abi` in `{Eabi, Freestanding}`.
2. `Avr` requires `cores == SingleCore` and `gpu_caps == 0`.
3. `Wasm32` requires `abi == WasiP2` or `abi == Freestanding`, and `os` in `{Wasi, None}`.
4. `numeric_reprs` must be non-zero and contain only defined bits (`0x3F`).
5. `alloc_mode == StaticNoAlloc` forbids `BIGINT` (heap-grown arbitrary-precision integers).

## 2. Specialization Algebra & `S0` PE Tree-Shaking Guarantees

Given a validated pair $(h, T)$ with $`T = \{t_1, \dots, t_k\}`$, `plan_for_target_set` computes a
deterministic `SpecializationPlan` in $O(k)$ time and $`0\text{ B}`$ heap allocation ($`O(1)`$ for a
single target via `plan_for_target`):

```math
B(T) = \bigvee_{i=1}^{k} \text{backend\_bit}(t_i.\text{arch}), \qquad
G(T) = \bigvee_{i=1}^{k} t_i.\text{gpu\_caps}, \qquad
N(T) = \bigvee_{i=1}^{k} t_i.\text{numeric\_reprs}
```

From $(B, G, N)$ and the per-target scheduler/OS/allocator flags, the planner derives a 9-bit
dead-code pruning mask `prune_mask` that drives `S0` partial evaluation and Rust feature gating:

| Prune Bit | Flag | `S0` PE Elision Guarantee |
| --- | --- | --- |
| `1 << 0` | `PRUNE_DESKTOP_LINKER` | Strips ELF/Mach-O/PE desktop linker drivers and dynamic relocation tables |
| `1 << 1` | `PRUNE_GPU_PIPELINE` | Strips SPIR-V, MSL, WGSL, and PTX lowering passes when $G(T) = 0$ |
| `1 << 2` | `PRUNE_MT_SCHEDULER` | Elides work-stealing `HeartbeatDeque`, thread pools, and atomic RC barriers |
| `1 << 3` | `PRUNE_BIGINT_NUM` | Elides arbitrary-precision `BigInt` limb arithmetic and heap allocations |
| `1 << 4` | `PRUNE_DECIMAL_NUM` | Elides fixed/decimal arithmetic tables and formatting routines |
| `1 << 5` | `PRUNE_F64_NUM` | Elides IEEE-754 `f64` software/canonical folding paths on integer-only MCUs |
| `1 << 6` | `PRUNE_F32_NUM` | Elides `f32` vector/scalar lowering when unused |
| `1 << 7` | `PRUNE_HEAP_RC` | Elides Perceus heap RC slab/freelist runtime when all targets are arena/static |
| `1 << 8` | `PRUNE_NON_HOST_BACKENDS` | Elides every ISA emitter whose bit is unset in $B(T)$ |

Because `SpecializationPlan` is constant at `S0` compile time, every branch on `prune_mask` or
`retained_backends` folds to a constant boolean before codegen. Dead emitters, tables, and runtime
support routines are unreachable in the residual ZIR graph and never enter the object file.

### Canonical Encoding & Parity

Every `SpecializationPlan` serializes deterministically without heap allocation to a 7-word
canonical record `[retained_backends, scheduler_mode, retained_gpu_backends, retained_numerics,
flags, prune_mask, fingerprint_lo]` plus a FNV-1a-32 `canonical_fingerprint`. Both
`crates/zed-stage/src/target_spec.rs` and its pure-Zed mirror `zed/selfhost/stage/target_spec.zed`
compute bit-identical plans and fingerprints across all 4 execution tiers (`zed-kernel`, Pre-PE JIT,
Post-PE JIT, and stripped AOT ELF).

```zed
// Pure-Zed S0 specialization query (<= 92 cols)
plan = plan_for_target(host_linux_x86_64(), preset_target_mcu_cortex_m());
match plan {
  (p is SpecializationPlan) -> p.prune_mask,
  #specErr(_) -> 0,
}
```

## 3. Canonical Entry-Point Matrix & Stripped Binary Size Budgets

| Entry Point | Host | Target Profile Set | Scheduler | GPU | Linker | Stripped ELF Budget |
| --- | --- | --- | --- | --- | --- | --- |
| `zedc-full` | Native desktop | All 7 arches | Multi-core | All | Desktop + MCU + Wasm | `< 12 MB` |
| `zedc-native-self` | Native desktop | Same-arch native only | Multi-core | Host GPU | Host native only | `< 3.5 MB` |
| `zedc-cpu-only` | Native desktop | `x86_64`, `aarch64`, `riscv64` | Multi-core | None | Desktop ELF/Mach-O/PE | `< 4.5 MB` |
| `zedc-mcu-cortex-m` | Native desktop | `CortexM` (`Eabi`, `StaticNoAlloc`) | Single-core | None | Bare-metal ELF/hex | `< 1.8 MB` |
| `zedc-mcu-avr` | Native desktop | `Avr` (`Freestanding`, `I32_ONLY`) | Single-core | None | Bare-metal ELF/hex | `< 1.5 MB` |
| `zedc-mcu-rv32` | Native desktop | `Riscv32` (`Eabi`, `ArenaOnly`) | Single-core | None | Bare-metal ELF | `< 1.8 MB` |
| `zedc-wasi` | `Wasi`/`Wasm32` | `Wasm32` (`WasiP2`, `SingleCore`) | Single-core | None | Wasm module emitter | `< 2.0 MB` (`.wasm`) |

## 4. Implementation & Verification Architecture

- **Rust implementation:** `crates/zed-stage/src/target_spec.rs` (`#![forbid(unsafe_code)]`,
  `0 B` heap allocation on `plan_for_target` and `plan_for_target_set`, `>= 95.00%` unrounded
  Regions/Functions/Lines `llvm-cov`).
- **Pure-Zed selfhost mirror:** `zed/selfhost/stage/target_spec.zed` (lockstep enums, bitmasks,
  validation, specialization planner, presets, and FNV-1a-32 fingerprint).
- **Parity & Core-0 PMU suite:** `crates/zed-driver/tests/feature_target_spec_profile_pmu.rs`
  verifying `O(1)` `ExpectZero` planning, `O(n)` target-set planning, fail-closed negative controls,
  and 4-way `< 1 MB` stripped AOT ELF parity for `zed/selfhost/stage/target_spec.zed`.
