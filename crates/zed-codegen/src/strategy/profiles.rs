//! Static `const` [`TargetProfile`] definitions for all 12 exhaustive
//! [`TargetKind`] variants (`0` heap allocation, wildcard-free dispatch).

#![forbid(unsafe_code)]

use super::spec_policy::{SPEC_DISABLED, SPEC_MULTICORE_CPU};
use super::targets::{
    BackendKind, CANONICAL_COMPLEXITY_FLOOR, CoarsenPolicy, DitSupport, Fp8Support, LowerSupport,
    MIN_TAU_FORK_US, SchedulerModel, TargetHooks, TargetKind, TargetProfile,
};

const CPU_HOOKS: TargetHooks = TargetHooks {
    i64_ops: LowerSupport::Native,
    f64_ops: LowerSupport::Native,
    f32_ops: LowerSupport::Native,
    fp8_ops: LowerSupport::VerifiedEmulation,
    fixed_point_ops: LowerSupport::Native,
    quant_i4_ops: LowerSupport::Native,
};

const WASM_SCALAR_HOOKS: TargetHooks = TargetHooks {
    i64_ops: LowerSupport::Native,
    f64_ops: LowerSupport::Native,
    f32_ops: LowerSupport::Native,
    fp8_ops: LowerSupport::VerifiedEmulation,
    fixed_point_ops: LowerSupport::Native,
    quant_i4_ops: LowerSupport::VerifiedEmulation,
};

const MCU_HOOKS: TargetHooks = TargetHooks {
    i64_ops: LowerSupport::Native,
    f64_ops: LowerSupport::TargetBlocker("FPU-less MCU rejects hardware f64; use Fixed(m, n)"),
    f32_ops: LowerSupport::TargetBlocker("FPU-less MCU rejects hardware f32; use Fixed(m, n)"),
    fp8_ops: LowerSupport::TargetBlocker("FPU-less MCU rejects fp8; use Fixed(m, n)"),
    fixed_point_ops: LowerSupport::Native,
    quant_i4_ops: LowerSupport::VerifiedEmulation,
};

const HDL_HOOKS: TargetHooks = TargetHooks {
    i64_ops: LowerSupport::Native,
    f64_ops: LowerSupport::TargetBlocker("HDL target rejects floating-point f64; use Fixed(m, n)"),
    f32_ops: LowerSupport::TargetBlocker("HDL target rejects floating-point f32; use Fixed(m, n)"),
    fp8_ops: LowerSupport::TargetBlocker("HDL target rejects fp8; use Fixed(m, n)"),
    fixed_point_ops: LowerSupport::Native,
    quant_i4_ops: LowerSupport::Native,
};

const GPU_FP64_HOOKS: TargetHooks = TargetHooks {
    i64_ops: LowerSupport::Native,
    f64_ops: LowerSupport::Native,
    f32_ops: LowerSupport::Native,
    fp8_ops: LowerSupport::Native,
    fixed_point_ops: LowerSupport::Native,
    quant_i4_ops: LowerSupport::Native,
};

const METAL_HOOKS: TargetHooks = TargetHooks {
    i64_ops: LowerSupport::Native,
    f64_ops: LowerSupport::VerifiedEmulation,
    f32_ops: LowerSupport::Native,
    fp8_ops: LowerSupport::VerifiedEmulation,
    fixed_point_ops: LowerSupport::Native,
    quant_i4_ops: LowerSupport::Native,
};

const PROFILE_X86_AVX2: TargetProfile = TargetProfile {
    kind: TargetKind::X86_64Avx2,
    name: "x86_64-avx2",
    primary_backend: BackendKind::Cranelift,
    simd_lane_bits: 256,
    has_evl_predication: false,
    has_hw_fpu: true,
    supports_f64: true,
    flushes_subnormals: false,
    has_vnni_sdot: false,
    has_pshufb_tbl: true,
    fp8_support: Fp8Support::Emulated,
    has_cdna3_fp8_fnuz: false,
    has_generic_addrspace: true,
    has_hw_swizzle_addr: true,
    dit_support: DitSupport::IntelDoit,
    scheduler: SchedulerModel::HeartbeatWorkStealing,
    tau_fork_us: MIN_TAU_FORK_US,
    coarsen: CoarsenPolicy::HeartbeatDynamic {
        min_fork_us: MIN_TAU_FORK_US,
        max_unfold_k: 8,
    },
    speculation: SPEC_MULTICORE_CPU,
    complexity_floor: CANONICAL_COMPLEXITY_FLOOR,
    hooks: CPU_HOOKS,
};

const PROFILE_X86_AVX512: TargetProfile = TargetProfile {
    kind: TargetKind::X86_64Avx512,
    name: "x86_64-avx512",
    primary_backend: BackendKind::MlirLlvm,
    simd_lane_bits: 512,
    has_evl_predication: true,
    has_hw_fpu: true,
    supports_f64: true,
    flushes_subnormals: false,
    has_vnni_sdot: true,
    has_pshufb_tbl: true,
    fp8_support: Fp8Support::Emulated,
    has_cdna3_fp8_fnuz: false,
    has_generic_addrspace: true,
    has_hw_swizzle_addr: true,
    dit_support: DitSupport::IntelDoit,
    scheduler: SchedulerModel::HeartbeatWorkStealing,
    tau_fork_us: MIN_TAU_FORK_US,
    coarsen: CoarsenPolicy::HeartbeatDynamic {
        min_fork_us: MIN_TAU_FORK_US,
        max_unfold_k: 8,
    },
    speculation: SPEC_MULTICORE_CPU,
    complexity_floor: CANONICAL_COMPLEXITY_FLOOR,
    hooks: CPU_HOOKS,
};

const PROFILE_ARM64_NEON: TargetProfile = TargetProfile {
    kind: TargetKind::Arm64Neon,
    name: "aarch64-neon",
    primary_backend: BackendKind::Cranelift,
    simd_lane_bits: 128,
    has_evl_predication: false,
    has_hw_fpu: true,
    supports_f64: true,
    flushes_subnormals: false,
    has_vnni_sdot: true,
    has_pshufb_tbl: true,
    fp8_support: Fp8Support::Emulated,
    has_cdna3_fp8_fnuz: false,
    has_generic_addrspace: true,
    has_hw_swizzle_addr: true,
    dit_support: DitSupport::ArmDit,
    scheduler: SchedulerModel::HeartbeatWorkStealing,
    tau_fork_us: MIN_TAU_FORK_US,
    coarsen: CoarsenPolicy::HeartbeatDynamic {
        min_fork_us: MIN_TAU_FORK_US,
        max_unfold_k: 8,
    },
    speculation: SPEC_MULTICORE_CPU,
    complexity_floor: CANONICAL_COMPLEXITY_FLOOR,
    hooks: CPU_HOOKS,
};

const PROFILE_ARM64_SVE: TargetProfile = TargetProfile {
    kind: TargetKind::Arm64Sve,
    name: "aarch64-sve",
    primary_backend: BackendKind::MlirLlvm,
    simd_lane_bits: 256,
    has_evl_predication: true,
    has_hw_fpu: true,
    supports_f64: true,
    flushes_subnormals: false,
    has_vnni_sdot: true,
    has_pshufb_tbl: true,
    fp8_support: Fp8Support::Emulated,
    has_cdna3_fp8_fnuz: false,
    has_generic_addrspace: true,
    has_hw_swizzle_addr: true,
    dit_support: DitSupport::ArmDit,
    scheduler: SchedulerModel::HeartbeatWorkStealing,
    tau_fork_us: MIN_TAU_FORK_US,
    coarsen: CoarsenPolicy::HeartbeatDynamic {
        min_fork_us: MIN_TAU_FORK_US,
        max_unfold_k: 8,
    },
    speculation: SPEC_MULTICORE_CPU,
    complexity_floor: CANONICAL_COMPLEXITY_FLOOR,
    hooks: CPU_HOOKS,
};

const PROFILE_WASM_SIMD128: TargetProfile = TargetProfile {
    kind: TargetKind::WasmSimd128,
    name: "wasm32-simd128",
    primary_backend: BackendKind::Wami,
    simd_lane_bits: 128,
    has_evl_predication: false,
    has_hw_fpu: true,
    supports_f64: true,
    flushes_subnormals: false,
    has_vnni_sdot: false,
    has_pshufb_tbl: true,
    fp8_support: Fp8Support::Emulated,
    has_cdna3_fp8_fnuz: false,
    has_generic_addrspace: true,
    has_hw_swizzle_addr: true,
    dit_support: DitSupport::SoftwareBranchless,
    scheduler: SchedulerModel::SerialCooperative,
    tau_fork_us: 60,
    coarsen: CoarsenPolicy::SerialInlineOnly,
    speculation: SPEC_DISABLED,
    complexity_floor: CANONICAL_COMPLEXITY_FLOOR,
    hooks: CPU_HOOKS,
};

const PROFILE_WASM_SCALAR: TargetProfile = TargetProfile {
    kind: TargetKind::WasmScalar,
    name: "wasm32-scalar",
    primary_backend: BackendKind::Wami,
    simd_lane_bits: 0,
    has_evl_predication: false,
    has_hw_fpu: true,
    supports_f64: true,
    flushes_subnormals: false,
    has_vnni_sdot: false,
    has_pshufb_tbl: false,
    fp8_support: Fp8Support::Emulated,
    has_cdna3_fp8_fnuz: false,
    has_generic_addrspace: true,
    has_hw_swizzle_addr: true,
    dit_support: DitSupport::SoftwareBranchless,
    scheduler: SchedulerModel::SerialCooperative,
    tau_fork_us: 60,
    coarsen: CoarsenPolicy::SerialInlineOnly,
    speculation: SPEC_DISABLED,
    complexity_floor: CANONICAL_COMPLEXITY_FLOOR,
    hooks: WASM_SCALAR_HOOKS,
};

const PROFILE_MCU_CORTEX_M: TargetProfile = TargetProfile {
    kind: TargetKind::McuCortexM,
    name: "mcu-cortex-m",
    primary_backend: BackendKind::PureZed,
    simd_lane_bits: 0,
    has_evl_predication: false,
    has_hw_fpu: false,
    supports_f64: false,
    flushes_subnormals: false,
    has_vnni_sdot: false,
    has_pshufb_tbl: false,
    fp8_support: Fp8Support::None,
    has_cdna3_fp8_fnuz: false,
    has_generic_addrspace: true,
    has_hw_swizzle_addr: true,
    dit_support: DitSupport::SoftwareBranchless,
    scheduler: SchedulerModel::SerialCooperative,
    tau_fork_us: 100,
    coarsen: CoarsenPolicy::SerialInlineOnly,
    speculation: SPEC_DISABLED,
    complexity_floor: CANONICAL_COMPLEXITY_FLOOR,
    hooks: MCU_HOOKS,
};

const PROFILE_MCU_RV32IM: TargetProfile = TargetProfile {
    kind: TargetKind::McuRv32im,
    name: "mcu-rv32im",
    primary_backend: BackendKind::PureZed,
    simd_lane_bits: 0,
    has_evl_predication: false,
    has_hw_fpu: false,
    supports_f64: false,
    flushes_subnormals: false,
    has_vnni_sdot: false,
    has_pshufb_tbl: false,
    fp8_support: Fp8Support::None,
    has_cdna3_fp8_fnuz: false,
    has_generic_addrspace: true,
    has_hw_swizzle_addr: true,
    dit_support: DitSupport::RiscvZkt,
    scheduler: SchedulerModel::SerialCooperative,
    tau_fork_us: 100,
    coarsen: CoarsenPolicy::SerialInlineOnly,
    speculation: SPEC_DISABLED,
    complexity_floor: CANONICAL_COMPLEXITY_FLOOR,
    hooks: MCU_HOOKS,
};

const PROFILE_HDL_VERILOG: TargetProfile = TargetProfile {
    kind: TargetKind::HdlVerilog,
    name: "hdl-systemverilog",
    primary_backend: BackendKind::PureZed,
    simd_lane_bits: 0,
    has_evl_predication: false,
    has_hw_fpu: false,
    supports_f64: false,
    flushes_subnormals: false,
    has_vnni_sdot: false,
    has_pshufb_tbl: false,
    fp8_support: Fp8Support::None,
    has_cdna3_fp8_fnuz: false,
    has_generic_addrspace: false,
    has_hw_swizzle_addr: true,
    dit_support: DitSupport::HardwareClockedIso,
    scheduler: SchedulerModel::StaticClockedPipeline,
    tau_fork_us: 100,
    coarsen: CoarsenPolicy::StaticClockedSdf,
    speculation: SPEC_DISABLED,
    complexity_floor: CANONICAL_COMPLEXITY_FLOOR,
    hooks: HDL_HOOKS,
};

const PROFILE_GPU_CUDA: TargetProfile = TargetProfile {
    kind: TargetKind::GpuCuda,
    name: "gpu-cuda-ptx",
    primary_backend: BackendKind::MlirLlvm,
    simd_lane_bits: 1024,
    has_evl_predication: true,
    has_hw_fpu: true,
    supports_f64: true,
    flushes_subnormals: false,
    has_vnni_sdot: true,
    has_pshufb_tbl: true,
    fp8_support: Fp8Support::E4m3E5m2,
    has_cdna3_fp8_fnuz: false,
    has_generic_addrspace: true,
    has_hw_swizzle_addr: true,
    dit_support: DitSupport::SoftwareBranchless,
    scheduler: SchedulerModel::GpuPipelineBarrier,
    tau_fork_us: 50,
    coarsen: CoarsenPolicy::GpuOccupancySwitch {
        min_fork_us: 50,
        warp_width: 32,
    },
    speculation: SPEC_DISABLED,
    complexity_floor: CANONICAL_COMPLEXITY_FLOOR,
    hooks: GPU_FP64_HOOKS,
};

const PROFILE_GPU_ROCM: TargetProfile = TargetProfile {
    kind: TargetKind::GpuRocm,
    name: "gpu-rocm-cdna",
    primary_backend: BackendKind::MlirLlvm,
    simd_lane_bits: 2048,
    has_evl_predication: true,
    has_hw_fpu: true,
    supports_f64: true,
    flushes_subnormals: false,
    has_vnni_sdot: true,
    has_pshufb_tbl: true,
    fp8_support: Fp8Support::Cdna3Fnuz,
    has_cdna3_fp8_fnuz: true,
    has_generic_addrspace: true,
    has_hw_swizzle_addr: true,
    dit_support: DitSupport::SoftwareBranchless,
    scheduler: SchedulerModel::GpuPipelineBarrier,
    tau_fork_us: 50,
    coarsen: CoarsenPolicy::GpuOccupancySwitch {
        min_fork_us: 50,
        warp_width: 64,
    },
    speculation: SPEC_DISABLED,
    complexity_floor: CANONICAL_COMPLEXITY_FLOOR,
    hooks: GPU_FP64_HOOKS,
};

const PROFILE_GPU_METAL: TargetProfile = TargetProfile {
    kind: TargetKind::GpuMetal,
    name: "gpu-metal-msl",
    primary_backend: BackendKind::MlirLlvm,
    simd_lane_bits: 1024,
    has_evl_predication: true,
    has_hw_fpu: true,
    supports_f64: false,
    flushes_subnormals: true,
    has_vnni_sdot: false,
    has_pshufb_tbl: true,
    fp8_support: Fp8Support::Emulated,
    has_cdna3_fp8_fnuz: false,
    has_generic_addrspace: false,
    has_hw_swizzle_addr: true,
    dit_support: DitSupport::SoftwareBranchless,
    scheduler: SchedulerModel::GpuPipelineBarrier,
    tau_fork_us: 50,
    coarsen: CoarsenPolicy::GpuOccupancySwitch {
        min_fork_us: 50,
        warp_width: 32,
    },
    speculation: SPEC_DISABLED,
    complexity_floor: CANONICAL_COMPLEXITY_FLOOR,
    hooks: METAL_HOOKS,
};

/// Returns the exhaustive, wildcard-free [`TargetProfile`] for `kind` in `O(1)`
/// with zero heap allocation.
#[inline]
#[must_use]
pub const fn target_profile(kind: TargetKind) -> TargetProfile {
    match kind {
        TargetKind::X86_64Avx2 => PROFILE_X86_AVX2,
        TargetKind::X86_64Avx512 => PROFILE_X86_AVX512,
        TargetKind::Arm64Neon => PROFILE_ARM64_NEON,
        TargetKind::Arm64Sve => PROFILE_ARM64_SVE,
        TargetKind::WasmSimd128 => PROFILE_WASM_SIMD128,
        TargetKind::WasmScalar => PROFILE_WASM_SCALAR,
        TargetKind::McuCortexM => PROFILE_MCU_CORTEX_M,
        TargetKind::McuRv32im => PROFILE_MCU_RV32IM,
        TargetKind::HdlVerilog => PROFILE_HDL_VERILOG,
        TargetKind::GpuCuda => PROFILE_GPU_CUDA,
        TargetKind::GpuRocm => PROFILE_GPU_ROCM,
        TargetKind::GpuMetal => PROFILE_GPU_METAL,
    }
}
