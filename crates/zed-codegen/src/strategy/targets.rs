//! Exhaustive wildcard-free [`TargetProfile`] and [`TargetHooks`] capability
//! types, calibrated parallel fork-quantum policy (`tau_fork_us >= 30`), and
//! algebraic / I/O complexity-floor policy (`design/05-03`, `05-04`, `05-05`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;

use super::profiles::target_profile;
use super::spec_policy::{SpeculationPolicy, hash_speculation};

/// Calibrated minimum parallel fork-quantum threshold in microseconds
/// (`design/05-05 §3.5`: amortizes heartbeat promotion and sync by `>= 100x`).
pub const MIN_TAU_FORK_US: u32 = 30;

/// Maximum spec-admissible materialized collection size exponent (`2^48`).
pub const MAX_COLLECTION_LOG2: u8 = 48;

/// Compilation backend path targeted by a lowering plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BackendKind {
    /// Cranelift SSA JIT/AOT backend (`R1`–`R7`).
    Cranelift,
    /// MLIR dialect lowering into LLVM (`arith`, `scf`, `linalg`, `vector`, `gpu`, `llvm`).
    MlirLlvm,
    /// Structured RVSDG direct WebAssembly emitter (`WAMI`).
    Wami,
    /// Pure-Zed self-hosted SSA + linear-scan backend (`R8`–`R9`).
    PureZed,
}

impl BackendKind {
    /// Stable integer discriminant for canonical BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Cranelift => 1,
            Self::MlirLlvm => 2,
            Self::Wami => 3,
            Self::PureZed => 4,
        }
    }
}

/// Exhaustive compilation target architectures & execution environments.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TargetKind {
    /// x86-64 native CPU with AVX2 (`256`-bit SIMD, DOIT).
    X86_64Avx2,
    /// x86-64 native CPU with AVX-512 (`512`-bit EVL-predicated SIMD, VNNI, DOIT).
    X86_64Avx512,
    /// AArch64 native CPU with NEON (`128`-bit SIMD, SDOT/TBL, Arm DIT).
    Arm64Neon,
    /// AArch64 native CPU with SVE (`256`+ scalable EVL-predicated SIMD, Arm DIT).
    Arm64Sve,
    /// WebAssembly32/64 with SIMD128 (`i8x16.swizzle`, cooperative scheduler).
    WasmSimd128,
    /// Scalar WebAssembly32 without SIMD extension.
    WasmScalar,
    /// ARM Cortex-M microcontroller (FPU-less, static stack, CORDIC/Fixed).
    McuCortexM,
    /// RISC-V RV32IM microcontroller (FPU-less, `Zkt` timing, CORDIC/Fixed).
    McuRv32im,
    /// Hardware synthesis target (SystemVerilog / FIRRTL clocked SDF pipeline).
    HdlVerilog,
    /// NVIDIA CUDA GPU (PTX, warp masks, `mbarrier`, native `f64`/`fp8`).
    GpuCuda,
    /// AMD ROCm/CDNA GPU (AMDGPU, wavefront masks, CDNA3 FP8 FNUZ, native `f64`).
    GpuRocm,
    /// Apple Metal GPU (MSL, threadgroup barriers, no native `f64` or generic addrspace).
    GpuMetal,
}

/// Complete ordered list of all 12 exhaustive [`TargetKind`] variants.
pub const ALL_TARGETS: [TargetKind; 12] = [
    TargetKind::X86_64Avx2,
    TargetKind::X86_64Avx512,
    TargetKind::Arm64Neon,
    TargetKind::Arm64Sve,
    TargetKind::WasmSimd128,
    TargetKind::WasmScalar,
    TargetKind::McuCortexM,
    TargetKind::McuRv32im,
    TargetKind::HdlVerilog,
    TargetKind::GpuCuda,
    TargetKind::GpuRocm,
    TargetKind::GpuMetal,
];

impl TargetKind {
    /// Stable integer discriminant for canonical BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::X86_64Avx2 => 1,
            Self::X86_64Avx512 => 2,
            Self::Arm64Neon => 3,
            Self::Arm64Sve => 4,
            Self::WasmSimd128 => 5,
            Self::WasmScalar => 6,
            Self::McuCortexM => 7,
            Self::McuRv32im => 8,
            Self::HdlVerilog => 9,
            Self::GpuCuda => 10,
            Self::GpuRocm => 11,
            Self::GpuMetal => 12,
        }
    }
}

/// Target concurrency & runtime scheduling model.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SchedulerModel {
    /// Per-worker ~100 us heartbeat work-stealing with bounded unfolding.
    HeartbeatWorkStealing,
    /// Deterministic single-threaded cooperative execution (no OS threads).
    SerialCooperative,
    /// Asynchronous GPU `PipelineBackend` (`mbarrier` / atomic ring / threadgroup barrier).
    GpuPipelineBarrier,
    /// Statically scheduled clocked hardware SDF pipeline.
    StaticClockedPipeline,
}

impl SchedulerModel {
    /// Returns `true` when this scheduler admits parallel fork emission.
    #[inline]
    #[must_use]
    pub const fn allows_parallel_fork(self) -> bool {
        match self {
            Self::HeartbeatWorkStealing | Self::GpuPipelineBarrier => true,
            Self::SerialCooperative | Self::StaticClockedPipeline => false,
        }
    }

    /// Returns `true` when this scheduler runs multi-core host CPU threads (`HeartbeatScheduler`).
    #[inline]
    #[must_use]
    pub const fn allows_cpu_threads(self) -> bool {
        matches!(self, Self::HeartbeatWorkStealing)
    }

    /// Stable discriminant tag for BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::HeartbeatWorkStealing => 1,
            Self::SerialCooperative => 2,
            Self::GpuPipelineBarrier => 3,
            Self::StaticClockedPipeline => 4,
        }
    }
}

/// Hardware data-independent timing (DIT/DOIT/`Zkt`) mechanism for `@cryptosafe`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DitSupport {
    /// x86-64 Intel DOIT (`IA32_UARCH_MISC_CTL.DOITM`) + `select_spectre_guard`.
    IntelDoit,
    /// AArch64 `PSTATE.DIT` (`msr dit, #1`) + `csel`.
    ArmDit,
    /// RISC-V `Zkt` data-independent latency subset.
    RiscvZkt,
    /// Software branchless bitwise masking (Wasm / MCU / GPU).
    SoftwareBranchless,
    /// Fixed-latency clocked hardware datapath (`#hdl`).
    HardwareClockedIso,
}

impl DitSupport {
    /// Stable discriminant tag for BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::IntelDoit => 1,
            Self::ArmDit => 2,
            Self::RiscvZkt => 3,
            Self::SoftwareBranchless => 4,
            Self::HardwareClockedIso => 5,
        }
    }
}

/// Sub-DAG coarsening and fork-point admission policy (`design/05-05 §3.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CoarsenPolicy {
    /// Heartbeat dynamic coarsening with calibrated minimum fork quantum and unfold cap.
    HeartbeatDynamic {
        /// Calibrated minimum work quantum in microseconds (`>= 30`).
        min_fork_us: u32,
        /// Bounded unfolding factor `k` preserving `p * S_1` stack bound.
        max_unfold_k: u16,
    },
    /// GPU multi-versioned segmented flattening selecting warp/workgroup/grid kernels.
    GpuOccupancySwitch {
        /// Calibrated minimum kernel launch quantum in microseconds (`>= 30`).
        min_fork_us: u32,
        /// Hardware warp/wavefront lane count (`32` or `64`).
        warp_width: u16,
    },
    /// Strict inline sequential execution (serial cooperative / MCU targets).
    SerialInlineOnly,
    /// Statically sized SDF hardware FIFOs with fixed clock-cycle latency.
    StaticClockedSdf,
}

/// Native FP8 hardware support classification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Fp8Support {
    /// No FP8 hardware instructions.
    None,
    /// Software/verified emulation over wider carrier.
    Emulated,
    /// IEEE-style E4M3/E5M2 tensor core support (NVIDIA Hopper/Blackwell).
    E4m3E5m2,
    /// AMD CDNA3 FP8 FNUZ encoding with explicit negative-zero/NaN semantics.
    Cdna3Fnuz,
}

impl Fp8Support {
    /// Stable discriminant tag for BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::None => 0,
            Self::Emulated => 1,
            Self::E4m3E5m2 => 2,
            Self::Cdna3Fnuz => 3,
        }
    }
}

/// Explicit lowering disposition for a numeric carrier (`design/05-04 §5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LowerSupport {
    /// Direct hardware ISA lowering.
    Native,
    /// Verified emulation (e.g., Ozaki II `f64`, CORDIC/Fixed, software shift-LUT).
    VerifiedEmulation,
    /// Hard fail-closed compile-time `TargetBlocker` refusal with reason.
    TargetBlocker(&'static str),
}

/// Numeric carrier audited by [`TargetHooks`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NumericCarrier {
    /// Signed 64-bit unboxed integer.
    I64,
    /// Strict IEEE 754 binary64 floating point.
    F64,
    /// Strict IEEE 754 binary32 floating point.
    F32,
    /// Opt-in 8-bit floating point (`@approx`).
    Fp8,
    /// Signed/unsigned static fixed-point `Fixed(m, n)`.
    FixedPoint,
    /// Opt-in 4-bit quantized weight carrier `Quant(i4)`.
    QuantI4,
}

/// Exhaustive ordered list of all 6 numeric carriers audited by [`TargetHooks`].
pub const ALL_CARRIERS: [NumericCarrier; 6] = [
    NumericCarrier::I64,
    NumericCarrier::F64,
    NumericCarrier::F32,
    NumericCarrier::Fp8,
    NumericCarrier::FixedPoint,
    NumericCarrier::QuantI4,
];

/// Exhaustive wildcard-free per-carrier lowering hooks (`design/05-04 §5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TargetHooks {
    /// Lowering disposition for unboxed `i64`.
    pub i64_ops: LowerSupport,
    /// Lowering disposition for strict IEEE `f64`.
    pub f64_ops: LowerSupport,
    /// Lowering disposition for strict IEEE `f32`.
    pub f32_ops: LowerSupport,
    /// Lowering disposition for opt-in `fp8`.
    pub fp8_ops: LowerSupport,
    /// Lowering disposition for `Fixed(m, n)` integerization.
    pub fixed_point_ops: LowerSupport,
    /// Lowering disposition for `Quant(i4)` lookup/dot kernels.
    pub quant_i4_ops: LowerSupport,
}

impl TargetHooks {
    /// Exhaustive `O(1)` zero-allocation lookup for `carrier`.
    #[inline]
    #[must_use]
    pub const fn support_for(self, carrier: NumericCarrier) -> LowerSupport {
        match carrier {
            NumericCarrier::I64 => self.i64_ops,
            NumericCarrier::F64 => self.f64_ops,
            NumericCarrier::F32 => self.f32_ops,
            NumericCarrier::Fp8 => self.fp8_ops,
            NumericCarrier::FixedPoint => self.fixed_point_ops,
            NumericCarrier::QuantI4 => self.quant_i4_ops,
        }
    }
}

/// Algebraic and I/O complexity-floor policy (`design/05-03 §4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ComplexityFloorPolicy {
    /// Spec collection size bound exponent (`2^48`).
    pub max_collection_log2: u8,
    /// Respects Kerr's `Omega(n^3)` semiring floor when additive inverses are absent.
    pub semiring_kerr_cubic_floor: bool,
    /// Keeps strict IEEE 754 `matmul` at `Theta(n^3)` unless explicit `@approx` + `BilinearCert`.
    pub strict_ieee_matmul_cubic_default: bool,
    /// Prioritizes Hong-Kung `Omega(n^3 / sqrt(M))` cache/register tiling and swizzles.
    pub hong_kung_cache_tiling_primary: bool,
    /// Forbids compile-time NP-hard tensor-rank search.
    pub forbid_tensor_rank_search: bool,
    /// Forbids border-rank (`eps -> 0`) approximate degenerations.
    pub forbid_border_rank_degeneration: bool,
    /// Forbids galactic asymptotic crossovers exceeding `2^48`.
    pub forbid_galactic_crossover_above_bound: bool,
}

/// Normative complexity-floor policy enforced across all compilation targets.
pub const CANONICAL_COMPLEXITY_FLOOR: ComplexityFloorPolicy = ComplexityFloorPolicy {
    max_collection_log2: MAX_COLLECTION_LOG2,
    semiring_kerr_cubic_floor: true,
    strict_ieee_matmul_cubic_default: true,
    hong_kung_cache_tiling_primary: true,
    forbid_tensor_rank_search: true,
    forbid_border_rank_degeneration: true,
    forbid_galactic_crossover_above_bound: true,
};

/// Complete hardware capability and policy manifest for one [`TargetKind`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TargetProfile {
    /// Exhaustive target architecture identifier.
    pub kind: TargetKind,
    /// Canonical stable target name.
    pub name: &'static str,
    /// Default codegen backend for this target.
    pub primary_backend: BackendKind,
    /// Native SIMD vector register width in bits (`0` for scalar/MCU/HDL).
    pub simd_lane_bits: u16,
    /// Whether the ISA supports Effective Vector Length (EVL) lane predication.
    pub has_evl_predication: bool,
    /// Whether a hardware floating-point unit is present.
    pub has_hw_fpu: bool,
    /// Whether native IEEE `f64` hardware instructions are supported.
    pub supports_f64: bool,
    /// Whether hardware flushes subnormal floats to zero by default.
    pub flushes_subnormals: bool,
    /// Whether quantized integer dot-product ISA (`VNNI`/`SDOT`/`DP4A`) is present.
    pub has_vnni_sdot: bool,
    /// Whether SIMD byte-shuffle LUT ISA (`vpshufb`/`vtbl`/`i8x16.swizzle`) is present.
    pub has_pshufb_tbl: bool,
    /// Hardware FP8 support level.
    pub fp8_support: Fp8Support,
    /// Explicit AMD CDNA3 FP8 FNUZ semantics flag.
    pub has_cdna3_fp8_fnuz: bool,
    /// Whether a flat generic address space exists (false on Metal).
    pub has_generic_addrspace: bool,
    /// Whether exact GF(2) affine+XOR swizzle addressing lowers directly in ISA.
    pub has_hw_swizzle_addr: bool,
    /// Constant-time hardware/software timing mechanism for `@cryptosafe`.
    pub dit_support: DitSupport,
    /// Runtime scheduling and concurrency model.
    pub scheduler: SchedulerModel,
    /// Calibrated minimum parallel fork-quantum threshold in microseconds (`>= 30`).
    pub tau_fork_us: u32,
    /// Sub-DAG coarsening and fork admission policy.
    pub coarsen: CoarsenPolicy,
    /// Speculative-branch (`JoinMode::SpeculativeSelect`) admission policy (`design/05-05 §3.5(3)`).
    pub speculation: SpeculationPolicy,
    /// Algebraic and I/O complexity-floor policy.
    pub complexity_floor: ComplexityFloorPolicy,
    /// Exhaustive per-carrier lowering hooks.
    pub hooks: TargetHooks,
}

/// `O(1)` zero-allocation predicate: returns `true` iff `kind` admits parallel
/// fork emission for an estimated chunk cost of `est_us` microseconds.
#[inline]
#[must_use]
pub const fn supports_par_fork(kind: TargetKind, est_us: u32) -> bool {
    let p = target_profile(kind);
    p.scheduler.allows_parallel_fork() && est_us >= p.tau_fork_us
}

/// `O(1)` zero-allocation predicate: returns `true` iff `kind` has hardware FPU.
#[inline]
#[must_use]
pub const fn supports_fpu(kind: TargetKind) -> bool {
    target_profile(kind).has_hw_fpu
}

fn hash_coarsen(h: &mut Hasher, policy: CoarsenPolicy) {
    match policy {
        CoarsenPolicy::HeartbeatDynamic {
            min_fork_us,
            max_unfold_k,
        } => {
            h.write_tag(1);
            h.write_u32(min_fork_us);
            h.write_u32(u32::from(max_unfold_k));
        }
        CoarsenPolicy::GpuOccupancySwitch {
            min_fork_us,
            warp_width,
        } => {
            h.write_tag(2);
            h.write_u32(min_fork_us);
            h.write_u32(u32::from(warp_width));
        }
        CoarsenPolicy::SerialInlineOnly => h.write_tag(3),
        CoarsenPolicy::StaticClockedSdf => h.write_tag(4),
    }
}

fn hash_support(h: &mut Hasher, support: LowerSupport) {
    match support {
        LowerSupport::Native => h.write_tag(1),
        LowerSupport::VerifiedEmulation => h.write_tag(2),
        LowerSupport::TargetBlocker(msg) => {
            h.write_tag(3);
            h.write_str(msg);
        }
    }
}

/// Computes the deterministic canonical BLAKE3 digest across all 12 exhaustive
/// [`TargetProfile`] entries, their [`TargetHooks`], and [`CANONICAL_COMPLEXITY_FLOOR`].
#[must_use]
pub fn manifest_digest() -> [u8; 32] {
    let mut h = Hasher::with_domain("zed.codegen.target_manifest.v1");
    for kind in ALL_TARGETS {
        let p = target_profile(kind);
        h.write_u8(p.kind.tag());
        h.write_u8(p.primary_backend.tag());
        h.write_str(p.name);
        h.write_u32(u32::from(p.simd_lane_bits));
        h.write_bytes(&[
            u8::from(p.has_evl_predication),
            u8::from(p.has_hw_fpu),
            u8::from(p.supports_f64),
            u8::from(p.flushes_subnormals),
            u8::from(p.has_vnni_sdot),
            u8::from(p.has_pshufb_tbl),
            p.fp8_support.tag(),
            u8::from(p.has_cdna3_fp8_fnuz),
            u8::from(p.has_generic_addrspace),
            u8::from(p.has_hw_swizzle_addr),
            p.dit_support.tag(),
            p.scheduler.tag(),
        ]);
        h.write_u32(p.tau_fork_us);
        hash_coarsen(&mut h, p.coarsen);
        hash_speculation(&mut h, p.speculation);
        for carrier in ALL_CARRIERS {
            hash_support(&mut h, p.hooks.support_for(carrier));
        }
        h.write_bytes(&[
            p.complexity_floor.max_collection_log2,
            u8::from(p.complexity_floor.semiring_kerr_cubic_floor),
            u8::from(p.complexity_floor.strict_ieee_matmul_cubic_default),
            u8::from(p.complexity_floor.hong_kung_cache_tiling_primary),
            u8::from(p.complexity_floor.forbid_tensor_rank_search),
            u8::from(p.complexity_floor.forbid_border_rank_degeneration),
            u8::from(p.complexity_floor.forbid_galactic_crossover_above_bound),
        ]);
    }
    *h.finish().as_bytes()
}
