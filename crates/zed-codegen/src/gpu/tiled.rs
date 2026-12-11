//! Multi-block `__shared__` GPU kernel emission and toolchain compilation drivers for CUDA
//! (`nvcc -arch=sm_86`) and Vulkan GLSL 450 / SPIR-V (`glslc` + `spirv-val`)
//! (`design/05-compilation-and-runtime/04-codegen-and-targets.md §4.3`).
#![forbid(unsafe_code)]

pub use super::tiled_plan::{
    ArchLimits, GemmPlanRequest, GpuArch, OccupancyReport, TileSchedule, arch_limits,
    choose_bank_free_pad, compute_occupancy, plan_gemm_schedule, smem_col_conflicts,
};
use super::{
    compile_glsl_to_spv, cuda_compiler_path,
    ozaki::{OzakiAlphabet, OzakiSku, VerifiedOzakiCert},
    tiled_cuda::{
        push_cuda_ozaki2_crt_gemm, push_cuda_preamble, push_cuda_quant_fp8_mxfp8,
        push_cuda_quant_i4_gemm, push_cuda_tiled_gemm, push_cuda_warp_reduce,
    },
    tiled_spirv::{
        emit_spv_mxfp8_dequant, emit_spv_ozaki_residue_gemm, emit_spv_quant_fp8_gemm,
        emit_spv_quant_i4_gemm, emit_spv_tiled_gemm, emit_spv_workgroup_reduce,
    },
    validate_cuda_arch,
};
use crate::mlir::{MlirLowerError, tools::Scratch};
use std::path::Path;
use thiserror::Error;

/// Fail-closed multi-block GPU planning, quantization, Ozaki II, and emission errors.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TiledGpuError {
    /// Invalid CTA/workgroup or matrix tile dimensions.
    #[error("invalid GPU tile or workgroup shape")]
    InvalidTileShape,
    /// Shared-memory footprint exceeds hardware per-SM/workgroup limit.
    #[error("shared-memory footprint {used} B exceeds hardware limit {limit} B")]
    SmemLimitExceeded {
        /// Requested shared memory in bytes.
        used: u32,
        /// Hardware limit in bytes.
        limit: u32,
    },
    /// Per-block register footprint exceeds hardware SM register file.
    #[error("register footprint {used} exceeds SM register file {limit}")]
    RegLimitExceeded {
        /// Registers requested per block.
        used: u32,
        /// Hardware SM register file capacity.
        limit: u32,
    },
    /// Shared-memory bank conflict degree exceeds 1-way conflict-free guarantee.
    #[error("shared-memory bank conflict degree {degree} exceeds conflict-free bound")]
    BankConflict {
        /// Worst-case 32-bank conflict degree.
        degree: u32,
    },
    /// Target GPU SKU blocks the requested Ozaki II alphabet (e.g., Hopper/Ampere FP8).
    #[error("Ozaki II alphabet {alpha:?} is blocked on SKU {sku:?}")]
    UnsupportedSkuAlphabet {
        /// Target GPU SKU.
        sku: OzakiSku,
        /// Requested Ozaki II alphabet.
        alpha: OzakiAlphabet,
    },
    /// Missing or rejected `BilinearCert` verification check.
    #[error("unverified Ozaki II bilinear certificate: {0}")]
    UnverifiedOzakiCert(String),
    /// Invalid Ozaki II moduli or Garner inverse table dimensions/bounds.
    #[error("invalid Ozaki II CRT table")]
    InvalidOzakiTable,
    /// CRT moduli are not pairwise coprime.
    #[error("Ozaki II CRT moduli are not pairwise coprime")]
    NonCoprimeModuli,
    /// Garner mixed-radix inverse table failed verification.
    #[error("invalid Ozaki II Garner inverse entry")]
    InvalidGarnerInverse,
    /// Product of CRT moduli is insufficient for `2 * K_max * 2^(2 * retention_bits)`.
    #[error("Ozaki II CRT modulus product is insufficient for target dynamic range")]
    InsufficientDynamicRange,
    /// Quantization carrier policy violation (missing opt-in, `storageOnly`, or `@cryptosafe`).
    #[error("quantization policy rejected: {0}")]
    QuantPolicyRejected(&'static str),
    /// Non-finite floating-point value supplied to microscale quantization.
    #[error("non-finite floating-point sample rejected")]
    NonFiniteInput,
    /// Requested Ozaki modulus is not present in the verified CRT certificate.
    #[error("Ozaki II modulus {0} is not certified by VerifiedOzakiCert")]
    UncertifiedModulus(i32),
}

/// Multi-block tiled kernel emission parameters shared between CUDA and Vulkan GLSL 450.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TiledKernelSpec {
    /// Tile M rows (`4..=32`).
    pub tile_m: u32,
    /// Tile N columns (`4..=32`).
    pub tile_n: u32,
    /// Tile K depth (`4..=32`).
    pub tile_k: u32,
    /// Tile A row padding (`0..=8`).
    pub pad_a: u32,
    /// Tile B row padding (`0..=8`).
    pub pad_b: u32,
    /// 1D reduction workgroup/block size (`32 | 64 | 128 | 256`).
    pub block_reduce_threads: u32,
    /// Enable dynamic `atomicCAS` first-NaN provenance recording in CUDA kernels.
    pub enable_nan_origin: bool,
}

impl Default for TiledKernelSpec {
    fn default() -> Self {
        Self {
            tile_m: 16,
            tile_n: 16,
            tile_k: 16,
            pad_a: 1,
            pad_b: 1,
            block_reduce_threads: 128,
            enable_nan_origin: true,
        }
    }
}

/// Selector for multi-block Vulkan GLSL 450 compute shader emission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpirvTiledKind {
    /// Multi-block `shared`-memory tiled FP32 GEMM.
    TiledGemmF32,
    /// Multi-block quantized `i4` packed-word dequant-GEMM.
    QuantI4GemmF32,
    /// Multi-block quantized `fp8` E4M3FN packed-word dequant-GEMM.
    QuantFp8GemmF32,
    /// OCP `MXFP8` block-32 `E8M0` dequantize compute shader.
    MxFp8DequantF32,
    /// Workgroup parallel shared-memory tree reduction shader.
    WorkgroupReduceF32,
    /// Cert-gated Ozaki II CRT integer residue GEMM for prime `modulus`.
    OzakiResidueGemm {
        /// Prime CRT modulus certified in [`VerifiedOzakiCert`].
        modulus: i32,
    },
}

/// Validates [`TiledKernelSpec`] tile dimensions, padding, reduction workgroup, and SMEM cap.
pub fn validate_kernel_spec(spec: &TiledKernelSpec, arch: GpuArch) -> Result<u32, TiledGpuError> {
    let valid_reduce = matches!(spec.block_reduce_threads, 32 | 64 | 128 | 256);
    if !(4..=32).contains(&spec.tile_m)
        || !(4..=32).contains(&spec.tile_n)
        || !(4..=128).contains(&spec.tile_k)
        || spec.tile_m * spec.tile_n > 1024
        || spec.pad_a > 8
        || spec.pad_b > 8
        || !valid_reduce
    {
        return Err(TiledGpuError::InvalidTileShape);
    }
    let lim = arch_limits(arch).smem_limit_bytes;
    let smem =
        (spec.tile_m * (spec.tile_k + spec.pad_a) + spec.tile_k * (spec.tile_n + spec.pad_b)) * 4;
    if smem > lim {
        return Err(TiledGpuError::SmemLimitExceeded {
            used: smem,
            limit: lim,
        });
    }
    Ok(smem)
}

/// Emits the complete multi-block CUDA `.cu` module (tiled FP32 GEMM, quantized `i4`/`fp8`/`MXFP8`,
/// warp reduction, and `VerifiedOzakiCert`-gated INT8 CRT `fp64` matmul).
pub fn emit_cuda_tiled_bundle(
    spec: &TiledKernelSpec,
    ozaki_cert: &VerifiedOzakiCert,
) -> Result<String, TiledGpuError> {
    validate_kernel_spec(spec, GpuArch::AmpereSm86)?;
    let mut out = String::with_capacity(8192);
    push_cuda_preamble(&mut out, spec.enable_nan_origin);
    push_cuda_tiled_gemm(&mut out, spec);
    push_cuda_quant_i4_gemm(&mut out, spec);
    push_cuda_quant_fp8_mxfp8(&mut out, spec);
    push_cuda_warp_reduce(&mut out, spec);
    push_cuda_ozaki2_crt_gemm(&mut out, spec, ozaki_cert);
    Ok(out)
}

/// Emits a multi-block Vulkan GLSL 450 compute shader for `kind` (gating Ozaki II on `ozaki_cert`).
pub fn emit_spirv_tiled_shader(
    spec: &TiledKernelSpec,
    kind: SpirvTiledKind,
    ozaki_cert: Option<&VerifiedOzakiCert>,
) -> Result<String, TiledGpuError> {
    validate_kernel_spec(spec, GpuArch::Vulkan)?;
    match kind {
        SpirvTiledKind::TiledGemmF32 => Ok(emit_spv_tiled_gemm(spec)),
        SpirvTiledKind::QuantI4GemmF32 => Ok(emit_spv_quant_i4_gemm(spec)),
        SpirvTiledKind::QuantFp8GemmF32 => Ok(emit_spv_quant_fp8_gemm(spec)),
        SpirvTiledKind::MxFp8DequantF32 => Ok(emit_spv_mxfp8_dequant(spec)),
        SpirvTiledKind::WorkgroupReduceF32 => Ok(emit_spv_workgroup_reduce(spec)),
        SpirvTiledKind::OzakiResidueGemm { modulus } => {
            let cert = ozaki_cert.ok_or_else(|| {
                TiledGpuError::UnverifiedOzakiCert(
                    "SPIR-V Ozaki II shader requires a VerifiedOzakiCert".into(),
                )
            })?;
            if !cert.moduli.contains(&modulus) {
                return Err(TiledGpuError::UncertifiedModulus(modulus));
            }
            Ok(emit_spv_ozaki_residue_gemm(spec, modulus))
        }
    }
}

/// Compiles CUDA source `cu_src` with `nvcc -arch=sm_86 -O2` and atomically publishes `out_path`.
pub fn compile_cuda_tiled_executable(cu_src: &str, out_path: &Path) -> Result<(), MlirLowerError> {
    let tmp = Scratch::for_output(out_path)?;
    tmp.write("tiled.cu", cu_src)?;
    let nvcc = cuda_compiler_path();
    let arch = std::env::var("ZED_CUDA_ARCH").unwrap_or_else(|_| "sm_86".into());
    validate_cuda_arch(&arch)?;
    tmp.tool(
        nvcc,
        &[
            "-std=c++17",
            &format!("--gpu-architecture={arch}"),
            "-O2",
            "tiled.cu",
            "-o",
            "artifact",
        ],
    )?;
    tmp.publish(out_path)
}

/// Compiles GLSL 450 compute shader `glsl_src` via `glslc` + `spirv-val`, returning validated bytes.
pub fn compile_spirv_glsl_validated(
    glsl_src: &str,
    out_path: &Path,
) -> Result<Vec<u8>, MlirLowerError> {
    let tmp = Scratch::for_output(out_path)?;
    tmp.write("shader.comp", glsl_src)?;
    compile_glsl_to_spv(&tmp, "shader.comp", "artifact")?;
    let bytes = std::fs::read(tmp.0.join("artifact"))?;
    tmp.publish(out_path)?;
    Ok(bytes)
}
