//! Tier-aware auto-vectorization and wrapper unroll/tiling planner over
//! per-tier specialized RVSDGs (`R9-04b/target-intrinsics-rust`,
//! `design/05-04 §5b.5`).

#![forbid(unsafe_code)]

use zed_verify::TraceOrderCert;
use zed_zir::{CpuTierSpec, IntrinsicId, TargetArch, ZirModule, cpu_feat};

use crate::slp_vec::{SlpConfig, SlpModulePlan, plan_strict_ieee_slp};
use crate::vectorize::{
    LoopVecPlan, SimdElemKind, SimdIsaKind, SimdTargetSpec, SlpPackPlan, VecError,
    plan_module_loop_vectorization, plan_module_slp_packs,
};

/// Per-tier auto-vectorization, unroll, and tiling strategy computed over a
/// specialized tier RVSDG after `target::has_intrinsic` static pruning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TierVectorPlan {
    /// Canonical tier name (`"baseline"`, `"v3"`, `"v4"`, `"crypto"`, ...).
    pub tier_name: String,
    /// Selected SIMD target ISA profile.
    pub target_spec: SimdTargetSpec,
    /// Recommended byte-scan / SIMD tile stride in bytes (`8`, `16`, `32`, `64`).
    pub tile_bytes: u16,
    /// Recommended pipeline unroll factor for crypto/FMA wrapper loops (`1`, `2`, `4`, `8`).
    pub unroll_factor: u8,
    /// Active canonical intrinsics supported natively on this tier.
    pub active_intrinsics: Vec<IntrinsicId>,
    /// Per-tier loop vectorization plan (`None` on scalar-only targets).
    pub loop_plan: Option<LoopVecPlan>,
    /// Per-tier legacy SLP isomorphic pack plan (`None` on scalar-only targets).
    pub slp_plan: Option<SlpPackPlan>,
    /// Per-tier strict-IEEE horizontal SLP plan (`None` on scalar-only or disallowed targets).
    pub strict_slp_plan: Option<SlpModulePlan>,
}

/// Builds a strict-IEEE [`SlpConfig`] for `tier` with explicit global `@cryptosafe` flag.
#[must_use]
pub fn slp_config_for_tier(tier: &CpuTierSpec, is_cryptosafe: bool) -> SlpConfig {
    let mut target = simd_target_for_tier(tier);
    target.is_cryptosafe_target = is_cryptosafe;
    SlpConfig::for_target(target)
}

/// Maps a [`CpuTierSpec`] to the exact [`SimdTargetSpec`] used by `zed-opt`.
///
/// x86-64 512-bit EVL auto-vectorization is selected **only** for the full
/// `X86_V4_PLUS` (`v4+`) mask; bare Skylake-X `AVX512F` (`v4`) stays on the
/// 256-bit AVX2 profile to avoid 512-bit frequency downclocking.
#[must_use]
pub const fn simd_target_for_tier(tier: &CpuTierSpec) -> SimdTargetSpec {
    match tier.arch {
        TargetArch::X86_64 => {
            if (tier.req_mask & cpu_feat::X86_V4_PLUS) == cpu_feat::X86_V4_PLUS {
                SimdTargetSpec::avx512_evl()
            } else if (tier.req_mask & cpu_feat::AVX2) != 0 {
                SimdTargetSpec::avx2()
            } else {
                // Baseline x86-64 (SSE2) shares the 128-bit f64-capable vector width class
                // (`vector_bits = 128`, 16 registers, no EVL predication) with `Neon128`.
                SimdTargetSpec {
                    isa: SimdIsaKind::Neon128,
                    vector_bits: 128,
                    has_evl_predication: false,
                    vector_regs: 16,
                    supports_f64: true,
                    is_cryptosafe_target: false,
                }
            }
        }
        TargetArch::Aarch64 => {
            if (tier.req_mask & cpu_feat::ARM_SVE2) != 0 {
                SimdTargetSpec::sve_evl()
            } else {
                SimdTargetSpec::neon()
            }
        }
        TargetArch::ArmSoftfp => {
            if (tier.req_mask & cpu_feat::NEON) != 0 {
                SimdTargetSpec::neon()
            } else {
                SimdTargetSpec::scalar_only()
            }
        }
        TargetArch::Wasm32 => {
            if (tier.req_mask & cpu_feat::WASM_SIMD128) != 0 {
                SimdTargetSpec::wasm_simd128()
            } else {
                SimdTargetSpec::scalar_only()
            }
        }
        TargetArch::Riscv64 => SimdTargetSpec::scalar_only(),
    }
}

/// Computes the optimal wrapper tile width (bytes) and pipeline unroll factor
/// for `tier` based on its active intrinsics and SIMD width (`design/05-04 §5b.5`).
#[must_use]
pub const fn tier_wrapper_tile_and_unroll(tier: &CpuTierSpec) -> (u16, u8) {
    let tile_bytes = if tier.vector_width_bits >= 512 {
        64
    } else if tier.vector_width_bits >= 256 {
        32
    } else if tier.vector_width_bits >= 128 {
        16
    } else {
        8
    };
    let has_aes_clmul = tier.supports_intrinsic(IntrinsicId::CryptoAesEncRound)
        && tier.supports_intrinsic(IntrinsicId::CryptoClmul);
    let has_fma = tier.supports_intrinsic(IntrinsicId::MathFma);
    let unroll = if has_aes_clmul {
        8
    } else if has_fma && tier.vector_width_bits >= 256 {
        4
    } else if tier.vector_width_bits >= 128 {
        2
    } else {
        1
    };
    (tile_bytes, unroll)
}

/// Plans loop auto-vectorization, SLP packing, tile stride, and pipeline unrolling
/// for `module` under a single active [`CpuTierSpec`].
pub fn plan_tier_vectorization(
    module: &ZirModule,
    tier: &CpuTierSpec,
    cert: Option<&TraceOrderCert>,
    elem: SimdElemKind,
    is_cryptosafe: bool,
) -> Result<TierVectorPlan, VecError> {
    let eff_crypto = is_cryptosafe || !module.cryptosafe_funcs.is_empty();
    let mut target_spec = simd_target_for_tier(tier);
    target_spec.is_cryptosafe_target = eff_crypto;
    let (tile_bytes, unroll_factor) = tier_wrapper_tile_and_unroll(tier);
    let active_intrinsics: Vec<IntrinsicId> = IntrinsicId::ALL
        .iter()
        .copied()
        .filter(|&id| {
            tier.supports_intrinsic(id)
                && (!eff_crypto || (id.signature().const_time_safe && tier.ct_dit_active))
        })
        .collect();
    let allow_simd =
        target_spec.isa != SimdIsaKind::ScalarOnly && (!eff_crypto || tier.ct_dit_active);
    let (loop_plan, slp_plan, strict_slp_plan) = if !allow_simd {
        (None, None, None)
    } else {
        let strict_cfg = slp_config_for_tier(tier, is_cryptosafe);
        (
            Some(plan_module_loop_vectorization(
                module,
                cert,
                target_spec,
                elem,
                eff_crypto,
            )?),
            Some(plan_module_slp_packs(module, target_spec, eff_crypto)?),
            Some(plan_strict_ieee_slp(module, &strict_cfg)?),
        )
    };
    Ok(TierVectorPlan {
        tier_name: tier.name.clone(),
        target_spec,
        tile_bytes,
        unroll_factor,
        active_intrinsics,
        loop_plan,
        slp_plan,
        strict_slp_plan,
    })
}

/// Plans independent per-tier vectorization for every tier recorded in
/// [`ZirModule::cpu_tiers`] (or the host baseline tier when `cpu_tiers` is empty).
pub fn plan_multi_tier_vectorization(
    module: &ZirModule,
    cert: Option<&TraceOrderCert>,
    elem: SimdElemKind,
    is_cryptosafe: bool,
) -> Result<Vec<TierVectorPlan>, VecError> {
    if module.cpu_tiers.is_empty() {
        let base = CpuTierSpec::baseline(TargetArch::host());
        return Ok(vec![plan_tier_vectorization(
            module,
            &base,
            cert,
            elem,
            is_cryptosafe,
        )?]);
    }
    let mut plans = Vec::with_capacity(module.cpu_tiers.len());
    for tier in &module.cpu_tiers {
        plans.push(plan_tier_vectorization(
            module,
            tier,
            cert,
            elem,
            is_cryptosafe,
        )?);
    }
    Ok(plans)
}
