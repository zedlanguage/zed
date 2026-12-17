//! Real-hardware x86-64 microarchitecture ISA tier gating (`FUTURE_TODO.md §2.1`):
//! `BaselineSse2`, `V2Plus`, `V3Avx2`, `V3Plus`, and `V4Plus`.
//!
//! Decouples `SSSE3`/`PCLMULQDQ`/`AES` (`V2Plus`, `V3Plus`) from `SHA`, guards
//! 512-bit SIMD strictly on full `X86_V4_PLUS` (Ice Lake / Zen 4 / Zen 5, never
//! bare `AVX512F` / Skylake-X), and fails closed on unguarded higher-tier requests.

#![forbid(unsafe_code)]

use cranelift_codegen::isa::OwnedTargetIsa;
use zed_rt::active_cpu_feature_mask;
use zed_zir::{CpuTierSpec, TargetArch, ZirModule, cpu_feat};

use crate::intrinsics::isa_for_tiers;
use crate::quant_simd::QuantKernelOp;
use crate::simd::{SimdKernelPlan, SimdTailMode};
use crate::ssa_vec_backends::BackendKernelBundle;
use crate::strategy::TargetKind;
use crate::{CodegenError, OptLevel};

/// Real-hardware x86-64 microarchitecture ISA tier (`FUTURE_TODO.md §2.1`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum X86IsaTier {
    /// Universal x86-64 baseline (SSE2 only, 128-bit).
    #[default]
    BaselineSse2,
    /// Westmere+ (`v2+`: SSE2..SSE4.2 + SSSE3 + POPCNT + PCLMULQDQ + AES).
    V2Plus,
    /// Standard psABI `x86-64-v3` (AVX2 + FMA3 + BMI1/BMI2 + POPCNT + LZCNT).
    V3Avx2,
    /// Haswell+/Zen+ (`v3+`: `v3` + SSSE3 + PCLMULQDQ + AES, without SHA-NI).
    V3Plus,
    /// Ice Lake / Zen 4 / Zen 5 (`v4+`: full 512-bit AVX-512 + VBMI + VNNI + GFNI + VAES).
    V4Plus,
}

impl X86IsaTier {
    /// Required capability bitmask from [`zed_zir::cpu_feat`].
    #[inline]
    #[must_use]
    pub const fn required_mask(self) -> u64 {
        match self {
            Self::BaselineSse2 => cpu_feat::SSE2,
            Self::V2Plus => cpu_feat::X86_V2_PLUS,
            Self::V3Avx2 => cpu_feat::X86_V3,
            Self::V3Plus => cpu_feat::X86_V3_PLUS,
            Self::V4Plus => cpu_feat::X86_V4_PLUS,
        }
    }

    /// Native vector register width in bits (`128`, `256`, or `512`).
    #[inline]
    #[must_use]
    pub const fn vector_width_bits(self) -> u16 {
        match self {
            Self::BaselineSse2 | Self::V2Plus => 128,
            Self::V3Avx2 | Self::V3Plus => 256,
            Self::V4Plus => 512,
        }
    }

    /// Canonical tier slug matching [`CpuTierSpec::from_name`].
    #[inline]
    #[must_use]
    pub const fn slug(self) -> &'static str {
        match self {
            Self::BaselineSse2 => "baseline",
            Self::V2Plus => "v2+",
            Self::V3Avx2 => "v3",
            Self::V3Plus => "v3+",
            Self::V4Plus => "v4+",
        }
    }

    /// Corresponding [`TargetKind`] profile for strategy validation.
    #[inline]
    #[must_use]
    pub const fn target_kind(self) -> TargetKind {
        match self {
            Self::V4Plus => TargetKind::X86_64Avx512,
            Self::BaselineSse2 | Self::V2Plus | Self::V3Avx2 | Self::V3Plus => {
                TargetKind::X86_64Avx2
            }
        }
    }

    /// Builds a [`CpuTierSpec`] for this x86-64 tier.
    #[must_use]
    pub fn to_cpu_tier_spec(self, ct_dit_active: bool) -> CpuTierSpec {
        CpuTierSpec {
            name: self.slug().to_owned(),
            arch: TargetArch::X86_64,
            req_mask: self.required_mask(),
            vector_width_bits: self.vector_width_bits(),
            ct_dit_active,
        }
    }
}

/// `O(1)` zero-allocation classifier returning the highest safe [`X86IsaTier`]
/// supported by hardware feature mask `mask` (`FUTURE_TODO.md §2.1`).
///
/// Bare `AVX512F` (Skylake-X) without the full `X86_V4_PLUS` Ice Lake / Zen 4+
/// feature set stays at `V3Plus` / `V3Avx2` rather than emitting 512-bit SIMD.
#[inline]
#[must_use]
pub const fn active_x86_isa_tier(mask: u64) -> X86IsaTier {
    if (mask & cpu_feat::X86_V4_PLUS) == cpu_feat::X86_V4_PLUS {
        X86IsaTier::V4Plus
    } else if (mask & cpu_feat::X86_V3_PLUS) == cpu_feat::X86_V3_PLUS {
        X86IsaTier::V3Plus
    } else if (mask & cpu_feat::X86_V3) == cpu_feat::X86_V3 {
        X86IsaTier::V3Avx2
    } else if (mask & cpu_feat::X86_V2_PLUS) == cpu_feat::X86_V2_PLUS {
        X86IsaTier::V2Plus
    } else {
        X86IsaTier::BaselineSse2
    }
}

/// `O(1)` zero-allocation `const` predicate returning `true` iff `available_mask`
/// satisfies every capability bit required by `requested`.
#[inline]
#[must_use]
pub const fn isa_tier_supported(requested: X86IsaTier, available_mask: u64) -> bool {
    let req = requested.required_mask();
    matches!(requested, X86IsaTier::BaselineSse2) || (available_mask & req) == req
}

/// `O(1)` zero-allocation fail-closed ISA guard checking that `available_mask`
/// satisfies every capability bit required by `requested`.
#[inline]
pub fn validate_isa_tier_for_mask(
    requested: X86IsaTier,
    available_mask: u64,
) -> Result<(), CodegenError> {
    if isa_tier_supported(requested, available_mask) {
        Ok(())
    } else {
        Err(CodegenError::Target(format!(
            "unguarded x86-64 ISA tier `{}` requested: missing capability bits {:#x}",
            requested.slug(),
            requested.required_mask() & !available_mask
        )))
    }
}

/// `O(1)` zero-allocation ISA guard verifying that `plan` is legal under `tier`
/// and `available_mask` (`EvlPredicated` and `X86_64Avx512` require `V4Plus`).
pub fn validate_simd_isa_gate(
    plan: &SimdKernelPlan,
    tier: X86IsaTier,
    available_mask: u64,
) -> Result<(), CodegenError> {
    validate_isa_tier_for_mask(tier, available_mask)?;
    plan.validate()
        .map_err(crate::ssa_vec_backends::map_simd_err)?;
    if plan.op.tail_mode() == Some(SimdTailMode::EvlPredicated) && tier < X86IsaTier::V4Plus {
        return Err(CodegenError::Target(format!(
            "EvlPredicated SIMD tail requires x86-64-v4+, active tier is `{}`",
            tier.slug()
        )));
    }
    if plan.target == TargetKind::X86_64Avx512 && tier < X86IsaTier::V4Plus {
        return Err(CodegenError::Target(format!(
            "AVX-512 SIMD kernel `{}` requires full x86-64-v4+ tier, active tier is `{}`",
            plan.symbol,
            tier.slug()
        )));
    }
    Ok(())
}

/// `O(1)` zero-allocation `const` predicate returning `true` iff `available_mask`
/// satisfies `SSSE3` (`pshufb`) and `AVX512VNNI` requirements for `op`.
///
/// `pshufb` is gated strictly on the `SSSE3` bit (never `SSE41` as a proxy):
/// every composite x86-64 tier mask above baseline carries `SSSE3`.
#[inline]
#[must_use]
pub const fn quant_isa_gate_ok(op: QuantKernelOp, available_mask: u64) -> bool {
    if op.requires_pshufb_tbl() && (available_mask & cpu_feat::SSSE3) == 0 {
        return false;
    }
    if op.requires_hw_vnni_sdot() && (available_mask & cpu_feat::AVX512VNNI) == 0 {
        return false;
    }
    true
}

/// `O(1)` zero-allocation ISA guard verifying `SSSE3` (`pshufb`) and
/// `AVX512VNNI` requirements for a [`QuantKernelOp`] against `available_mask`.
pub fn validate_quant_isa_gate(op: QuantKernelOp, available_mask: u64) -> Result<(), CodegenError> {
    if op.requires_pshufb_tbl() && (available_mask & cpu_feat::SSSE3) == 0 {
        return Err(CodegenError::Target(
            "quant_simd PSHUFB LUT lowering requires SSSE3 capability bit".to_owned(),
        ));
    }
    if op.requires_hw_vnni_sdot() && (available_mask & cpu_feat::AVX512VNNI) == 0 {
        return Err(CodegenError::Target(
            "quant_simd hardware VNNI dot lowering requires AVX512VNNI capability bit".to_owned(),
        ));
    }
    Ok(())
}

/// Constructs an ISA-gated Cranelift [`OwnedTargetIsa`] strictly capped to
/// `requested.required_mask() & available_mask` after validating fail-closed.
pub fn build_gated_x86_isa(
    opt: OptLevel,
    is_pic: bool,
    requested: X86IsaTier,
    available_mask: u64,
) -> Result<OwnedTargetIsa, CodegenError> {
    validate_isa_tier_for_mask(requested, available_mask)?;
    let tier_spec = requested.to_cpu_tier_spec((available_mask & cpu_feat::DIT_DOIT) != 0);
    isa_for_tiers(opt, is_pic, &[tier_spec], false)
}

pub(crate) fn isa_for_module_with_backends(
    opt: OptLevel,
    is_pic: bool,
    zir: &ZirModule,
    backends: Option<&BackendKernelBundle>,
) -> Result<OwnedTargetIsa, CodegenError> {
    if let Some(b) = backends
        && let Some(tier) = b.requested_isa_tier
    {
        let avail = b
            .feature_mask_override
            .unwrap_or_else(active_cpu_feature_mask);
        return build_gated_x86_isa(opt, is_pic, tier, avail);
    }
    crate::intrinsics::isa_for_module(opt, is_pic, zir, true)
}

pub(crate) fn resolve_module_isa_tier(
    zir: &ZirModule,
    bundle: Option<&BackendKernelBundle>,
) -> Result<(X86IsaTier, u64), CodegenError> {
    let available = bundle
        .and_then(|b| b.feature_mask_override)
        .unwrap_or_else(active_cpu_feature_mask);
    let tier = if let Some(req) = bundle.and_then(|b| b.requested_isa_tier) {
        validate_isa_tier_for_mask(req, available)?;
        req
    } else if let Some(first_tier) = zir.cpu_tiers.first() {
        active_x86_isa_tier(first_tier.req_mask & available)
    } else {
        active_x86_isa_tier(available)
    };
    Ok((tier, available))
}

#[cfg(test)]
mod isa_gate_cov_tests {
    use super::*;
    use crate::simd::{SimdElem, SimdKernelOp, SimdKernelPlan, SimdTailMode};
    use crate::strategy::TargetKind;
    use zed_zir::cpu_feat;

    #[test]
    fn isa_gate_vector_widths_and_simd_tier_rejections() {
        assert_eq!(X86IsaTier::BaselineSse2.vector_width_bits(), 128);
        assert_eq!(X86IsaTier::V2Plus.vector_width_bits(), 128);
        assert_eq!(X86IsaTier::V3Avx2.vector_width_bits(), 256);
        assert_eq!(X86IsaTier::V3Plus.vector_width_bits(), 256);
        assert_eq!(X86IsaTier::V4Plus.vector_width_bits(), 512);

        let evl_plan = SimdKernelPlan::new(
            "zed_evl_cov",
            TargetKind::X86_64Avx512,
            SimdKernelOp::Axpy {
                elem: SimdElem::F32,
                tail: SimdTailMode::EvlPredicated,
            },
            false,
            true,
        )
        .expect("valid avx512 evl plan");
        let err_evl = validate_simd_isa_gate(&evl_plan, X86IsaTier::V3Avx2, cpu_feat::X86_V3)
            .expect_err("EvlPredicated under V3Avx2 must fail closed");
        assert!(format!("{err_evl}").contains("EvlPredicated"));

        let avx512_plan = SimdKernelPlan::new(
            "zed_avx512_cov",
            TargetKind::X86_64Avx512,
            SimdKernelOp::Axpy {
                elem: SimdElem::F32,
                tail: SimdTailMode::ScalarEpilogue,
            },
            false,
            true,
        )
        .expect("valid avx512 scalar tail plan");
        let err_512 = validate_simd_isa_gate(&avx512_plan, X86IsaTier::V3Avx2, cpu_feat::X86_V3)
            .expect_err("AVX-512 kernel under V3Avx2 must fail closed");
        assert!(format!("{err_512}").contains("AVX-512"));
        assert!(
            validate_simd_isa_gate(&avx512_plan, X86IsaTier::V4Plus, cpu_feat::X86_V4_PLUS).is_ok()
        );
    }
}
