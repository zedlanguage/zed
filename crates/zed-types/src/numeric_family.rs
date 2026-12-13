//! Unified full GPU/CPU floating-point (`f128`..`f4e2m1` + `e8m0`) and
//! fixed-width/sub-byte integer (`i1`..`i128`, `u1`..`u128`, `t1_58`) type
//! descriptors, `TypeArena` bridges, mixed-precision accumulator promotion,
//! explicit conversion classification, AD tangent formats, and physical-unit rules.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_domains::{Bound, FloatInterval32, Interval, infer_int_width};
use zed_num::{
    CanonF32, FloatFormat, FloatFormatSpec, IntLayoutMeta, IntSimdKind, IntWidth, OverflowMode,
    TensorCoreMma,
};

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::float_domain::FloatDomain;

/// Re-exported numeric format descriptors from `zed-num`.
pub type NumericFloatSpec = FloatFormatSpec;
/// Re-exported integer layout metadata from `zed-num`.
pub type NumericIntLayout = IntLayoutMeta;

/// Static classification of an explicit or implicit conversion between two [`FloatFormat`]s.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FloatConversionKind {
    /// Identical source and target format (`zero-cost` identity).
    Identity,
    /// Target format represents every finite value of source exactly (e.g. `f4e2m1 -> f32`, `bf16 -> f32`).
    LosslessWidening,
    /// Target format may round or overflow source values; requires explicit conversion.
    RoundingNarrowing,
    /// Target format is finite-only/OCP-MX quantized (`f6*`, `f4*`, `e8m0`); requires explicit conversion.
    SaturatingQuantize,
    /// AMD CDNA3 FNUZ format vs IEEE/OCP-MX FP8 format: silent aliasing statically forbidden.
    FnuzNonAliasing,
}

/// Typed static errors raised by the unified numeric family rules.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum NumericFamilyError {
    /// Attempted to mix AMD CDNA3 FNUZ format with IEEE/OCP-MX FP8 without explicit dequantization.
    #[error("CDNA3 FNUZ format `{lhs}` never aliases `{rhs}`; convert explicitly via `f32(...)`")]
    FnuzAliasingForbidden {
        /// Left operand format.
        lhs: FloatFormat,
        /// Right operand format.
        rhs: FloatFormat,
    },
    /// Attempted direct scalar arithmetic on a `storageOnly` carrier (`f4e2m1`, `f6*`, `e8m0`).
    #[error(
        "storage-only format `{format}` forbids direct scalar arithmetic; dequantize via `f32(...)` or use fused quantized matmul"
    )]
    StorageOnlyScalarArith {
        /// Offending storage-only format.
        format: FloatFormat,
    },
    /// Attempted mixed-precision arithmetic without explicit conversion or accumulator target.
    #[error(
        "mixed floating-point formats `{lhs}` and `{rhs}` require explicit conversion to accumulator `{suggested}`"
    )]
    MixedFormatRequiresConversion {
        /// Left operand format.
        lhs: FloatFormat,
        /// Right operand format.
        rhs: FloatFormat,
        /// Recommended explicit accumulator carrier.
        suggested: FloatFormat,
    },
}

/// Classifies a conversion `from -> to` between any two of the 15 [`FloatFormat`]s.
#[must_use]
pub const fn classify_float_conversion(from: FloatFormat, to: FloatFormat) -> FloatConversionKind {
    if (from as u8) == (to as u8) {
        return FloatConversionKind::Identity;
    }
    if is_fnuz_vs_standard_fp8_pair(from, to) {
        return FloatConversionKind::FnuzNonAliasing;
    }
    if to.is_storage_only() {
        return FloatConversionKind::SaturatingQuantize;
    }
    if is_lossless_widening(from, to) {
        return FloatConversionKind::LosslessWidening;
    }
    FloatConversionKind::RoundingNarrowing
}

const fn is_fnuz_vs_standard_fp8_pair(a: FloatFormat, b: FloatFormat) -> bool {
    matches!(
        (a, b),
        (
            FloatFormat::F8E4M3Fnuz,
            FloatFormat::F8E4M3 | FloatFormat::F8E4M3Fn
        ) | (
            FloatFormat::F8E4M3 | FloatFormat::F8E4M3Fn,
            FloatFormat::F8E4M3Fnuz
        ) | (FloatFormat::F8E5M2Fnuz, FloatFormat::F8E5M2)
            | (FloatFormat::F8E5M2, FloatFormat::F8E5M2Fnuz)
    )
}

const fn is_lossless_widening(from: FloatFormat, to: FloatFormat) -> bool {
    let s_from = from.spec();
    let s_to = to.spec();
    if s_from.sign_bits > s_to.sign_bits {
        return false;
    }
    if s_from.has_inf && !s_to.has_inf {
        return false;
    }
    if s_from.has_nan && !s_to.has_nan {
        return false;
    }
    if s_from.has_signed_zero && !s_to.has_signed_zero {
        return false;
    }
    s_to.mant_bits >= s_from.mant_bits
        && s_to.emax >= s_from.emax
        && s_to.min_pos_subnormal_exp <= s_from.min_pos_subnormal_exp
}

/// Validates and selects the mixed-precision accumulator format for fused dot/GEMM
/// combining `lhs` and `rhs` (promoting low-precision formats to `f32`/`bf16`/`f64`/`f128`).
pub const fn promote_mixed_accumulator(
    lhs: FloatFormat,
    rhs: FloatFormat,
) -> Result<FloatFormat, NumericFamilyError> {
    if is_fnuz_vs_standard_fp8_pair(lhs, rhs) {
        return Err(NumericFamilyError::FnuzAliasingForbidden { lhs, rhs });
    }
    if matches!(lhs, FloatFormat::E8M0) || matches!(rhs, FloatFormat::E8M0) {
        return Err(NumericFamilyError::StorageOnlyScalarArith {
            format: FloatFormat::E8M0,
        });
    }
    let acc_l = lhs.preferred_accumulator();
    let acc_r = rhs.preferred_accumulator();
    if matches!(acc_l, FloatFormat::F128) || matches!(acc_r, FloatFormat::F128) {
        Ok(FloatFormat::F128)
    } else if matches!(acc_l, FloatFormat::F64) || matches!(acc_r, FloatFormat::F64) {
        Ok(FloatFormat::F64)
    } else {
        Ok(FloatFormat::F32)
    }
}

/// Validates direct scalar binary arithmetic `lhs op rhs` under strict Zed rules:
/// forbids `storageOnly` scalar arithmetic, CDNA3 FNUZ aliasing, and implicit cross-format mixing.
pub const fn check_direct_float_arith(
    lhs: FloatFormat,
    rhs: FloatFormat,
) -> Result<FloatFormat, NumericFamilyError> {
    if lhs.is_storage_only() {
        return Err(NumericFamilyError::StorageOnlyScalarArith { format: lhs });
    }
    if rhs.is_storage_only() {
        return Err(NumericFamilyError::StorageOnlyScalarArith { format: rhs });
    }
    if is_fnuz_vs_standard_fp8_pair(lhs, rhs) {
        return Err(NumericFamilyError::FnuzAliasingForbidden { lhs, rhs });
    }
    if (lhs as u8) != (rhs as u8) {
        let suggested = match promote_mixed_accumulator(lhs, rhs) {
            Ok(acc) => acc,
            Err(_) => FloatFormat::F32,
        };
        return Err(NumericFamilyError::MixedFormatRequiresConversion {
            lhs,
            rhs,
            suggested,
        });
    }
    Ok(lhs)
}

/// Returns the forward/reverse AD tangent carrier for `format` (`None` for discrete `e8m0`).
#[must_use]
pub const fn ad_tangent_format(format: FloatFormat) -> Option<FloatFormat> {
    match format {
        FloatFormat::E8M0 => None,
        FloatFormat::F128 => Some(FloatFormat::F128),
        FloatFormat::F64 => Some(FloatFormat::F64),
        _ => Some(FloatFormat::F32),
    }
}

/// Returns `true` iff `format` admits physical units (`with units(...)`).
///
/// Pure-exponent shared scale carrier `e8m0` is a dimensionless power-of-two scale factor.
#[must_use]
pub const fn physical_unit_compatible(format: FloatFormat) -> bool {
    !matches!(format, FloatFormat::E8M0)
}

/// Interns any fixed-width or sub-byte [`IntWidth`] (`i1`..`i128`, `u1`..`u128`, `t1_58`)
/// directly into Zed's `int[lo..=hi]` lattice (`TypeArena`) with zero impedance mismatch.
#[must_use]
pub fn intern_int_width(arena: &mut TypeArena, width: IntWidth) -> TypeId {
    let (lo, hi) = width.bounds();
    arena.int_interval(Interval::closed(Bound::Finite(lo), Bound::Finite(hi)))
}

/// Infers the narrowest packed [`IntWidth`] enclosing a semantic integer [`TypeId`].
#[must_use]
pub fn infer_int_width_from_type(arena: &TypeArena, ty: TypeId) -> Option<IntWidth> {
    match arena.get(ty)? {
        TypeNode::Int(dom) => infer_int_width(dom),
        _ => None,
    }
}

/// Interns any of the 15 [`FloatFormat`]s into `arena` as its exact canonical carrier
/// or bounded `FloatDomain::F32` enclosure (preserving static range checking for
/// finite-only OCP MX formats like `f4e2m1` `[-6..=6]`, `f6e2m3` `[-7.5..=7.5]`,
/// `f6e3m2` `[-28..=28]`, `f8e4m3fn` `[-448..=448] | NaN`, `f8e4m3fnuz` `[-240..=240] | NaN`).
#[must_use]
pub fn intern_float_format_type(arena: &mut TypeArena, format: FloatFormat) -> TypeId {
    match format {
        FloatFormat::F128 | FloatFormat::F64 => arena.f64_ty,
        FloatFormat::F32 | FloatFormat::Tf32 | FloatFormat::F8E4M3 | FloatFormat::F8E5M2 => {
            arena.f32_ty
        }
        FloatFormat::F16 => arena.f16_ty,
        FloatFormat::Bf16 => arena.bf16_ty,
        FloatFormat::F8E4M3Fn
        | FloatFormat::F8E4M3Fnuz
        | FloatFormat::F8E5M2Fnuz
        | FloatFormat::F6E2M3
        | FloatFormat::F6E3M2
        | FloatFormat::F4E2M1 => {
            let spec = format.spec();
            let max_v = spec.max_finite_f64 as f32;
            let iv =
                FloatInterval32::closed(CanonF32::new(-max_v), CanonF32::new(max_v), spec.has_nan);
            arena.float(FloatDomain::F32(iv))
        }
        FloatFormat::E8M0 => {
            let lo = CanonF32::new(2.0_f32.powi(-127));
            let hi = CanonF32::new(f32::from_bits(0x7f00_0000)); // 2^127 exact in f32
            arena.float(FloatDomain::F32(FloatInterval32::closed(lo, hi, true)))
        }
    }
}

/// Returns the default [`OverflowMode`] for explicit casts into `format`.
#[must_use]
pub const fn default_overflow_mode(format: FloatFormat) -> OverflowMode {
    match format {
        FloatFormat::F6E2M3 | FloatFormat::F6E3M2 | FloatFormat::F4E2M1 => OverflowMode::Saturate,
        _ => OverflowMode::NonSaturate,
    }
}

/// Summary descriptor bundling layout and ABI facts for any [`IntWidth`].
#[must_use]
pub const fn int_width_abi_summary(width: IntWidth) -> (u8, bool, IntSimdKind, TensorCoreMma) {
    let l = width.layout();
    (l.bit_width, l.is_sub_byte, l.simd_kind, l.tensor_core_mma)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::is_subtype;
    use zed_num::Int;

    #[test]
    fn numeric_family_conversions_subtyping_and_guards() {
        assert_eq!(
            classify_float_conversion(FloatFormat::F4E2M1, FloatFormat::F32),
            FloatConversionKind::LosslessWidening
        );
        assert_eq!(
            classify_float_conversion(FloatFormat::Bf16, FloatFormat::F32),
            FloatConversionKind::LosslessWidening
        );
        assert_eq!(
            classify_float_conversion(FloatFormat::F32, FloatFormat::F4E2M1),
            FloatConversionKind::SaturatingQuantize
        );
        assert_eq!(
            classify_float_conversion(FloatFormat::F8E4M3Fnuz, FloatFormat::F8E4M3Fn),
            FloatConversionKind::FnuzNonAliasing
        );
        assert_eq!(
            classify_float_conversion(FloatFormat::F8E5M2Fnuz, FloatFormat::F8E5M2),
            FloatConversionKind::FnuzNonAliasing
        );
        assert_eq!(
            classify_float_conversion(FloatFormat::F64, FloatFormat::F32),
            FloatConversionKind::RoundingNarrowing
        );
        assert_eq!(
            classify_float_conversion(FloatFormat::F32, FloatFormat::F32),
            FloatConversionKind::Identity
        );
        assert_eq!(
            classify_float_conversion(FloatFormat::F8E4M3, FloatFormat::F8E4M3Fn),
            FloatConversionKind::RoundingNarrowing
        );
        assert_eq!(
            classify_float_conversion(FloatFormat::F8E4M3Fn, FloatFormat::F8E4M3Fnuz),
            FloatConversionKind::FnuzNonAliasing
        );
        assert_eq!(
            classify_float_conversion(FloatFormat::F8E4M3Fn, FloatFormat::E8M0),
            FloatConversionKind::SaturatingQuantize
        );

        assert_eq!(
            promote_mixed_accumulator(FloatFormat::F4E2M1, FloatFormat::F8E4M3Fn),
            Ok(FloatFormat::F32)
        );
        assert_eq!(
            promote_mixed_accumulator(FloatFormat::F64, FloatFormat::F32),
            Ok(FloatFormat::F64)
        );
        assert_eq!(
            promote_mixed_accumulator(FloatFormat::F128, FloatFormat::F64),
            Ok(FloatFormat::F128)
        );
        assert!(promote_mixed_accumulator(FloatFormat::F8E4M3Fnuz, FloatFormat::F8E4M3Fn).is_err());
        assert!(promote_mixed_accumulator(FloatFormat::E8M0, FloatFormat::F4E2M1).is_err());

        assert_eq!(
            check_direct_float_arith(FloatFormat::F8E4M3Fn, FloatFormat::F8E4M3Fn),
            Ok(FloatFormat::F8E4M3Fn)
        );
        assert!(check_direct_float_arith(FloatFormat::F4E2M1, FloatFormat::F4E2M1).is_err());
        assert!(check_direct_float_arith(FloatFormat::F32, FloatFormat::F4E2M1).is_err());
        assert!(check_direct_float_arith(FloatFormat::F8E4M3Fnuz, FloatFormat::F8E4M3).is_err());
        assert!(check_direct_float_arith(FloatFormat::F32, FloatFormat::Bf16).is_err());

        assert_eq!(ad_tangent_format(FloatFormat::E8M0), None);
        assert_eq!(
            ad_tangent_format(FloatFormat::F128),
            Some(FloatFormat::F128)
        );
        assert_eq!(ad_tangent_format(FloatFormat::F64), Some(FloatFormat::F64));
        assert_eq!(
            ad_tangent_format(FloatFormat::F4E2M1),
            Some(FloatFormat::F32)
        );
        assert!(!physical_unit_compatible(FloatFormat::E8M0));
        assert!(physical_unit_compatible(FloatFormat::F4E2M1));
        assert_eq!(
            default_overflow_mode(FloatFormat::F4E2M1),
            OverflowMode::Saturate
        );
        assert_eq!(
            default_overflow_mode(FloatFormat::F32),
            OverflowMode::NonSaturate
        );

        let mut arena = TypeArena::new();
        let i4_ty = intern_int_width(&mut arena, IntWidth::Signed(4));
        let i8_ty = intern_int_width(&mut arena, IntWidth::Signed(8));
        let t158_ty = intern_int_width(&mut arena, IntWidth::TernaryT158);
        assert_eq!(is_subtype(&arena, i4_ty, i8_ty), Ok(true));
        assert_eq!(is_subtype(&arena, t158_ty, i4_ty), Ok(true));
        assert_eq!(is_subtype(&arena, i8_ty, i4_ty), Ok(false));
        assert_eq!(
            infer_int_width_from_type(&arena, i4_ty),
            Some(IntWidth::Signed(4))
        );
        assert_eq!(infer_int_width_from_type(&arena, arena.f32_ty), None);
        let sev = arena.int_singleton(Int::from(7));
        let eig = arena.int_singleton(Int::from(8));
        assert_eq!(is_subtype(&arena, sev, i4_ty), Ok(true));
        assert_eq!(is_subtype(&arena, eig, i4_ty), Ok(false));

        for fmt in FloatFormat::ALL {
            let ty = intern_float_format_type(&mut arena, fmt);
            assert_ne!(ty, arena.never);
        }
        assert_eq!(
            int_width_abi_summary(IntWidth::Signed(4)),
            (4, true, IntSimdKind::NibbleLut, TensorCoreMma::ImmaInt4)
        );
    }
}
