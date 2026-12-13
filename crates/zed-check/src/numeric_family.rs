//! Frontend type-checking integration for the full GPU/CPU floating-point
//! (`f128`..`f4e2m1` + `e8m0`, alias `bf8`) and fixed-width/sub-byte integer
//! (`i1`..`i128`, `u1`..`u128`, `t1_58`) numeric family.
//!
//! Handles surface type lowering, float literal suffix parsing/rounding,
//! explicit conversion signatures, mixed-precision accumulator promotion,
//! `FPTaylor` carrier bridging, AD tangent compatibility, and physical-unit rules.

#![forbid(unsafe_code)]

use zed_domains::{FloatErrorModel, float_error_model};
use zed_num::{FloatFormat, IntWidth, encode_format_tag};
use zed_types::{
    FloatKind, NumericFamilyError, TypeArena, TypeId, ad_tangent_format, check_direct_float_arith,
    default_overflow_mode, intern_float_format_type, intern_int_width, physical_unit_compatible,
    promote_mixed_accumulator,
};

use crate::env::TypeEnv;
use crate::error_bounds::NumericCarrier;

/// Extended floating-point explicit conversion function names seeded in the prelude.
pub const EXTENDED_FLOAT_CAST_FUNCS: &[&str] = &[
    "f16",
    "bf16",
    "tf32",
    "f128",
    "f8e4m3",
    "f8e4m3fn",
    "f8e4m3fnuz",
    "f8e5m2",
    "bf8",
    "f8e5m2fnuz",
    "f6e2m3",
    "f6e3m2",
    "f4e2m1",
    "e8m0",
];

/// Lowers any fixed-width/sub-byte integer (`i1`..`i128`, `u1`..`u128`, `t1_58`)
/// or extended GPU/CPU float format (`f128`, `tf32`, `f8e4m3*`, `f8e5m2*`, `bf8`,
/// `f6*`, `f4e2m1`, `e8m0`) into its canonical [`TypeId`].
#[must_use]
pub fn lower_extended_numeric_type_name(arena: &mut TypeArena, name: &str) -> Option<TypeId> {
    if let Some(w) = IntWidth::parse(name) {
        return Some(intern_int_width(arena, w));
    }
    let fmt = FloatFormat::parse(name)?;
    Some(intern_float_format_type(arena, fmt))
}

/// Splits an extended (non-core) float literal suffix off `clean`, returning
/// `(numeric_stem, FloatFormat)` (longest suffixes tested first).
#[must_use]
pub fn split_extended_float_suffix(clean: &str) -> Option<(&str, FloatFormat)> {
    const TABLE: [(&str, FloatFormat); 12] = [
        ("f8e4m3fnuz", FloatFormat::F8E4M3Fnuz),
        ("f8e5m2fnuz", FloatFormat::F8E5M2Fnuz),
        ("f8e4m3fn", FloatFormat::F8E4M3Fn),
        ("f8e4m3", FloatFormat::F8E4M3),
        ("f8e5m2", FloatFormat::F8E5M2),
        ("f6e2m3", FloatFormat::F6E2M3),
        ("f6e3m2", FloatFormat::F6E3M2),
        ("f4e2m1", FloatFormat::F4E2M1),
        ("e8m0", FloatFormat::E8M0),
        ("f128", FloatFormat::F128),
        ("tf32", FloatFormat::Tf32),
        ("bf8", FloatFormat::F8E5M2),
    ];
    for (sfx, fmt) in TABLE {
        if let Some(stem) = clean.strip_suffix(sfx) {
            return Some((stem, fmt));
        }
    }
    None
}

/// Parses and rounds a float literal with an extended suffix (`1.5f4e2m1`, `4.0e8m0`,
/// `3.5f8e4m3fn`, `1.25tf32`, `2.0f128`, ...) returning `(rounded_f64, core_float_kind)`.
#[must_use]
pub fn parse_extended_float_lexeme(clean: &str, neg: bool) -> Option<(f64, FloatKind)> {
    let (stem, fmt) = split_extended_float_suffix(clean)?;
    let parsed: f64 = stem.parse().ok()?;
    let signed = if neg { -parsed } else { parsed };
    let rounded = fmt.round_f64(signed, default_overflow_mode(fmt));
    let kind = match fmt {
        FloatFormat::F128 => FloatKind::F64,
        _ => FloatKind::F32,
    };
    Some((rounded, kind))
}

/// Returns the packed 8-bit `CastFloatFormat` runtime tag for explicit conversion
/// function `name` (`f16`, `bf16`, `tf32`, `f128`, `f8*`, `bf8`, `f6*`, `f4*`, `e8m0`).
#[must_use]
pub fn classify_extended_float_cast(name: &str) -> Option<u8> {
    if matches!(name, "f32" | "f64") {
        return None;
    }
    let fmt = FloatFormat::parse(name)?;
    Some(encode_format_tag(fmt, default_overflow_mode(fmt)))
}

/// Seeds the prelude function signature for an extended float conversion call
/// (e.g. `f8e4m3fn(x)`, `f4e2m1(x)`, `bf16(x)`, `f16(x)`, `tf32(x)`, `f128(x)`, `e8m0(x)`).
pub(crate) fn seed_extended_float_cast_sig(
    env: &mut TypeEnv,
    name: &str,
) -> Option<(Vec<TypeId>, TypeId)> {
    if matches!(name, "f32" | "f64") {
        return None;
    }
    let fmt = FloatFormat::parse(name)?;
    let a = &mut env.arena;
    let arg_ty = a.union([a.int_ty, a.rat_ty, a.f16_ty, a.bf16_ty, a.f32_ty, a.f64_ty]);
    let ret_ty = intern_float_format_type(a, fmt);
    Some((vec![arg_ty], ret_ty))
}

/// Maps any [`FloatFormat`] to its exact `zed-check::error_bounds::NumericCarrier`.
#[must_use]
pub const fn numeric_carrier_for_format(format: FloatFormat) -> NumericCarrier {
    match format {
        FloatFormat::F16 => NumericCarrier::F16,
        FloatFormat::Bf16 => NumericCarrier::Bf16,
        FloatFormat::F32 => NumericCarrier::F32,
        FloatFormat::F64 => NumericCarrier::F64,
        other => NumericCarrier::ExtFloat(other),
    }
}

/// Returns the authoritative `FPTaylor` error model (`u`, `eps`, `eta`, `max_finite`)
/// for any of the 15 [`FloatFormat`]s.
#[must_use]
pub fn fptaylor_error_model(format: FloatFormat) -> FloatErrorModel {
    float_error_model(format)
}

/// Validates mixed-precision accumulator promotion for fused dot/GEMM operations.
///
/// When `explicit_acc` is `None`, promotes automatically to the narrowest safe
/// compute accumulator (`f32`/`f64`/`f128`). When `explicit_acc` is `Some(acc)`,
/// admits `f32`, `bf16`, `f64`, or `f128` as long as `lhs` and `rhs` do not alias
/// CDNA3 FNUZ with standard FP8.
pub const fn check_mixed_precision_promotion(
    lhs: FloatFormat,
    rhs: FloatFormat,
    explicit_acc: Option<FloatFormat>,
) -> Result<FloatFormat, NumericFamilyError> {
    let min_acc = match promote_mixed_accumulator(lhs, rhs) {
        Ok(acc) => acc,
        Err(e) => return Err(e),
    };
    let Some(acc) = explicit_acc else {
        return Ok(min_acc);
    };
    if matches!(
        acc,
        FloatFormat::Bf16 | FloatFormat::F32 | FloatFormat::F64 | FloatFormat::F128
    ) {
        Ok(acc)
    } else {
        Err(NumericFamilyError::MixedFormatRequiresConversion {
            lhs,
            rhs,
            suggested: min_acc,
        })
    }
}

/// Validates direct scalar arithmetic between `lhs` and `rhs`.
pub const fn validate_scalar_float_op(
    lhs: FloatFormat,
    rhs: FloatFormat,
) -> Result<FloatFormat, NumericFamilyError> {
    check_direct_float_arith(lhs, rhs)
}

/// Validates physical-unit compatibility (`with units(...)`) for a [`FloatFormat`].
pub const fn validate_physical_unit_format(
    format: FloatFormat,
    has_units: bool,
) -> Result<(), NumericFamilyError> {
    if has_units && !physical_unit_compatible(format) {
        return Err(NumericFamilyError::StorageOnlyScalarArith { format });
    }
    Ok(())
}

/// Returns the continuous AD tangent carrier format (`None` for scale-only `e8m0`).
#[must_use]
pub const fn check_ad_tangent_format(format: FloatFormat) -> Option<FloatFormat> {
    ad_tangent_format(format)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numeric_family_frontend_helpers_cover_all_formats_and_rules() {
        let mut arena = TypeArena::new();
        for fmt in FloatFormat::ALL {
            let ty = lower_extended_numeric_type_name(&mut arena, fmt.canonical_name());
            assert!(ty.is_some(), "{fmt}");
            let carrier = numeric_carrier_for_format(fmt);
            let model = fptaylor_error_model(fmt);
            assert_eq!(carrier.unit_roundoff(), model.unit_roundoff);
            assert_eq!(carrier.abs_floor(), model.abs_floor);
            assert_eq!(carrier.max_finite(), Some(model.max_finite));
            assert_eq!(carrier.label(), fmt.canonical_name());
        }
        assert!(lower_extended_numeric_type_name(&mut arena, "bf8").is_some());
        assert!(lower_extended_numeric_type_name(&mut arena, "t1_58").is_some());
        assert!(lower_extended_numeric_type_name(&mut arena, "i1").is_some());
        assert!(lower_extended_numeric_type_name(&mut arena, "u128").is_some());
        assert!(lower_extended_numeric_type_name(&mut arena, "i0").is_none());

        assert_eq!(
            parse_extended_float_lexeme("2.5f4e2m1", false),
            Some((2.0, FloatKind::F32))
        );
        assert_eq!(
            parse_extended_float_lexeme("4.0e8m0", false),
            Some((4.0, FloatKind::F32))
        );
        assert_eq!(
            parse_extended_float_lexeme("1.5f128", true),
            Some((-1.5, FloatKind::F64))
        );
        assert_eq!(parse_extended_float_lexeme("1.5f32", false), None);

        assert!(classify_extended_float_cast("f8e4m3fn").is_some());
        assert!(classify_extended_float_cast("bf8").is_some());
        assert!(classify_extended_float_cast("bf16").is_some());
        assert!(classify_extended_float_cast("f32").is_none());
        assert!(classify_extended_float_cast("f64").is_none());

        assert_eq!(
            check_mixed_precision_promotion(FloatFormat::F4E2M1, FloatFormat::F8E4M3Fn, None),
            Ok(FloatFormat::F32)
        );
        assert_eq!(
            check_mixed_precision_promotion(
                FloatFormat::F8E4M3Fn,
                FloatFormat::F8E4M3Fn,
                Some(FloatFormat::Bf16)
            ),
            Ok(FloatFormat::Bf16)
        );
        assert!(
            check_mixed_precision_promotion(
                FloatFormat::F4E2M1,
                FloatFormat::F4E2M1,
                Some(FloatFormat::F4E2M1)
            )
            .is_err()
        );
        assert!(
            check_mixed_precision_promotion(FloatFormat::F8E4M3Fnuz, FloatFormat::F8E4M3Fn, None)
                .is_err()
        );
        assert!(validate_scalar_float_op(FloatFormat::F4E2M1, FloatFormat::F4E2M1).is_err());
        assert_eq!(
            validate_scalar_float_op(FloatFormat::F8E4M3Fn, FloatFormat::F8E4M3Fn),
            Ok(FloatFormat::F8E4M3Fn)
        );
        assert!(validate_physical_unit_format(FloatFormat::F8E4M3Fn, true).is_ok());
        assert!(validate_physical_unit_format(FloatFormat::E8M0, true).is_err());
        assert!(validate_physical_unit_format(FloatFormat::E8M0, false).is_ok());
        assert_eq!(check_ad_tangent_format(FloatFormat::E8M0), None);
        assert_eq!(
            check_ad_tangent_format(FloatFormat::F8E4M3Fn),
            Some(FloatFormat::F32)
        );
    }
}
