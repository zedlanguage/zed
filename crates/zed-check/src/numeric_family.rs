//! Frontend type-checking integration for the full GPU/CPU floating-point
//! (`f128`..`f4e2m1` + `e8m0`, alias `bf8`) and fixed-width/sub-byte integer
//! (`i1`..`i128`, `u1`..`u128`, `t1_58`) numeric family.
//!
//! Handles surface type lowering, float literal suffix parsing/rounding,
//! explicit conversion signatures, mixed-precision accumulator promotion,
//! `FPTaylor` carrier bridging, AD tangent compatibility, and physical-unit rules.

#![forbid(unsafe_code)]

use zed_domains::{FloatErrorModel, float_error_model};
use zed_num::{FloatFormat, Int, IntWidth, Rat, encode_format_tag};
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
    "f8e8m0",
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
    const TABLE: [(&str, FloatFormat); 13] = [
        ("f8e4m3fnuz", FloatFormat::F8E4M3Fnuz),
        ("f8e5m2fnuz", FloatFormat::F8E5M2Fnuz),
        ("f8e4m3fn", FloatFormat::F8E4M3Fn),
        ("f8e4m3", FloatFormat::F8E4M3),
        ("f8e5m2", FloatFormat::F8E5M2),
        ("f6e2m3", FloatFormat::F6E2M3),
        ("f6e3m2", FloatFormat::F6E3M2),
        ("f4e2m1", FloatFormat::F4E2M1),
        ("f8e8m0", FloatFormat::E8M0),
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

fn pow10_int(mut exp: u32) -> Int {
    let mut base = Int::from(10u64);
    let mut acc = Int::one();
    while exp > 0 {
        if (exp & 1) != 0 {
            acc = acc.mul(&base);
        }
        exp >>= 1;
        if exp > 0 {
            base = base.mul(&base);
        }
    }
    acc
}

enum DecimalLexeme {
    Zero,
    TinyNonZero,
    Huge,
    Exact(Rat),
}

fn parse_decimal_lexeme(stem: &str, neg: bool) -> Option<DecimalLexeme> {
    let (mantissa, exp_part) = match stem.find(['e', 'E']) {
        Some(idx) => (&stem[..idx], Some(&stem[idx + 1..])),
        None => (stem, None),
    };
    let (int_part, frac_part) = match mantissa.split_once('.') {
        Some((i, f)) => (i, f),
        None => (mantissa, ""),
    };
    if (int_part.is_empty() && frac_part.is_empty())
        || !int_part.bytes().all(|b| b.is_ascii_digit())
        || !frac_part.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let exp_val: i64 = match exp_part {
        Some(e) if !e.is_empty() => e.parse::<i64>().ok()?,
        Some(_) => return None,
        None => 0,
    };

    let mut digits = String::with_capacity(int_part.len() + frac_part.len());
    digits.push_str(int_part);
    digits.push_str(frac_part);
    let trimmed = digits.trim_start_matches('0');
    if trimmed.is_empty() {
        return Some(DecimalLexeme::Zero);
    }
    let nz = trimmed.trim_end_matches('0');
    let trail = i64::try_from(trimmed.len() - nz.len()).ok()?;
    let frac_len = i64::try_from(frac_part.len()).ok()?;
    let adj_exp = exp_val.saturating_sub(frac_len).saturating_add(trail);
    let sig_digits = i64::try_from(nz.len()).ok()?;
    let mag_exp = adj_exp.saturating_add(sig_digits - 1);
    if mag_exp > 5_000 {
        return Some(DecimalLexeme::Huge);
    }
    if mag_exp < -5_000 {
        return Some(DecimalLexeme::TinyNonZero);
    }

    // Every exact binary midpoint in f64 (and narrower formats) has at most 752
    // significant decimal digits (`5^1075`). Truncating beyond 768 digits with a
    // sticky `'1'` preserves exact single-step RNE while preventing O(N^2) DoS.
    const MAX_SIG_DEC_DIGITS: usize = 768;
    let (eff_nz, mut eff_exp, has_sticky) = if nz.len() > MAX_SIG_DEC_DIGITS {
        let drop = i64::try_from(nz.len() - MAX_SIG_DEC_DIGITS).ok()?;
        (
            &nz[..MAX_SIG_DEC_DIGITS],
            adj_exp.saturating_add(drop),
            true,
        )
    } else {
        (nz, adj_exp, false)
    };
    let mut mag = Int::zero();
    let ten = Int::from(10u64);
    for b in eff_nz.bytes() {
        mag = mag.mul(&ten).add(&Int::from(u64::from(b - b'0')));
    }
    if has_sticky {
        mag = mag.mul(&ten).add(&Int::one());
        eff_exp = eff_exp.saturating_sub(1);
    }
    let signed_mag = if neg { mag.neg() } else { mag };
    let rat = if eff_exp >= 0 {
        let scale = pow10_int(eff_exp as u32);
        Rat::from_int(signed_mag.mul(&scale))
    } else {
        let scale = pow10_int((-eff_exp) as u32);
        Rat::new(signed_mag, scale).ok()?
    };
    Some(DecimalLexeme::Exact(rat))
}

/// Parses and rounds a float literal with an extended suffix (`1.5f4e2m1`, `4.0e8m0`,
/// `3.5f8e4m3fn`, `1.25tf32`, `2.0f128`, ...) in a single exact RNE step (avoiding
/// double rounding through `f64`), returning `(rounded_f64, core_float_kind)`.
#[must_use]
pub fn parse_extended_float_lexeme(clean: &str, neg: bool) -> Option<(f64, FloatKind)> {
    let (stem, fmt) = split_extended_float_suffix(clean)?;
    let overflow = default_overflow_mode(fmt);
    let rounded = match parse_decimal_lexeme(stem, neg) {
        Some(DecimalLexeme::Exact(rat)) => fmt.round_rat(&rat, overflow),
        Some(DecimalLexeme::Zero) => fmt.round_f64(if neg { -0.0 } else { 0.0 }, overflow),
        Some(DecimalLexeme::Huge) => {
            let inf = if neg {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            };
            fmt.round_f64(inf, overflow)
        }
        Some(DecimalLexeme::TinyNonZero) => {
            if fmt == FloatFormat::E8M0 {
                if neg {
                    fmt.round_f64(-1.0, overflow)
                } else {
                    fmt.decode_bits_to_f64(0)
                }
            } else {
                fmt.round_f64(if neg { -0.0 } else { 0.0 }, overflow)
            }
        }
        None => {
            let parsed: f64 = stem.parse().ok()?;
            let signed = if neg { -parsed } else { parsed };
            fmt.round_f64(signed, overflow)
        }
    };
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

    #[test]
    fn parse_extended_float_lexeme_avoids_f64_double_rounding_and_edges() {
        // 2049 + 1e-20 is strictly above the tf32 midpoint 2049.0 between 2048 and 2050.
        // Parsing through f64 collapses it to 2049.0 -> ties-to-even down to 2048.0.
        assert_eq!(
            parse_extended_float_lexeme("2049.00000000000000000001tf32", false),
            Some((2050.0, FloatKind::F32))
        );
        // E8M0: 3.0 is the midpoint between 2.0 (byte 128, even) and 4.0 (byte 129, odd).
        // 3 + 1e-20 collapses to 3.0 in f64 -> double-rounds down to 2.0; single-step must give 4.0!
        assert_eq!(
            parse_extended_float_lexeme("3.00000000000000000001e8m0", false),
            Some((4.0, FloatKind::F32))
        );
        // Trailing-zero stripping: `1000...000e-5000f4e2m1` evaluates to exact 1.0 without huge bigints.
        let mut big_zeros = String::from("1");
        big_zeros.push_str(&"0".repeat(5_000));
        big_zeros.push_str("e-5000f4e2m1");
        assert_eq!(
            parse_extended_float_lexeme(&big_zeros, false),
            Some((1.0, FloatKind::F32))
        );
        // Positive exponent exact path, zero, huge, tiny non-zero (signed + e8m0), and fallback/invalid.
        assert_eq!(
            parse_extended_float_lexeme("1e2f8e4m3fn", false),
            Some((96.0, FloatKind::F32))
        );
        assert_eq!(
            parse_extended_float_lexeme("0.0tf32", false),
            Some((0.0, FloatKind::F32))
        );
        assert_eq!(
            parse_extended_float_lexeme("0.0tf32", true).map(|(v, _)| v.to_bits()),
            Some((-0.0_f64).to_bits())
        );
        assert_eq!(
            parse_extended_float_lexeme("1e6000tf32", false),
            Some((f64::INFINITY, FloatKind::F32))
        );
        assert_eq!(
            parse_extended_float_lexeme("1e6000tf32", true),
            Some((f64::NEG_INFINITY, FloatKind::F32))
        );
        assert_eq!(
            parse_extended_float_lexeme("1e-6000tf32", false),
            Some((0.0, FloatKind::F32))
        );
        assert_eq!(
            parse_extended_float_lexeme("1e-6000tf32", true).map(|(v, _)| v.to_bits()),
            Some((-0.0_f64).to_bits())
        );
        assert_eq!(
            parse_extended_float_lexeme("1e-6000e8m0", false),
            Some((2.0_f64.powi(-127), FloatKind::F32))
        );
        assert_eq!(
            parse_extended_float_lexeme("2.0f8e8m0", false),
            Some((2.0, FloatKind::F32))
        );
        assert!(parse_extended_float_lexeme("1e-6000e8m0", true).is_some_and(|(v, _)| v.is_nan()));
        // Fallback when exponent overflows i64 + invalid lexemes.
        assert_eq!(
            parse_extended_float_lexeme("1e999999999999999999999tf32", true),
            Some((f64::NEG_INFINITY, FloatKind::F32))
        );
        assert_eq!(parse_extended_float_lexeme("tf32", false), None);
        assert_eq!(parse_extended_float_lexeme("1etf32", false), None);
        assert_eq!(parse_extended_float_lexeme("1.2.3tf32", false), None);
    }
}
