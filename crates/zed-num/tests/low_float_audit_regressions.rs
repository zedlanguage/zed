//! Audit regression tests for `zed_num::low_float`:
//! 1. `FloatFormat::encode_f64_bits` honoring `OverflowMode::Saturate` on `F128`/`F64`/`F32`/`F16`/`Bf16`.
//! 2. Single-step RNE `round_int` / `round_rat` avoiding intermediate `f64` double rounding
//!    and honoring saturation across all 15 formats (including `E8M0`, `F32`, `F64`, `F16`, `Bf16`,
//!    `F8*`, `F6*`, `F4*`, and `F128`).

#![forbid(unsafe_code)]

use zed_num::{
    CanonF128, FloatFormat, Int, OverflowMode, Rat, decode_format_tag, encode_format_tag,
    round_f64_by_format_tag, round_int_by_format_tag, round_rat_by_format_tag,
};

#[test]
fn encode_f64_bits_honors_saturate_for_standard_formats() {
    // F16: max finite is 65504.0 (0x7bff / 0xfbff)
    assert_eq!(
        FloatFormat::F16.encode_f64_bits(100_000.0, OverflowMode::Saturate),
        0x7bff
    );
    assert_eq!(
        FloatFormat::F16.encode_f64_bits(-100_000.0, OverflowMode::Saturate),
        0xfbff
    );
    assert_eq!(
        FloatFormat::F16.round_f64(100_000.0, OverflowMode::Saturate),
        65_504.0
    );
    assert!(
        FloatFormat::F16
            .round_f64(100_000.0, OverflowMode::NonSaturate)
            .is_infinite()
    );

    // Bf16: max finite is 0x7f7f / 0xff7f
    assert_eq!(
        FloatFormat::Bf16.encode_f64_bits(1e40, OverflowMode::Saturate),
        0x7f7f
    );
    assert_eq!(
        FloatFormat::Bf16.encode_f64_bits(-1e40, OverflowMode::Saturate),
        0xff7f
    );

    // F32: max finite is f32::MAX / -f32::MAX
    assert_eq!(
        FloatFormat::F32.encode_f64_bits(1e100, OverflowMode::Saturate),
        u128::from(f32::MAX.to_bits())
    );
    assert_eq!(
        FloatFormat::F32.encode_f64_bits(-1e100, OverflowMode::Saturate),
        u128::from((-f32::MAX).to_bits())
    );

    // F64 and F128: infinity saturates to MAX / MIN; NaN remains canonical NaN
    assert_eq!(
        FloatFormat::F64.encode_f64_bits(f64::INFINITY, OverflowMode::Saturate),
        u128::from(f64::MAX.to_bits())
    );
    assert_eq!(
        FloatFormat::F64.encode_f64_bits(f64::NEG_INFINITY, OverflowMode::Saturate),
        u128::from((-f64::MAX).to_bits())
    );
    assert_eq!(
        FloatFormat::F128.encode_f64_bits(f64::INFINITY, OverflowMode::Saturate),
        CanonF128::MAX.to_bits()
    );
    assert_eq!(
        FloatFormat::F128.encode_f64_bits(f64::NEG_INFINITY, OverflowMode::Saturate),
        CanonF128::MIN.to_bits()
    );
    for fmt in [
        FloatFormat::F128,
        FloatFormat::F64,
        FloatFormat::F32,
        FloatFormat::F16,
        FloatFormat::Bf16,
    ] {
        assert_eq!(
            fmt.encode_f64_bits(f64::NAN, OverflowMode::Saturate),
            fmt.spec().canon_nan_bits
        );
    }
}

#[test]
fn round_int_and_rat_avoid_f64_double_rounding() {
    // Int: 2^60 + 2^52 + 1 is strictly above the Bf16 midpoint 2^60 + 2^52.
    // Double rounding through f64 drops +1 and ties-to-even down to 2^60.
    // Single-step RNE must round up to 2^60 + 2^53.
    let n = Int::from((1u128 << 60) + (1u128 << 52) + 1);
    let tag_bf16 = encode_format_tag(FloatFormat::Bf16, OverflowMode::NonSaturate);
    let expected_bf16 = ((1u64 << 60) + (1u64 << 53)) as f64;
    assert_eq!(round_int_by_format_tag(&n, tag_bf16), Some(expected_bf16));

    // Rat: 2049 + 1/2^100 is strictly above the F16 midpoint 2049.0 between 2048 and 2050.
    // Double rounding through f64 collapses it to 2049.0 and ties-to-even down to 2048.0.
    let den = Int::from(1u128 << 100);
    let num = Int::from(2049u64).mul(&den).add(&Int::one());
    let rat = Rat::new(num, den).unwrap_or_default();
    let tag_f16 = encode_format_tag(FloatFormat::F16, OverflowMode::NonSaturate);
    assert_eq!(round_rat_by_format_tag(&rat, tag_f16), Some(2050.0));

    // F32 saturation on large positive & negative Int (previously ignored OverflowMode::Saturate).
    let huge = Int::from(1u128 << 127).mul(&Int::from(1u128 << 100));
    let tag_f32_sat = encode_format_tag(FloatFormat::F32, OverflowMode::Saturate);
    assert_eq!(
        round_int_by_format_tag(&huge, tag_f32_sat),
        Some(f64::from(f32::MAX))
    );
    assert_eq!(
        round_int_by_format_tag(&huge.neg(), tag_f32_sat),
        Some(f64::from(-f32::MAX))
    );

    // E8M0 single-step rounding: 3.0 is the midpoint between 2.0 (byte 128, even) and 4.0 (byte 129, odd).
    // Double rounding through f64 collapses 3 + 2^-100 to 3.0 -> ties-to-even down to 2.0.
    // Exact single-step RNE must round up to 4.0!
    let den2 = Int::from(1u128 << 100);
    let num2 = Int::from(3u64).mul(&den2).add(&Int::one());
    let rat_above_3 = Rat::new(num2, den2).unwrap_or_default();
    let tag_e8m0 = encode_format_tag(FloatFormat::E8M0, OverflowMode::NonSaturate);
    assert_eq!(round_rat_by_format_tag(&rat_above_3, tag_e8m0), Some(4.0));
    // Exact 3.0 ties to even (byte 128 -> 2.0), exact 1.5 ties to even (byte 128 -> 2.0).
    assert_eq!(
        FloatFormat::E8M0.round_int(&Int::from(3), OverflowMode::NonSaturate),
        2.0
    );
    let three_halves = Rat::new(Int::from(3), Int::from(2)).unwrap_or_default();
    assert_eq!(
        FloatFormat::E8M0.round_rat(&three_halves, OverflowMode::NonSaturate),
        2.0
    );
}

#[test]
fn ratio_encode_covers_e8m0_subnormals_carries_and_all_overflow_policies() {
    // E8M0 zero, negative, underflow, and overflow paths.
    assert!(
        FloatFormat::E8M0
            .round_int(&Int::zero(), OverflowMode::NonSaturate)
            .is_nan()
    );
    assert_eq!(
        FloatFormat::E8M0.round_int(&Int::zero(), OverflowMode::Saturate),
        2.0_f64.powi(-127)
    );
    assert!(
        FloatFormat::E8M0
            .round_int(&Int::from(-2), OverflowMode::Saturate)
            .is_nan()
    );
    let tiny_200 = Rat::new(Int::one(), Int::pow2(200)).unwrap_or_default();
    let tiny_128 = Rat::new(Int::one(), Int::pow2(128)).unwrap_or_default();
    assert_eq!(
        FloatFormat::E8M0.round_rat(&tiny_200, OverflowMode::NonSaturate),
        2.0_f64.powi(-127)
    );
    assert_eq!(
        FloatFormat::E8M0.round_rat(&tiny_128, OverflowMode::NonSaturate),
        2.0_f64.powi(-127)
    );
    let three_sevenths = Rat::new(Int::from(3), Int::from(7)).unwrap_or_default();
    assert_eq!(
        FloatFormat::E8M0.round_rat(&three_sevenths, OverflowMode::NonSaturate),
        0.5
    );
    let pow2_128 = Int::pow2(128);
    let pow2_200 = Int::pow2(200);
    assert!(
        FloatFormat::E8M0
            .round_int(&pow2_128, OverflowMode::NonSaturate)
            .is_nan()
    );
    assert_eq!(
        FloatFormat::E8M0.round_int(&pow2_128, OverflowMode::Saturate),
        2.0_f64.powi(127)
    );
    assert!(
        FloatFormat::E8M0
            .round_int(&pow2_200, OverflowMode::NonSaturate)
            .is_nan()
    );
    assert_eq!(
        FloatFormat::E8M0.round_int(&pow2_200, OverflowMode::Saturate),
        2.0_f64.powi(127)
    );

    // F128 direct round_int / round_rat delegation.
    assert_eq!(
        FloatFormat::F128.round_int(&Int::from(-42), OverflowMode::NonSaturate),
        -42.0
    );
    let half = Rat::new(Int::one(), Int::from(2)).unwrap_or_default();
    assert_eq!(
        FloatFormat::F128.round_rat(&half, OverflowMode::NonSaturate),
        0.5
    );

    // Zero, FNUZ unsigned zero, signed negative underflow, and diff/e underflow boundaries.
    assert_eq!(
        FloatFormat::F8E4M3Fn
            .round_int(&Int::zero(), OverflowMode::NonSaturate)
            .to_bits(),
        0.0_f64.to_bits()
    );
    let neg_tiny = Rat::new(Int::from(-1), Int::pow2(100)).unwrap_or_default();
    assert_eq!(
        FloatFormat::F8E4M3Fn
            .round_rat(&neg_tiny, OverflowMode::NonSaturate)
            .to_bits(),
        (-0.0_f64).to_bits()
    );
    assert_eq!(
        FloatFormat::F8E4M3Fnuz
            .round_rat(&neg_tiny, OverflowMode::NonSaturate)
            .to_bits(),
        0.0_f64.to_bits()
    );
    // F8E4M3: emin = -6, prec = 4, emin - prec = -10.
    // 3 / (7 * 2^9) has diff = -10 and e = -11 < emin - prec -> zero.
    let just_below_emin_prec =
        Rat::new(Int::from(3), Int::from(7).mul(&Int::pow2(9))).unwrap_or_default();
    assert_eq!(
        FloatFormat::F8E4M3.round_rat(&just_below_emin_prec, OverflowMode::NonSaturate),
        0.0
    );
    // Exact half of F8E4M3 min subnormal (2^-10) -> rounds to even 0 (subnormal sig == 0).
    let half_min_sub = Rat::new(Int::one(), Int::pow2(10)).unwrap_or_default();
    assert_eq!(
        FloatFormat::F8E4M3.round_rat(&half_min_sub, OverflowMode::NonSaturate),
        0.0
    );
    // Subnormal carrying into min normal (2^-6 - 2^-11 = 31 / 2^11 for F8E4M3).
    let sub_to_norm = Rat::new(Int::from(31), Int::pow2(11)).unwrap_or_default();
    assert_eq!(
        FloatFormat::F8E4M3.round_rat(&sub_to_norm, OverflowMode::NonSaturate),
        2.0_f64.powi(-6)
    );
    // Normal subnormal value (3 * 2^-9).
    let sub_val = Rat::new(Int::from(3), Int::pow2(9)).unwrap_or_default();
    assert_eq!(
        FloatFormat::F8E4M3.round_rat(&sub_val, OverflowMode::NonSaturate),
        3.0 * 2.0_f64.powi(-9)
    );
    // Normal carry across exponent boundary: 15/8 = 1.875 in F4E2M1 rounds up to 2.0.
    let norm_carry = Rat::new(Int::from(15), Int::from(8)).unwrap_or_default();
    assert_eq!(
        FloatFormat::F4E2M1.round_rat(&norm_carry, OverflowMode::NonSaturate),
        2.0
    );

    // Overflow branches: diff > emax + 1, e > emax (diff == emax + 1), and max_m overflow.
    // F8E4M3Fn: emax = 8, max = 448 (e=15, m=6).
    let e_gt_emax = Int::from(512); // diff = 9 == emax + 1, e = 9 > 8
    assert!(
        FloatFormat::F8E4M3Fn
            .round_int(&e_gt_emax, OverflowMode::NonSaturate)
            .is_nan()
    );
    assert_eq!(
        FloatFormat::F8E4M3Fn.round_int(&e_gt_emax, OverflowMode::Saturate),
        448.0
    );
    let max_m_ovf = Int::from(465); // e = 8, rounds to (15, 7) > max_m (6)
    assert!(
        FloatFormat::F8E4M3Fn
            .round_int(&max_m_ovf, OverflowMode::NonSaturate)
            .is_nan()
    );
    // Finite-only (!has_inf && !has_nan) F4E2M1 clamps even in NonSaturate.
    assert_eq!(
        FloatFormat::F4E2M1.round_int(&Int::from(1000), OverflowMode::NonSaturate),
        6.0
    );
    // Standard IEEE F64 & F32 NonSaturate overflow to ±Inf and Saturate to ±MAX.
    let giant = Int::pow2(2000);
    assert_eq!(
        FloatFormat::F64.round_int(&giant, OverflowMode::NonSaturate),
        f64::INFINITY
    );
    assert_eq!(
        FloatFormat::F64.round_int(&giant.neg(), OverflowMode::NonSaturate),
        f64::NEG_INFINITY
    );
    assert_eq!(
        FloatFormat::F64.round_int(&giant, OverflowMode::Saturate),
        f64::MAX
    );
    assert_eq!(
        FloatFormat::F64.round_int(&giant.neg(), OverflowMode::Saturate),
        -f64::MAX
    );
    assert_eq!(
        FloatFormat::F32.round_int(&giant, OverflowMode::NonSaturate),
        f64::INFINITY
    );
    assert_eq!(
        FloatFormat::F32.round_int(&giant.neg(), OverflowMode::NonSaturate),
        f64::NEG_INFINITY
    );

    // Format tag decode / round_f64_by_format_tag (valid + invalid tag).
    assert_eq!(decode_format_tag(0x7f), None);
    let f16_sat_tag = encode_format_tag(FloatFormat::F16, OverflowMode::Saturate);
    assert_eq!(
        round_f64_by_format_tag(100_000.0, f16_sat_tag),
        Some(65_504.0)
    );
    assert_eq!(round_f64_by_format_tag(1.0, 0x7f), None);
}
