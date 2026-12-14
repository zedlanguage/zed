//! Adversarial soundness and coverage closure tests for `zed-num`
//! (`CanonF128` and the 15-format `low_float` spectrum).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_num::{
    CANON_E8M0_NAN_BITS, CANON_F8E4M3FNUZ_NAN_BITS, CANON_F8E5M2FNUZ_NAN_BITS, CanonBf16,
    CanonE8M0, CanonF4E2M1, CanonF6E2M3, CanonF6E3M2, CanonF8E4M3, CanonF8E4M3Fn, CanonF8E4M3Fnuz,
    CanonF8E5M2, CanonF8E5M2Fnuz, CanonF16, CanonF32, CanonF64, CanonF128, FloatClass, FloatFormat,
    OverflowMode, decode_format_tag, encode_format_tag,
};

#[test]
fn f128_underflow_rounding_classification_order_and_sign_ops() {
    // Sub-underflow to f64 (< 2^-1075) and f32 (< 2^-150) preserves sign.
    let exp_m1100 = ((16_383i32 - 1100) as u128) << 112;
    let tiny_pos_f64 = CanonF128::from_bits(exp_m1100);
    let tiny_neg_f64 = tiny_pos_f64.neg();
    assert_eq!(tiny_pos_f64.to_f64().to_bits(), 0.0_f64.to_bits());
    assert_eq!(tiny_neg_f64.to_f64().to_bits(), (-0.0_f64).to_bits());

    let exp_m200 = ((16_383i32 - 200) as u128) << 112;
    let tiny_pos_f32 = CanonF128::from_bits(exp_m200);
    let tiny_neg_f32 = tiny_pos_f32.neg();
    assert_eq!(tiny_pos_f32.to_f32().to_bits(), 0.0_f32.to_bits());
    assert_eq!(tiny_neg_f32.to_f32().to_bits(), (-0.0_f32).to_bits());

    // Normal f32 rounding carry (rem > half and tie-to-even with odd q).
    let one_bits = 16_383u128 << 112;
    let above_half_f32 = CanonF128::from_bits(one_bits | (1u128 << 88) | 1);
    assert_eq!(above_half_f32.to_f32(), 1.0_f32 + f32::EPSILON);
    let odd_tie_f32 = CanonF128::from_bits(one_bits | (1u128 << 89) | (1u128 << 88));
    assert_eq!(odd_tie_f32.to_f32(), 1.0_f32 + 2.0 * f32::EPSILON);

    // classify, is_finite, neg, abs, next_up/next_down on negative values, Ord/PartialOrd.
    let one = CanonF128::from_f64(1.0);
    let neg_one = CanonF128::from_f64(-1.0);
    assert_eq!(one.classify(), FloatClass::Normal);
    assert!(one.is_finite());
    assert!(!CanonF128::POS_INF.is_finite());
    assert!(!CanonF128::NAN.is_finite());
    assert_eq!(CanonF128::NAN.neg(), CanonF128::NAN);
    assert_eq!(CanonF128::NAN.abs(), CanonF128::NAN);
    assert_eq!(neg_one.abs(), one);
    assert_eq!(CanonF128::NEG_ZERO.abs(), CanonF128::POS_ZERO);
    assert_eq!(neg_one.next_up().next_down(), neg_one);
    assert_eq!(neg_one.next_down().next_up(), neg_one);

    // Exact i64::MIN roundtrip and IEEE 754 totalOrder monotonicity.
    let i64_min = CanonF128::from_i64(i64::MIN);
    assert_eq!(i64_min.to_f64(), i64::MIN as f64);
    let ordered = [
        CanonF128::NEG_INF,
        i64_min,
        neg_one,
        CanonF128::NEG_ZERO,
        CanonF128::POS_ZERO,
        one,
        CanonF128::POS_INF,
        CanonF128::NAN,
    ];
    for w in ordered.windows(2) {
        assert_eq!(w[0].cmp(&w[1]), Ordering::Less);
        assert_eq!(w[0].partial_cmp(&w[1]), Some(Ordering::Less));
    }
}

#[test]
fn low_float_fnuz_sign_ops_classify_total_order_and_tags() {
    // FNUZ unsigned zero: neg(0x00) stays 0x00 (never 0x80 NaN), neg/abs(NaN) stays NaN.
    let z4 = CanonF8E4M3Fnuz::from_bits(0x00);
    let nan4 = CanonF8E4M3Fnuz::from_bits(CANON_F8E4M3FNUZ_NAN_BITS);
    let pos4 = CanonF8E4M3Fnuz::from_f64(1.0);
    assert_eq!(z4.neg(), z4);
    assert_eq!(nan4.neg(), nan4);
    assert_eq!(nan4.abs(), nan4);
    assert_eq!(pos4.neg().abs(), pos4);
    assert_eq!(CanonF8E4M3Fnuz::from_f64(-0.0).to_bits(), 0x00);

    let z5 = CanonF8E5M2Fnuz::from_bits(0x00);
    let nan5 = CanonF8E5M2Fnuz::from_bits(CANON_F8E5M2FNUZ_NAN_BITS);
    let pos5 = CanonF8E5M2Fnuz::from_f64(2.0);
    assert_eq!(z5.neg(), z5);
    assert_eq!(nan5.neg(), nan5);
    assert_eq!(nan5.abs(), nan5);
    assert_eq!(pos5.neg().abs(), pos5);

    // E8M0 is unsigned: neg and abs are identity on both finite and NaN.
    let s = CanonE8M0::from_exponent(3).unwrap_or(CanonE8M0::from_bits(0));
    let snan = CanonE8M0::from_bits(CANON_E8M0_NAN_BITS);
    assert_eq!(s.neg(), s);
    assert_eq!(s.abs(), s);
    assert_eq!(snan.neg(), snan);
    assert_eq!(snan.abs(), snan);

    // Remaining low-float neg/abs coverage.
    assert_eq!(
        CanonF8E4M3::from_f64(1.5).neg().abs(),
        CanonF8E4M3::from_f64(1.5)
    );
    assert_eq!(
        CanonF8E4M3Fn::from_f64(1.5).neg().abs(),
        CanonF8E4M3Fn::from_f64(1.5)
    );
    assert_eq!(
        CanonF8E5M2::from_f64(1.5).neg().abs(),
        CanonF8E5M2::from_f64(1.5)
    );
    assert_eq!(
        CanonF6E2M3::from_f64(1.5).neg().abs(),
        CanonF6E2M3::from_f64(1.5)
    );
    assert_eq!(
        CanonF6E3M2::from_f64(1.5).neg().abs(),
        CanonF6E3M2::from_f64(1.5)
    );
    assert_eq!(
        CanonF4E2M1::from_f64(1.5).neg().abs(),
        CanonF4E2M1::from_f64(1.5)
    );
}

#[test]
fn low_float_classify_total_order_and_format_tags() {
    // FloatFormat::classify_bits & total_order_key across wide formats.
    assert_eq!(
        FloatFormat::F128.classify_bits(CanonF128::from_f64(1.0).to_bits()),
        FloatClass::Normal
    );
    assert_eq!(
        FloatFormat::F64.classify_bits(CanonF64::new(-0.0).to_bits() as u128),
        FloatClass::NegZero
    );
    assert_eq!(
        FloatFormat::F32.classify_bits(CanonF32::new(f32::INFINITY).to_bits() as u128),
        FloatClass::PosInf
    );
    assert_eq!(
        FloatFormat::F16.classify_bits(CanonF16::from_f64(0.0).to_bits() as u128),
        FloatClass::PosZero
    );
    assert_eq!(
        FloatFormat::Bf16.classify_bits(CanonBf16::from_f64(f64::NAN).to_bits() as u128),
        FloatClass::Nan
    );
    assert!(
        FloatFormat::F128.total_order_key(CanonF128::NEG_ZERO.to_bits())
            < FloatFormat::F128.total_order_key(CanonF128::POS_ZERO.to_bits())
    );
    assert!(
        FloatFormat::F64.total_order_key(CanonF64::new(-1.0).to_bits() as u128)
            < FloatFormat::F64.total_order_key(CanonF64::new(1.0).to_bits() as u128)
    );

    // Format tag round-trip for both NonSaturate and Saturate + invalid sentinel.
    let sat_tag = encode_format_tag(FloatFormat::F8E4M3Fn, OverflowMode::Saturate);
    assert_eq!(
        decode_format_tag(sat_tag),
        Some((FloatFormat::F8E4M3Fn, OverflowMode::Saturate))
    );
    let nonsat_tag = encode_format_tag(FloatFormat::F4E2M1, OverflowMode::NonSaturate);
    assert_eq!(
        decode_format_tag(nonsat_tag),
        Some((FloatFormat::F4E2M1, OverflowMode::NonSaturate))
    );
    assert_eq!(decode_format_tag(0x7f), None);
}
