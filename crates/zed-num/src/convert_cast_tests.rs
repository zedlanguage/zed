use super::*;

#[test]
fn f64_to_int_trunc_covers_exact_large_subnormal_and_non_finite() {
    assert_eq!(f64_to_int_trunc(0.0), Some(Int::zero()));
    assert_eq!(f64_to_int_trunc(-0.0), Some(Int::zero()));
    assert_eq!(f64_to_int_trunc(0.999_999), Some(Int::zero()));
    assert_eq!(f64_to_int_trunc(-0.999_999), Some(Int::zero()));
    assert_eq!(f64_to_int_trunc(f64::MIN_POSITIVE), Some(Int::zero()));
    assert_eq!(f64_to_int_trunc(42.9), Some(Int::from(42)));
    assert_eq!(f64_to_int_trunc(-42.9), Some(Int::from(-42)));
    assert_eq!(f64_to_int_trunc(f64::NAN), None);
    assert_eq!(f64_to_int_trunc(f64::INFINITY), None);
    assert_eq!(f64_to_int_trunc(f64::NEG_INFINITY), None);
    // Exact 2^70 (BigInt territory).
    let pow70 = Int::from_bigint(BigInt::from(1u8) << 70usize);
    assert_eq!(f64_to_int_trunc(2.0_f64.powi(70)), Some(pow70.clone()));
    assert_eq!(f64_to_int_trunc(-2.0_f64.powi(70)), Some(pow70.neg()));
}

#[test]
fn int_to_float_round_covers_small_bigint_ties_and_overflow() {
    assert_eq!(int_to_f64_round(&Int::from(-123)), -123.0);
    assert_eq!(int_to_f32_round(&Int::from(-123)), -123.0_f32);
    // Exact BigInt tie-to-even at 2^64 + 2^10 (halfway between 2^64 and 2^64 + 2^11).
    let base64 = BigInt::from(1u128 << 64);
    let half = BigInt::from(1u64 << 10);
    assert_eq!(
        int_to_f64_round(&Int::from_bigint(&base64 + &half)),
        (1u128 << 64) as f64
    );
    assert_eq!(
        int_to_f64_round(&Int::from_bigint(&base64 + &half + 1)),
        ((1u128 << 64) + (1u128 << 11)) as f64
    );
    // Carry into next exponent and overflow to +/-Inf.
    let near_max_f64 = BigInt::from((1u64 << 53) - 1) << (1023 - 52);
    assert_eq!(int_to_f64_round(&Int::from_bigint(near_max_f64)), f64::MAX);
    let overflow_f64 = (BigInt::from(1u8) << 1024usize) - BigInt::from(1u8);
    assert_eq!(
        int_to_f64_round(&Int::from_bigint(overflow_f64.clone())),
        f64::INFINITY
    );
    assert_eq!(
        int_to_f64_round(&Int::from_bigint(-overflow_f64)),
        f64::NEG_INFINITY
    );
    let overflow_f32 = BigInt::from(1u8) << 130usize;
    assert_eq!(
        int_to_f32_round(&Int::from_bigint(overflow_f32)),
        f32::INFINITY
    );
    // BigInt exact single-rounded f32 (2^70 + 2^46 + 1 rounds up to 2^70 + 2^47).
    let b70 = (BigInt::from(1u8) << 70usize) + (BigInt::from(1u8) << 46usize) + 1u8;
    let expected_f32 = 2.0_f32.powi(70) + 2.0_f32.powi(47);
    assert_eq!(int_to_f32_round(&Int::from_bigint(b70)), expected_f32);
}

#[test]
fn rat_casts_and_canonical_float_formatting() {
    let r = Rat::new(Int::from(-7), Int::from(2)).unwrap_or_default();
    assert_eq!(rat_to_int_trunc(&r), Int::from(-3));
    assert_eq!(rat_to_f64_round(&r), -3.5);
    assert_eq!(rat_to_f32_round(&r), -3.5_f32);
    assert_eq!(rat_to_f64_round(&Rat::zero()), 0.0);
    // Subnormal, underflow, promotion to min-normal, and overflow.
    let tiny_den = Int::from_bigint(BigInt::from(1u8) << 1074usize);
    let sub = Rat::new(Int::one(), tiny_den).unwrap_or_default();
    assert_eq!(rat_to_f64_round(&sub), f64::from_bits(1));

    let under_den = Int::from_bigint(BigInt::from(1u8) << 1080usize);
    let u = Rat::new(Int::one(), under_den).unwrap_or_default();
    assert_eq!(rat_to_f64_round(&u), 0.0);

    let promo_num = Int::from_bigint((BigInt::from(1u64 << 53) - 1u8) << 1usize);
    let promo_den = Int::from_bigint(BigInt::from(1u8) << 1076usize);
    let p = Rat::new(promo_num, promo_den).unwrap_or_default();
    assert_eq!(rat_to_f64_round(&p), f64::MIN_POSITIVE);

    let huge_num = Int::from_bigint(BigInt::from(1u8) << 1025usize);
    let h = Rat::new(huge_num, Int::one()).unwrap_or_default();
    assert_eq!(rat_to_f64_round(&h), f64::INFINITY);

    let carry_num = Int::from_bigint((BigInt::from(1u64 << 54) - 1u8) << (1023 - 53));
    let c = Rat::new(carry_num, Int::one()).unwrap_or_default();
    assert_eq!(rat_to_f64_round(&c), f64::INFINITY);

    let big_int_rat = Int::from_bigint(BigInt::from(1u8) << 80usize);
    let br = Rat::new(big_int_rat, Int::one()).unwrap_or_default();
    assert_eq!(rat_to_f64_round(&br), 2.0_f64.powi(80));

    let t1 = Int::from((1i64 << 53) + 1);
    let t2 = Int::from((1i64 << 53) + 3);
    let r1 = Rat::new(t1, Int::from(2)).unwrap_or_default();
    let r2 = Rat::new(t2, Int::from(2)).unwrap_or_default();
    assert_eq!(rat_to_f64_round(&r1), (1u64 << 52) as f64);
    assert_eq!(rat_to_f64_round(&r2), ((1u64 << 52) + 2) as f64);

    assert_eq!(format_f64_canonical(f64::NAN), "NaN");
    assert_eq!(format_f64_canonical(f64::INFINITY), "inf");
    assert_eq!(format_f64_canonical(f64::NEG_INFINITY), "-inf");
    assert_eq!(format_f64_canonical(-0.0), "-0");
    assert_eq!(format_f64_canonical(3.5), "3.5");
    assert_eq!(format_f32_canonical(f32::NAN), "NaN");
    assert_eq!(format_f32_canonical(f32::INFINITY), "inf");
    assert_eq!(format_f32_canonical(f32::NEG_INFINITY), "-inf");
    assert_eq!(format_f32_canonical(0.1_f32), "0.1");
}

#[test]
fn parse_int_and_f64_str_enforce_strict_spec_rules() {
    assert_eq!(parse_int_str("0"), Some(Int::zero()));
    assert_eq!(parse_int_str("-0"), Some(Int::zero()));
    assert_eq!(parse_int_str("+007"), Some(Int::from(7)));
    assert_eq!(parse_int_str("-42"), Some(Int::from(-42)));
    let huge = "123456789012345678901234567890";
    assert_eq!(
        parse_int_str(huge).map(|n| n.to_string()),
        Some(huge.to_owned())
    );
    assert_eq!(
        parse_int_str(&format!("-{huge}")).map(|n| n.to_string()),
        Some(format!("-{huge}"))
    );
    assert_eq!(parse_int_str("-00000000000000000000"), Some(Int::zero()));
    for bad in ["", "-", "+", " 5", "5 ", "0x1F", "1_000", "3.5", "abc"] {
        assert_eq!(parse_int_str(bad), None, "expected None for `{bad}`");
    }

    assert_eq!(parse_f64_str("0.5"), Some(0.5));
    assert_eq!(parse_f64_str("-12.25"), Some(-12.25));
    assert_eq!(parse_f64_str("+1e3"), Some(1000.0));
    assert_eq!(parse_f64_str(".5"), Some(0.5));
    assert_eq!(parse_f64_str("42"), Some(42.0));
    assert_eq!(parse_f64_str("1.5E-2"), Some(0.015));
    assert_eq!(parse_f64_str("0.0005"), Some(0.0005));
    assert_eq!(parse_f64_str("1000.000"), Some(1000.0));
    assert_eq!(parse_f64_str("0e999"), Some(0.0));
    assert_eq!(
        parse_f64_str("-0.0").map(f64::to_bits),
        Some((-0.0_f64).to_bits())
    );
    assert_eq!(parse_f64_str("1e-400"), Some(0.0));
    assert_eq!(
        parse_f64_str("-1e-400").map(f64::to_bits),
        Some((-0.0_f64).to_bits())
    );
    assert_eq!(parse_f64_str("1.7976931348623157e308"), Some(f64::MAX));
    let long_dec = format!("1.{}5", "0".repeat(780));
    assert_eq!(parse_f64_str(&long_dec), Some(1.0));
    let long_int = format!("1{}5e-781", "0".repeat(780));
    assert_eq!(parse_f64_str(&long_int), Some(1.0));
    for bad in [
        "", "-", ".", " 1.0", "1.0 ", "1e", "1e+", "NaN", "inf", "-inf", "1e999", "1e309", "abc",
    ] {
        assert_eq!(parse_f64_str(bad), None, "expected None for `{bad}`");
    }
}

#[test]
fn rat_to_float_round_huge_exponents_exit_without_shifting() {
    let huge_pow = Int::from_bigint(BigInt::from(1u8) << 200_000usize);
    let tiny_pos = Rat::new(Int::one(), huge_pow.clone()).unwrap_or_default();
    assert_eq!(rat_to_f64_round(&tiny_pos).to_bits(), 0.0_f64.to_bits());
    assert_eq!(rat_to_f32_round(&tiny_pos).to_bits(), 0.0_f32.to_bits());

    let tiny_neg = Rat::new(Int::from(-1), huge_pow.clone()).unwrap_or_default();
    assert_eq!(rat_to_f64_round(&tiny_neg).to_bits(), (-0.0_f64).to_bits());
    assert_eq!(rat_to_f32_round(&tiny_neg).to_bits(), (-0.0_f32).to_bits());

    let giant_pos = Rat::new(huge_pow.clone(), Int::one()).unwrap_or_default();
    assert_eq!(rat_to_f64_round(&giant_pos), f64::INFINITY);
    assert_eq!(rat_to_f32_round(&giant_pos), f32::INFINITY);

    let giant_neg = Rat::new(huge_pow.neg(), Int::one()).unwrap_or_default();
    assert_eq!(rat_to_f64_round(&giant_neg), f64::NEG_INFINITY);
    assert_eq!(rat_to_f32_round(&giant_neg), f32::NEG_INFINITY);
}
