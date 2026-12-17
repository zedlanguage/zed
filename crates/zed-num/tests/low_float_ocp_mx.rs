//! Exhaustive OCP MX v1.0 FP8/FP6/FP4/E8M0 bit-pattern and canonical-wrapper verification.

#![forbid(unsafe_code)]

use zed_num::{
    CANON_E8M0_NAN_BITS, CANON_F8E4M3_NAN_BITS, CANON_F8E4M3FN_NAN_BITS, CANON_F8E4M3FNUZ_NAN_BITS,
    CANON_F8E5M2_NAN_BITS, CANON_F8E5M2FNUZ_NAN_BITS, CanonE8M0, CanonF4E2M1, CanonF6E2M3,
    CanonF6E3M2, CanonF8E4M3, CanonF8E4M3Fn, CanonF8E4M3Fnuz, CanonF8E5M2, CanonF8E5M2Fnuz,
    FloatClass, FloatFormat, OverflowMode,
};

#[test]
fn exhaustive_all_256_fp8_and_e8m0_bit_patterns() {
    let fp8_formats = [
        FloatFormat::F8E4M3,
        FloatFormat::F8E4M3Fn,
        FloatFormat::F8E4M3Fnuz,
        FloatFormat::F8E5M2,
        FloatFormat::F8E5M2Fnuz,
        FloatFormat::E8M0,
    ];
    for fmt in fp8_formats {
        let spec = fmt.spec();
        let mut nan_count = 0usize;
        let mut inf_count = 0usize;
        let mut finite_vals: Vec<(u8, f64, u128)> = Vec::new();
        for raw in 0u8..=255 {
            let decoded = fmt.decode_bits_to_f64(u128::from(raw));
            let cls = fmt.classify_bits(u128::from(raw));
            let key = fmt.total_order_key(u128::from(raw));
            if decoded.is_nan() {
                nan_count += 1;
                assert_eq!(cls, FloatClass::Nan, "{fmt} raw={raw:#04x}");
                assert_eq!(
                    fmt.encode_f64_bits(decoded, OverflowMode::NonSaturate),
                    spec.canon_nan_bits,
                    "{fmt} NaN re-encode"
                );
                continue;
            }
            if decoded.is_infinite() {
                inf_count += 1;
                assert!(spec.has_inf, "{fmt} should not produce Inf");
                assert_eq!(
                    fmt.encode_f64_bits(decoded, OverflowMode::NonSaturate),
                    u128::from(raw),
                    "{fmt} Inf roundtrip raw={raw:#04x}"
                );
            } else {
                let re_non_sat = fmt.encode_f64_bits(decoded, OverflowMode::NonSaturate);
                let re_sat = fmt.encode_f64_bits(decoded, OverflowMode::Saturate);
                assert_eq!(
                    re_non_sat,
                    u128::from(raw),
                    "{fmt} roundtrip raw={raw:#04x}"
                );
                assert_eq!(
                    re_sat,
                    u128::from(raw),
                    "{fmt} sat roundtrip raw={raw:#04x}"
                );
                assert_eq!(
                    fmt.round_f64(decoded, OverflowMode::NonSaturate).to_bits(),
                    decoded.to_bits(),
                    "{fmt} round_f64 idempotent raw={raw:#04x}"
                );
            }
            finite_vals.push((raw, decoded, key));
        }
        match fmt {
            FloatFormat::F8E4M3 => {
                assert_eq!(nan_count, 14);
                assert_eq!(inf_count, 2);
            }
            FloatFormat::F8E4M3Fn => {
                assert_eq!(nan_count, 2);
                assert_eq!(inf_count, 0);
            }
            FloatFormat::F8E4M3Fnuz | FloatFormat::F8E5M2Fnuz => {
                assert_eq!(nan_count, 1);
                assert_eq!(inf_count, 0);
            }
            FloatFormat::F8E5M2 => {
                assert_eq!(nan_count, 6);
                assert_eq!(inf_count, 2);
            }
            FloatFormat::E8M0 => {
                assert_eq!(nan_count, 1);
                assert_eq!(inf_count, 0);
            }
            _ => unreachable!(),
        }
        // Verify totalOrder key monotonicity strictly matches f64::total_cmp across all non-NaN patterns.
        finite_vals.sort_by_key(|&(_, _, k)| k);
        for w in finite_vals.windows(2) {
            assert!(w[0].2 < w[1].2, "{fmt} duplicate key");
            assert!(
                w[0].1.total_cmp(&w[1].1).is_lt(),
                "{fmt} key order mismatch: {:?} vs {:?}",
                w[0],
                w[1]
            );
        }
        let (min_k, max_k) = fmt.non_nan_key_bounds();
        assert_eq!(finite_vals[0].2, min_k, "{fmt} min_k");
        assert_eq!(finite_vals[finite_vals.len() - 1].2, max_k, "{fmt} max_k");
    }
}

#[test]
fn fp8_canonical_wrappers_and_fnuz_vs_fn_vs_ieee_rules() {
    // F8E4M3 (IEEE with Inf, max 240, canon NaN 0x7C)
    assert_eq!(CanonF8E4M3::from_bits(0x78).to_f64(), f64::INFINITY);
    assert_eq!(CanonF8E4M3::from_bits(0xf8).to_f64(), f64::NEG_INFINITY);
    assert_eq!(CanonF8E4M3::from_bits(0x77).to_f64(), 240.0);
    assert_eq!(
        CanonF8E4M3::from_bits(0x79).to_bits(),
        CANON_F8E4M3_NAN_BITS
    );
    assert_eq!(CanonF8E4M3::from_f64(248.0).to_bits(), 0x78); // tie to even overflows to +Inf
    assert_eq!(CanonF8E4M3::from_f64_sat(248.0).to_bits(), 0x77); // saturates to 240.0
    assert_eq!(CanonF8E4M3::from_f64(-0.0).to_bits(), 0x80);
    assert!(CanonF8E4M3::from_bits(0x78).is_infinite());
    assert!(!CanonF8E4M3::from_bits(0x78).is_finite());
    assert_eq!(CanonF8E4M3::from_bits(0x00).next_up().to_bits(), 0x01);
    assert_eq!(CanonF8E4M3::from_bits(0x80).next_up().to_bits(), 0x01);
    assert_eq!(CanonF8E4M3::from_bits(0x00).next_down().to_bits(), 0x81);
    assert_eq!(CanonF8E4M3::from_bits(0x78).next_up().to_bits(), 0x78);
    assert_eq!(CanonF8E4M3::from_bits(0xf8).next_down().to_bits(), 0xf8);
    assert_eq!(CanonF8E4M3::from_bits(0x7c).next_up().to_bits(), 0x7c);
    assert_eq!(CanonF8E4M3::from_bits(0x7c).next_down().to_bits(), 0x7c);

    // F8E4M3Fn (OCP MX v1.0 / NVIDIA: NO Inf, max 448, only 0x7F/0xFF NaN)
    assert_eq!(CanonF8E4M3Fn::from_bits(0x7e).to_f64(), 448.0);
    assert_eq!(CanonF8E4M3Fn::from_bits(0xfe).to_f64(), -448.0);
    assert!(CanonF8E4M3Fn::from_bits(0x7f).is_nan());
    assert_eq!(
        CanonF8E4M3Fn::from_bits(0xff).to_bits(),
        CANON_F8E4M3FN_NAN_BITS
    );
    // 464.0 is exact tie between 448 (0x7E, even) and 480 (overflow) -> ties-to-even = 448.0!
    assert_eq!(CanonF8E4M3Fn::from_f64(464.0).to_bits(), 0x7e);
    assert_eq!(
        CanonF8E4M3Fn::from_f64(464.1).to_bits(),
        CANON_F8E4M3FN_NAN_BITS
    );
    assert_eq!(CanonF8E4M3Fn::from_f64_sat(464.1).to_bits(), 0x7e);
    assert_eq!(CanonF8E4M3Fn::from_f64_sat(f64::INFINITY).to_bits(), 0x7e);
    assert_eq!(
        CanonF8E4M3Fn::from_f64(f64::INFINITY).to_bits(),
        CANON_F8E4M3FN_NAN_BITS
    );
    assert_eq!(CanonF8E4M3Fn::from_f64(-0.0).to_bits(), 0x80);
    assert_eq!(CanonF8E4M3Fn::from_f64(1e-20).to_bits(), 0x00);
    assert_eq!(CanonF8E4M3Fn::from_f64(-1e-20).to_bits(), 0x80);

    // F8E4M3Fnuz (AMD CDNA3: bias 8, NO -0.0, 0x80 = sole NaN, max 240)
    assert_eq!(CanonF8E4M3Fnuz::from_bits(0x7f).to_f64(), 240.0);
    assert_eq!(CanonF8E4M3Fnuz::from_bits(0xff).to_f64(), -240.0);
    assert_eq!(CanonF8E4M3Fnuz::from_bits(0x01).to_f64(), 2.0_f64.powi(-10));
    assert!(CanonF8E4M3Fnuz::from_bits(0x80).is_nan());
    assert_eq!(CanonF8E4M3Fnuz::from_f64(-0.0).to_bits(), 0x00); // unsigned zero!
    assert_eq!(CanonF8E4M3Fnuz::from_f64(-1e-20).to_bits(), 0x00); // underflow -> +0.0, never NaN!
    assert_eq!(
        CanonF8E4M3Fnuz::from_f64(248.0).to_bits(),
        CANON_F8E4M3FNUZ_NAN_BITS
    );
    assert_eq!(CanonF8E4M3Fnuz::from_f64_sat(248.0).to_bits(), 0x7f);
    assert_eq!(CanonF8E4M3Fnuz::from_bits(0x00).neg().to_bits(), 0x00);
    assert_eq!(CanonF8E4M3Fnuz::from_bits(0x80).neg().to_bits(), 0x80);
    assert_eq!(CanonF8E4M3Fnuz::from_bits(0x81).next_up().to_bits(), 0x00);
    assert_eq!(CanonF8E4M3Fnuz::from_bits(0x00).next_down().to_bits(), 0x81);
    assert_eq!(CanonF8E4M3Fnuz::from_bits(0x80).total_order_key(), 255);
    assert_eq!(CanonF8E4M3Fnuz::from_total_order_key(255).to_bits(), 0x80);
    assert_eq!(CanonF8E4M3Fnuz::from_total_order_key(127).to_bits(), 0x00);

    // F8E5M2 (IEEE / OCP MX, alias bf8) & F8E5M2Fnuz (CDNA3)
    assert_eq!(FloatFormat::parse("bf8"), Some(FloatFormat::F8E5M2));
    assert_eq!(CanonF8E5M2::from_bits(0x7b).to_f64(), 57_344.0);
    assert_eq!(CanonF8E5M2::from_bits(0x7c).to_f64(), f64::INFINITY);
    assert_eq!(
        CanonF8E5M2::from_bits(0x7d).to_bits(),
        CANON_F8E5M2_NAN_BITS
    );
    assert_eq!(CanonF8E5M2::from_f64(61_440.0).to_bits(), 0x7c);
    assert_eq!(CanonF8E5M2::from_f64_sat(61_440.0).to_bits(), 0x7b);
    assert_eq!(CanonF8E5M2Fnuz::from_bits(0x7f).to_f64(), 57_344.0);
    assert_eq!(CanonF8E5M2Fnuz::from_bits(0x01).to_f64(), 2.0_f64.powi(-17));
    assert_eq!(CanonF8E5M2Fnuz::from_f64(-0.0).to_bits(), 0x00);
    assert_eq!(
        CanonF8E5M2Fnuz::from_f64(f64::NAN).to_bits(),
        CANON_F8E5M2FNUZ_NAN_BITS
    );

    // E8M0 pure exponent scale
    assert_eq!(CanonE8M0::from_exponent(-127).map(|x| x.to_bits()), Some(0));
    assert_eq!(CanonE8M0::from_exponent(0).map(|x| x.to_bits()), Some(127));
    assert_eq!(
        CanonE8M0::from_exponent(127).map(|x| x.to_bits()),
        Some(254)
    );
    assert_eq!(CanonE8M0::from_exponent(128), None);
    assert_eq!(CanonE8M0::from_exponent(-128), None);
    assert_eq!(CanonE8M0::from_bits(127).to_exponent(), Some(0));
    assert_eq!(
        CanonE8M0::from_bits(CANON_E8M0_NAN_BITS).to_exponent(),
        None
    );
    assert_eq!(CanonE8M0::from_f64(1.0).to_bits(), 127);
    assert_eq!(CanonE8M0::from_f64(1.5).to_bits(), 128); // tie to even exponent byte 128
    assert_eq!(CanonE8M0::from_f64(3.0).to_bits(), 128); // tie to even exponent byte 128
    assert_eq!(CanonE8M0::from_f64(0.0).to_bits(), CANON_E8M0_NAN_BITS);
    assert_eq!(CanonE8M0::from_f64_sat(0.0).to_bits(), 0);
    assert_eq!(CanonE8M0::from_f64(-2.0).to_bits(), CANON_E8M0_NAN_BITS);
    assert_eq!(
        CanonE8M0::from_f64(f64::INFINITY).to_bits(),
        CANON_E8M0_NAN_BITS
    );
    assert_eq!(CanonE8M0::from_f64_sat(f64::INFINITY).to_bits(), 0xfe);
    assert_eq!(CanonE8M0::from_f64(1e300).to_bits(), CANON_E8M0_NAN_BITS);
    assert_eq!(CanonE8M0::from_f64_sat(1e300).to_bits(), 0xfe);
    assert_eq!(CanonE8M0::from_f64(1e-300).to_bits(), 0);
    assert_eq!(CanonE8M0::from_bits(127).neg().to_bits(), 127);
    assert_eq!(CanonE8M0::from_bits(127).abs().to_bits(), 127);
}

#[test]
fn exhaustive_all_64_fp6_and_all_16_fp4_bit_patterns() {
    for fmt in [FloatFormat::F6E2M3, FloatFormat::F6E3M2] {
        let mut ordered = Vec::new();
        for raw in 0u8..64 {
            let v = fmt.decode_bits_to_f64(u128::from(raw));
            assert!(v.is_finite(), "{fmt} raw={raw:#04x} must be finite");
            assert_eq!(
                fmt.encode_f64_bits(v, OverflowMode::NonSaturate),
                u128::from(raw),
                "{fmt} roundtrip raw={raw:#04x}"
            );
            ordered.push((raw, v, fmt.total_order_key(u128::from(raw))));
        }
        ordered.sort_by_key(|&(_, _, k)| k);
        for w in ordered.windows(2) {
            assert_eq!(w[0].2 + 1, w[1].2);
            assert!(w[0].1.total_cmp(&w[1].1).is_lt());
        }
    }
    assert_eq!(CanonF6E2M3::from_bits(0x1f).to_f64(), 7.5);
    assert_eq!(CanonF6E2M3::from_bits(0x3f).to_f64(), -7.5);
    assert_eq!(CanonF6E2M3::from_f64(100.0).to_bits(), 0x1f);
    assert_eq!(CanonF6E2M3::from_f64(f64::NEG_INFINITY).to_bits(), 0x3f);
    assert_eq!(
        CanonF6E2M3::try_from_f64(f64::NAN, OverflowMode::Saturate),
        None
    );
    assert!(
        FloatFormat::F6E2M3
            .round_f64(f64::NAN, OverflowMode::Saturate)
            .is_nan()
    );
    assert_eq!(CanonF6E3M2::from_bits(0x1f).to_f64(), 28.0);
    assert_eq!(CanonF6E3M2::from_bits(0x3f).to_f64(), -28.0);
    assert_eq!(CanonF6E3M2::from_f64(100.0).to_bits(), 0x1f);

    // Exhaustive all 16 FP4 E2M1 values
    let expected_fp4: [f64; 16] = [
        0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, -0.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0,
    ];
    let mut keys = Vec::new();
    for (raw, &want) in expected_fp4.iter().enumerate() {
        let c = CanonF4E2M1::from_bits(raw as u8);
        assert_eq!(c.to_f64().to_bits(), want.to_bits());
        assert_eq!(CanonF4E2M1::from_f64(want), c);
        assert_eq!(c.to_f32().to_bits(), (want as f32).to_bits());
        keys.push((c, want, c.total_order_key()));
    }
    keys.sort_by_key(|&(_, _, k)| k);
    for w in keys.windows(2) {
        assert_eq!(w[0].2 + 1, w[1].2);
        assert!(w[0].0 < w[1].0);
        assert!(w[0].1.total_cmp(&w[1].1).is_lt());
    }
    // FP4 rounding ties-to-even: 2.5 -> 2.0 (0x4, even), 3.5 -> 4.0 (0x6, even), 5.0 -> 4.0 (even)
    assert_eq!(CanonF4E2M1::from_f64(2.5).to_f64(), 2.0);
    assert_eq!(CanonF4E2M1::from_f64(3.5).to_f64(), 4.0);
    assert_eq!(CanonF4E2M1::from_f64(5.0).to_f64(), 4.0);
    assert_eq!(CanonF4E2M1::from_f64(7.0).to_f64(), 6.0);
    assert_eq!(CanonF4E2M1::from_f64(-100.0).to_f64(), -6.0);
    assert_eq!(
        CanonF4E2M1::try_from_f64(f64::NAN, OverflowMode::NonSaturate),
        None
    );
    assert_eq!(format!("{}", CanonF4E2M1::from_f64(1.5)), "1.5");
}

#[test]
fn z3_regression_ulp_exp_at_subnormal_f64_and_e8m0_neg_zero() {
    // Z3 counterexample 1: FloatFormat::F128.ulp_exp_at(2^-1074) must use exact subnormal
    // exponent (-1074), not raw biased field 0 - 1023 = -1023.
    let min_sub = f64::from_bits(1); // 2^-1074
    assert_eq!(FloatFormat::F128.ulp_exp_at(min_sub), Some(-1074 - 112));
    let mid_sub = f64::from_bits(1u64 << 20); // 2^-1054
    assert_eq!(FloatFormat::F128.ulp_exp_at(mid_sub), Some(-1054 - 112));

    // Z3 counterexample 2: E8M0 encode of -0.0 in Saturate mode must match +0.0 and
    // encode_ratio_to_e8m0 (0 = 2^-127), not 0xFF (NaN).
    assert_eq!(CanonE8M0::from_f64_sat(-0.0).to_bits(), 0);
    assert_eq!(
        FloatFormat::E8M0.encode_f64_bits(-0.0, OverflowMode::Saturate),
        FloatFormat::E8M0.encode_f64_bits(0.0, OverflowMode::Saturate)
    );
    assert_eq!(
        FloatFormat::E8M0.encode_f64_bits(-0.0, OverflowMode::NonSaturate),
        u128::from(CANON_E8M0_NAN_BITS)
    );
}
