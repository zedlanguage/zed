//! Exhaustive OCP MX v1.0, IEEE 754 binary128/TF32/FP8/FP6/FP4/E8M0, and
//! sub-byte/fixed-width integer (`i1`..`i128`, `u1`..`u128`, `t1_58`) verification.

#![forbid(unsafe_code)]

use zed_num::{
    CANON_E8M0_NAN_BITS, CANON_F8E4M3_NAN_BITS, CANON_F8E4M3FN_NAN_BITS, CANON_F8E4M3FNUZ_NAN_BITS,
    CANON_F8E5M2_NAN_BITS, CANON_F8E5M2FNUZ_NAN_BITS, CANON_F128_NAN_BITS, CANON_TF32_NAN_BITS,
    CanonBf16, CanonE8M0, CanonF4E2M1, CanonF6E2M3, CanonF6E3M2, CanonF8E4M3, CanonF8E4M3Fn,
    CanonF8E4M3Fnuz, CanonF8E5M2, CanonF8E5M2Fnuz, CanonF16, CanonF128, CanonTf32, FloatClass,
    FloatFormat, Int, IntSimdKind, IntWidth, NanPolicy, NumError, OverflowMode, Rat, TensorCoreMma,
    dequantize_mx_block, dot_t1_58_2bit, pack_fp4_slice, pack_fp6_slice, pack_i1_bipolar,
    pack_i4_slice, pack_sub_byte_signed, pack_sub_byte_unsigned, pack_t1_58_2bit, pack_t1_58_base3,
    quantize_mx_block, unpack_fp4_slice, unpack_fp6_slice, unpack_i1_bipolar, unpack_i4_slice,
    unpack_sub_byte_signed, unpack_sub_byte_unsigned, unpack_t1_58_2bit, unpack_t1_58_base3,
    xnor_popcount_dot_i1,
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
fn tf32_bf16_f16_and_f128_boundaries_and_arithmetic() {
    // TF32 boundaries & single-step rounding
    assert_eq!(CanonTf32::from_bits(0x3_fc00).to_f32(), f32::INFINITY);
    assert_eq!(CanonTf32::from_bits(0x7_fc00).to_f32(), f32::NEG_INFINITY);
    assert_eq!(
        CanonTf32::from_bits(0x3_ffff).to_bits(),
        CANON_TF32_NAN_BITS
    );
    assert!(CanonTf32::from_bits(CANON_TF32_NAN_BITS).is_nan());
    assert!(CanonTf32::from_bits(0x4_0000).is_neg_zero());
    assert_eq!(CanonTf32::from_f32(1.5).to_f32(), 1.5);
    assert_eq!(
        CanonTf32::from_f64(1.0 + 2.0_f64.powi(-10)).to_bits(),
        0x1_fc01
    );
    // Exact halfway between 1.0 (even) and 1.0 + 2^-10: ties to even = 1.0
    assert_eq!(
        CanonTf32::from_f64(1.0 + 2.0_f64.powi(-11)).to_bits(),
        0x1_fc00
    );
    // Just above halfway (single-step from f64 without double rounding through f32!)
    assert_eq!(
        CanonTf32::from_f64(1.0 + 2.0_f64.powi(-11) + 2.0_f64.powi(-50)).to_bits(),
        0x1_fc01
    );
    // Subnormal TF32 smallest = 2^-136
    assert_eq!(CanonTf32::from_bits(1).to_f64(), 2.0_f64.powi(-136));
    assert_eq!(CanonTf32::from_bits(1).classify(), FloatClass::Subnormal);
    assert_eq!(CanonTf32::from_f64(2.0_f64.powi(-136)).to_bits(), 1);
    assert_eq!(CanonTf32::from_f64(2.0_f64.powi(-137)).to_bits(), 0); // tie to even 0
    assert_eq!(
        CanonTf32::from_f64(2.0_f64.powi(-137) * 1.0001).to_bits(),
        1
    );
    assert_eq!(CanonTf32::from_bits(0x1_fc00).neg().to_f32(), -1.0);
    assert_eq!(CanonTf32::from_bits(0x5_fc00).abs().to_f32(), 1.0);
    assert_eq!(CanonTf32::from_bits(0x0).next_up().to_bits(), 1);
    assert_eq!(CanonTf32::from_bits(0x0).next_down().to_bits(), 0x4_0001);
    assert!(CanonTf32::from_f32(-1.0) < CanonTf32::from_f32(1.0));
    assert_eq!(format!("{}", CanonTf32::from_f32(2.5)), "2.5");

    // BF16 & F16 boundary checks via unified FloatFormat
    for (fmt, v) in [
        (FloatFormat::F16, 65_504.0),
        (FloatFormat::F16, 2.0_f64.powi(-24)),
        (FloatFormat::F16, -0.0),
        (FloatFormat::Bf16, 2.0_f64.powi(-133)),
        (FloatFormat::Bf16, f64::INFINITY),
        (FloatFormat::F32, f64::from(f32::MIN_POSITIVE)),
        (FloatFormat::F64, f64::MIN_POSITIVE),
    ] {
        let bits = fmt.encode_f64_bits(v, OverflowMode::NonSaturate);
        assert_eq!(fmt.decode_bits_to_f64(bits).to_bits(), v.to_bits());
    }
    assert_eq!(CanonF16::from_f64(65_504.0).to_f64(), 65_504.0);
    assert_eq!(CanonBf16::from_f64(-0.0).to_bits(), 0x8000);

    // F128 roundtrips, subnormals, totalOrder, and software IEEE RNE arithmetic
    for v in [
        0.0,
        -0.0,
        1.0,
        -1.5,
        f64::MIN_POSITIVE,
        f64::from_bits(1), // f64 smallest subnormal 2^-1074
        f64::MAX,
        f64::MIN,
        f64::INFINITY,
        f64::NEG_INFINITY,
    ] {
        let q = CanonF128::from_f64(v);
        assert_eq!(q.to_f64().to_bits(), v.to_bits(), "f128 f64 roundtrip {v}");
    }
    assert_eq!(CanonF128::from_f32(3.25).to_f32(), 3.25);
    assert_eq!(CanonF128::from_i64(0), CanonF128::POS_ZERO);
    assert_eq!(CanonF128::from_i64(-42).to_f64(), -42.0);
    assert_eq!(CanonF128::from_i64(i64::MAX).to_f64(), i64::MAX as f64);
    assert_eq!(
        CanonF128::from_bits(CANON_F128_NAN_BITS | 1),
        CanonF128::NAN
    );
    assert_eq!(CanonF128::from_f64(f64::NAN), CanonF128::NAN);
    assert!(CanonF128::NAN.to_f64().is_nan());
    assert!(CanonF128::NAN.to_f32().is_nan());
    assert_eq!(CanonF128::POS_INF.to_f32(), f32::INFINITY);
    assert_eq!(CanonF128::NEG_INF.to_f32(), f32::NEG_INFINITY);
    assert_eq!(CanonF128::MAX.to_f64(), f64::INFINITY);
    assert_eq!(CanonF128::MAX.to_f32(), f32::INFINITY);
    assert_eq!(CanonF128::from_bits(1).to_f64(), 0.0);
    assert_eq!(CanonF128::from_bits(1).to_f32(), 0.0);
    assert!(CanonF128::from_bits(1).is_subnormal());
    assert_eq!(CanonF128::from_bits(1).classify(), FloatClass::Subnormal);
    assert_eq!(CanonF128::POS_ZERO.classify(), FloatClass::PosZero);
    assert_eq!(CanonF128::NEG_ZERO.classify(), FloatClass::NegZero);
    assert_eq!(CanonF128::POS_INF.classify(), FloatClass::PosInf);
    assert_eq!(CanonF128::NEG_INF.classify(), FloatClass::NegInf);
    assert_eq!(CanonF128::NAN.classify(), FloatClass::Nan);
    assert!(CanonF128::NEG_ZERO.is_neg_zero());
    assert_eq!(
        CanonF128::NEG_ZERO.total_order_key() + 1,
        CanonF128::POS_ZERO.total_order_key()
    );
    for c in [
        CanonF128::NEG_INF,
        CanonF128::MIN,
        CanonF128::NEG_ZERO,
        CanonF128::POS_ZERO,
        CanonF128::from_bits(1),
        CanonF128::MAX,
        CanonF128::POS_INF,
    ] {
        assert_eq!(CanonF128::from_total_order_key(c.total_order_key()), c);
    }
    assert_eq!(CanonF128::POS_ZERO.next_up(), CanonF128::from_bits(1));
    assert_eq!(CanonF128::NEG_ZERO.next_up(), CanonF128::from_bits(1));
    assert_eq!(
        CanonF128::POS_ZERO.next_down(),
        CanonF128::from_bits((1u128 << 127) | 1)
    );
    assert_eq!(CanonF128::POS_INF.next_up(), CanonF128::POS_INF);
    assert_eq!(CanonF128::NEG_INF.next_down(), CanonF128::NEG_INF);
    assert_eq!(CanonF128::NAN.next_up(), CanonF128::NAN);
    assert_eq!(CanonF128::NAN.next_down(), CanonF128::NAN);

    // F128 113-bit precision: 1.0 + 2^-100 - 1.0 == 2^-100 (impossible in f64!)
    let one = CanonF128::from_f64(1.0);
    let tiny = CanonF128::from_f64(2.0_f64.powi(-100));
    let sum = one + tiny;
    assert_ne!(sum, one);
    assert_eq!(sum - one, tiny);
    // Exact 3-bit GRS subtraction tie & just-above-tie test: 1.0 - (2^-114 + 2^-226)
    let half_ulp_below = CanonF128::from_bits((16_383u128 - 114) << 112);
    assert_eq!(one - half_ulp_below, one); // tie to even rounds back to 1.0
    let over_half = CanonF128::from_bits(((16_383u128 - 114) << 112) | 1);
    assert_eq!(one - over_half, one.next_down()); // strictly > half ULP rounds down!

    // F128 mul & div & special values
    let three = CanonF128::from_i64(3);
    let seven = CanonF128::from_i64(7);
    let twenty_one = three * seven;
    assert_eq!(twenty_one.to_f64(), 21.0);
    assert_eq!(twenty_one / seven, three);
    let one_third = one / three;
    assert_eq!(one_third * three, one);
    assert!((CanonF128::POS_INF + CanonF128::NEG_INF).is_nan());
    assert!((CanonF128::POS_INF * CanonF128::POS_ZERO).is_nan());
    assert!((CanonF128::POS_ZERO / CanonF128::POS_ZERO).is_nan());
    assert!((CanonF128::POS_INF / CanonF128::POS_INF).is_nan());
    assert_eq!(one / CanonF128::POS_ZERO, CanonF128::POS_INF);
    assert_eq!(one / CanonF128::POS_INF, CanonF128::POS_ZERO);
    assert_eq!(
        CanonF128::NEG_ZERO + CanonF128::NEG_ZERO,
        CanonF128::NEG_ZERO
    );
    assert_eq!(
        CanonF128::NEG_ZERO + CanonF128::POS_ZERO,
        CanonF128::POS_ZERO
    );
    assert_eq!(format!("{three}"), "3");
    // F128 single-step subnormal narrowing to f64 and f32
    let sub64 = CanonF128::from_f64(f64::from_bits(1)) / CanonF128::from_i64(2);
    assert_eq!(sub64.to_f64(), 0.0); // exact tie to even 0
    assert_eq!(
        sub64.next_up().to_f64().to_bits(),
        1u64 // rounds up to smallest f64 subnormal
    );
    let sub32 = CanonF128::from_f32(f32::from_bits(1)) / CanonF128::from_i64(2);
    assert_eq!(sub32.to_f32(), 0.0);
    assert_eq!(sub32.next_up().to_f32().to_bits(), 1u32);

    // Exhaustive F128 arith edge paths: NaN, Inf, zero, carry-out, subnormal, underflow, overflow
    let two = CanonF128::from_i64(2);
    let sub_min = CanonF128::from_bits(1);
    let sub_max = CanonF128::from_bits((1u128 << 112) - 1);
    assert!((CanonF128::NAN + one).is_nan());
    assert!((CanonF128::NAN * one).is_nan());
    assert!((CanonF128::NAN / one).is_nan());
    assert_eq!(CanonF128::POS_INF + one, CanonF128::POS_INF);
    assert_eq!(one + CanonF128::POS_INF, CanonF128::POS_INF);
    assert_eq!(CanonF128::POS_ZERO + one, one);
    assert_eq!(one + CanonF128::POS_ZERO, one);
    assert_eq!(one + one, two); // carry-out
    assert_eq!(one - one, CanonF128::POS_ZERO); // exact cancellation
    assert_eq!(tiny + one, one + tiny); // eb > ea branch
    assert_eq!(one + sub_min, one); // diff >= 128 sticky shift branch
    assert_eq!(CanonF128::POS_INF * two, CanonF128::POS_INF);
    assert_eq!(CanonF128::POS_ZERO * two, CanonF128::POS_ZERO);
    assert_eq!(CanonF128::POS_INF / two, CanonF128::POS_INF);
    assert_eq!(CanonF128::POS_ZERO / two, CanonF128::POS_ZERO);
    assert_eq!(sub_min + sub_min, CanonF128::from_bits(2));
    assert_eq!(sub_max + sub_min, CanonF128::from_bits(1u128 << 112)); // subnormal carry to min normal
    assert_eq!(sub_min / two, CanonF128::POS_ZERO); // subnormal underflow to zero
    assert_eq!(CanonF128::MAX * two, CanonF128::POS_INF); // overflow to Inf
    assert_eq!(sub_min * two, CanonF128::from_bits(2));
    assert!(CanonTf32::from_bits(0x3_fc00).is_infinite());
    assert!(!CanonTf32::from_bits(0x3_fc00).is_finite());
    assert!(CanonTf32::from_bits(CANON_TF32_NAN_BITS).neg().is_nan());
    assert!(CanonTf32::from_bits(CANON_TF32_NAN_BITS).abs().is_nan());
    assert_eq!(CanonF8E4M3::from_f64(1.0).classify(), FloatClass::Normal);
    assert_eq!(
        zed_num::round_int_by_format_tag(
            &Int::from(7),
            zed_num::encode_format_tag(FloatFormat::F32, OverflowMode::NonSaturate)
        ),
        Some(7.0)
    );
    assert_eq!(
        zed_num::round_rat_by_format_tag(
            &Rat::new(Int::from(3), Int::from(2)).unwrap_or_default(),
            zed_num::encode_format_tag(FloatFormat::F32, OverflowMode::NonSaturate)
        ),
        Some(1.5)
    );
    assert_eq!(
        zed_num::round_rat_by_format_tag(
            &Rat::new(Int::from(3), Int::from(2)).unwrap_or_default(),
            zed_num::encode_format_tag(FloatFormat::F4E2M1, OverflowMode::Saturate)
        ),
        Some(1.5)
    );
}

#[test]
fn float_format_catalog_metadata_and_ocp_mx_blocks() {
    assert_eq!(FloatFormat::ALL.len(), 15);
    for (idx, fmt) in FloatFormat::ALL.iter().copied().enumerate() {
        assert_eq!(fmt.tag() as usize, idx);
        assert_eq!(FloatFormat::from_tag(idx as u8), Some(fmt));
        assert_eq!(FloatFormat::parse(fmt.canonical_name()), Some(fmt));
        assert_eq!(fmt.to_string(), fmt.canonical_name());
        let spec = fmt.spec();
        assert_eq!(spec.format, fmt);
        assert_eq!(
            fmt.unit_roundoff_rat(),
            Rat::new(Int::one(), Int::pow2(spec.unit_roundoff_neg_exp2)).unwrap_or_default()
        );
        assert_eq!(
            fmt.machine_epsilon_rat(),
            Rat::new(Int::one(), Int::pow2(u16::from(spec.mant_bits))).unwrap_or_default()
        );
        assert_eq!(
            fmt.abs_floor_rat(),
            Rat::new(Int::one(), Int::pow2(spec.subnormal_eta_neg_exp2)).unwrap_or_default()
        );
        assert!(fmt.max_finite_rat().is_positive());
        assert!(fmt.ulp_at(1.0).is_some_and(|u| u > 0.0));
        assert_eq!(fmt.ulp_exp_at(0.0), Some(spec.min_pos_subnormal_exp));
        assert_eq!(fmt.ulp_at(f64::NAN), None);
        let _ = fmt.preferred_accumulator();
        let _ = fmt.is_core_ieee();
        let _ = fmt.is_storage_only();
        let _ = fmt.non_nan_key_bounds();
    }
    assert_eq!(FloatFormat::from_tag(99), None);
    assert_eq!(FloatFormat::parse("posit8"), None);
    assert_eq!(FloatFormat::F4E2M1.spec().nan_policy, NanPolicy::None);

    // OCP MX v1.0 block quantize/dequantize roundtrip across MXFP8, MXFP6, MXFP4
    let data: Vec<f64> = (0..32).map(|i| ((i as f64) - 16.0) * 0.5).collect();
    for fmt in [
        FloatFormat::F8E4M3Fn,
        FloatFormat::F8E5M2,
        FloatFormat::F6E2M3,
        FloatFormat::F6E3M2,
        FloatFormat::F4E2M1,
    ] {
        let blk = quantize_mx_block(fmt, &data);
        assert!(!blk.scale.is_nan());
        let dec = dequantize_mx_block(&blk);
        assert_eq!(dec.len(), 32);
        for (&orig, &got) in data.iter().zip(&dec) {
            assert!(got.is_finite());
            if orig == 0.0 {
                assert_eq!(got, 0.0);
            }
        }
    }
    // NaN / Inf element propagates to E8M0 scale = 0xFF (OCP MX v1.0 §5.3.3)
    let nan_blk = quantize_mx_block(FloatFormat::F4E2M1, &[1.0, f64::NAN, 2.0]);
    assert!(nan_blk.scale.is_nan());
    assert!(dequantize_mx_block(&nan_blk).iter().all(|v| v.is_nan()));
    let inf_blk = quantize_mx_block(FloatFormat::F6E2M3, &[1.0, f64::INFINITY]);
    assert!(inf_blk.scale.is_nan());
    let zero_blk = quantize_mx_block(FloatFormat::F4E2M1, &[0.0, 0.0]);
    assert_eq!(zero_blk.scale.to_bits(), 0);
}

#[test]
fn fixed_width_and_sub_byte_integer_spectrum_and_packing() -> Result<(), NumError> {
    assert_eq!(IntWidth::NAMED_STANDARD.len(), 25);
    assert_eq!(IntWidth::parse("t1_58"), Some(IntWidth::TernaryT158));
    assert_eq!(IntWidth::parse("i0"), None);
    assert_eq!(IntWidth::parse("u0"), None);
    assert_eq!(IntWidth::parse("i129"), None);
    assert_eq!(IntWidth::parse("u129"), None);
    assert_eq!(IntWidth::parse("i08"), None);
    assert_eq!(IntWidth::parse("f32"), None);

    // Exhaustive i1..=i128 and u1..=u128 boundary verification
    for n in 1u8..=128 {
        let s = IntWidth::Signed(n);
        let u = IntWidth::Unsigned(n);
        assert_eq!(IntWidth::parse(&format!("i{n}")), Some(s));
        assert_eq!(IntWidth::parse(&format!("u{n}")), Some(u));
        assert_eq!(s.to_string(), format!("i{n}"));
        assert_eq!(u.to_string(), format!("u{n}"));
        let (slo, shi) = s.bounds();
        assert!(s.contains(&slo) && s.contains(&shi));
        assert!(!s.contains(&slo.sub(&Int::one())));
        assert!(!s.contains(&shi.add(&Int::one())));
        let (ulo, uhi) = u.bounds();
        assert_eq!(ulo, Int::zero());
        assert!(u.contains(&ulo) && u.contains(&uhi));
        assert!(!u.contains(&Int::from(-1)));
        assert!(!u.contains(&uhi.add(&Int::one())));
        let sl = s.layout();
        let ul = u.layout();
        assert_eq!(sl.bit_width, n);
        assert_eq!(ul.bit_width, n);
        assert_eq!(sl.is_sub_byte, n < 8);
        assert_eq!(ul.is_sub_byte, n < 8);
        assert_eq!(s.packed_bytes(8), usize::from(n));
    }
    assert_eq!(
        IntWidth::Signed(1).layout().simd_kind,
        IntSimdKind::XnorPopcnt
    );
    assert_eq!(
        IntWidth::Signed(1).layout().tensor_core_mma,
        TensorCoreMma::Bmma1Bit
    );
    assert_eq!(
        IntWidth::TernaryT158.layout().simd_kind,
        IntSimdKind::TernaryLut
    );
    assert_eq!(
        IntWidth::Signed(4).layout().tensor_core_mma,
        TensorCoreMma::ImmaInt4
    );
    assert_eq!(
        IntWidth::Signed(8).layout().tensor_core_mma,
        TensorCoreMma::ImmaInt8
    );
    assert_eq!(
        IntWidth::Unsigned(128).layout().simd_kind,
        IntSimdKind::WidePair128
    );
    assert_eq!(
        IntWidth::tightest_for_bounds(&Int::from(-1), &Int::from(1)),
        Some(IntWidth::TernaryT158)
    );
    assert_eq!(
        IntWidth::tightest_for_bounds(&Int::from(0), &Int::from(15)),
        Some(IntWidth::Unsigned(4))
    );
    assert_eq!(
        IntWidth::tightest_for_bounds(&Int::from(-8), &Int::from(7)),
        Some(IntWidth::Signed(4))
    );
    assert_eq!(
        IntWidth::tightest_for_bounds(&Int::from(0), &Int::from(0)),
        Some(IntWidth::Unsigned(1))
    );
    assert_eq!(
        IntWidth::tightest_for_bounds(&Int::from(5), &Int::from(3)),
        None
    );

    // Exhaustive pack/unpack for all sub-byte widths 1..=8 (signed and unsigned)
    for bits in 1u8..=8 {
        let slo = -(1i16 << (bits - 1));
        let shi = (1i16 << (bits - 1)) - 1;
        let svals: Vec<i16> = (slo..=shi).collect();
        let sp = pack_sub_byte_signed(bits, &svals)?;
        assert_eq!(unpack_sub_byte_signed(bits, &sp, svals.len())?, svals);
        assert_eq!(
            pack_sub_byte_signed(bits, &[shi + 1]),
            Err(NumError::OutOfRange)
        );
        assert_eq!(
            pack_sub_byte_signed(bits, &[slo - 1]),
            Err(NumError::OutOfRange)
        );

        let umax = (1u16 << bits) - 1;
        let uvals: Vec<u16> = (0..=umax).collect();
        let up = pack_sub_byte_unsigned(bits, &uvals)?;
        assert_eq!(unpack_sub_byte_unsigned(bits, &up, uvals.len())?, uvals);
        assert_eq!(
            pack_sub_byte_unsigned(bits, &[umax + 1]),
            Err(NumError::OutOfRange)
        );
    }
    assert_eq!(
        pack_sub_byte_signed(0, &[]),
        Err(NumError::InvalidBitWidth { bits: 0 })
    );
    assert_eq!(
        unpack_sub_byte_signed(9, &[], 0),
        Err(NumError::InvalidBitWidth { bits: 9 })
    );
    assert_eq!(
        pack_sub_byte_unsigned(9, &[]),
        Err(NumError::InvalidBitWidth { bits: 9 })
    );
    assert_eq!(
        unpack_sub_byte_unsigned(0, &[], 0),
        Err(NumError::InvalidBitWidth { bits: 0 })
    );

    // INT4 pack/unpack + negative controls
    let i4_all: Vec<i8> = (-8..=7).collect();
    let i4_p = pack_i4_slice(&i4_all)?;
    assert_eq!(i4_p.len(), 8);
    assert_eq!(unpack_i4_slice(&i4_p, i4_all.len())?, i4_all);
    assert_eq!(pack_i4_slice(&[8]), Err(NumError::OutOfRange));
    assert_eq!(unpack_i4_slice(&[], 1), Err(NumError::OutOfRange));

    // Bipolar i1 XNOR-popcount dot product (odd length & full-byte)
    let a_b: Vec<i8> = vec![1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1];
    let b_b: Vec<i8> = vec![1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1];
    let ref_dot: i64 = a_b
        .iter()
        .zip(&b_b)
        .map(|(&x, &y)| i64::from(x) * i64::from(y))
        .sum();
    let pa = pack_i1_bipolar(&a_b)?;
    let pb = pack_i1_bipolar(&b_b)?;
    assert_eq!(unpack_i1_bipolar(&pa, a_b.len())?, a_b);
    assert_eq!(xnor_popcount_dot_i1(&pa, &pb, a_b.len())?, ref_dot);
    assert_eq!(pack_i1_bipolar(&[0]), Err(NumError::OutOfRange));
    assert_eq!(xnor_popcount_dot_i1(&[], &pb, 8), Err(NumError::OutOfRange));

    // Balanced ternary t1_58 2-bit & base-3 (5 trits/byte = 1.6 bits/elem) + dot product
    let trits: Vec<i8> = vec![-1, 0, 1, -1, 1, 0, -1, 1, 1, -1, 0, 1];
    let acts: Vec<i32> = (1..=12).map(|k| k * 7 - 20).collect();
    let ref_t_dot: i64 = trits
        .iter()
        .zip(&acts)
        .map(|(&w, &x)| i64::from(w) * i64::from(x))
        .sum();
    let t2 = pack_t1_58_2bit(&trits)?;
    assert_eq!(unpack_t1_58_2bit(&t2, trits.len())?, trits);
    assert_eq!(dot_t1_58_2bit(&t2, &acts)?, ref_t_dot);
    let t3 = pack_t1_58_base3(&trits)?;
    assert_eq!(t3.len(), 3); // 12 trits -> ceil(12/5) = 3 bytes!
    assert_eq!(unpack_t1_58_base3(&t3, trits.len())?, trits);
    assert_eq!(pack_t1_58_2bit(&[2]), Err(NumError::OutOfRange));
    assert_eq!(pack_t1_58_base3(&[-2]), Err(NumError::OutOfRange));
    assert_eq!(unpack_t1_58_base3(&[243], 1), Err(NumError::OutOfRange));

    // FP4 & FP6 bit-packing roundtrips
    let fp4_codes: Vec<u8> = (0..16).collect();
    let fp4_p = pack_fp4_slice(&fp4_codes)?;
    assert_eq!(fp4_p.len(), 8);
    assert_eq!(unpack_fp4_slice(&fp4_p, 16)?, fp4_codes);
    assert_eq!(pack_fp4_slice(&[16]), Err(NumError::OutOfRange));

    let fp6_codes: Vec<u8> = (0..64).collect();
    let fp6_p = pack_fp6_slice(&fp6_codes)?;
    assert_eq!(fp6_p.len(), 48); // 64 * 6 / 8 = 48 bytes exact!
    assert_eq!(unpack_fp6_slice(&fp6_p, 64)?, fp6_codes);
    assert_eq!(pack_fp6_slice(&[64]), Err(NumError::OutOfRange));
    Ok(())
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
