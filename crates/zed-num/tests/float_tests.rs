//! Exhaustive unit and regression tests for `CanonF64`, `CanonF32`,
//! `CanonF16`, `CanonBf16`, and `float_pow_int`.

use std::cmp::Ordering;
use std::collections::HashSet;

use zed_num::{
    CANON_BF16_NAN_BITS, CANON_F16_NAN_BITS, CANON_F32_NAN_BITS, CANON_F64_NAN_BITS, CanonBf16,
    CanonF16, CanonF32, CanonF64, FloatClass, Int, Rat, float_pow_int,
};

#[test]
fn canon_f64_and_f32_total_order_classification_and_stepping() {
    let n1 = CanonF64::new(f64::NAN);
    let n2 = CanonF64::from_bits(0xfff8_0000_0000_0042);
    assert_eq!(n1, n2);
    assert_eq!(n1.to_bits(), CANON_F64_NAN_BITS);
    assert!(n1.is_nan());
    assert!(!n1.is_finite());
    assert!(!n1.is_infinite());
    assert_eq!(n1.classify(), FloatClass::Nan);
    assert_eq!(n1.next_up(), n1);
    assert_eq!(n1.next_down(), n1);

    let ordered = [
        CanonF64::new(f64::NEG_INFINITY),
        CanonF64::new(-1.0),
        CanonF64::from_bits(0x8000_0000_0000_0001),
        CanonF64::new(-0.0),
        CanonF64::new(0.0),
        CanonF64::from_bits(1),
        CanonF64::new(1.0),
        CanonF64::new(f64::INFINITY),
        n1,
    ];
    for w in ordered.windows(2) {
        assert!(w[0] < w[1]);
        assert!(w[0].total_order_key() < w[1].total_order_key());
        assert_eq!(w[0].partial_cmp(&w[1]), Some(Ordering::Less));
    }
    assert_eq!(ordered[0].classify(), FloatClass::NegInf);
    assert!(ordered[0].is_infinite());
    assert_eq!(ordered[1].classify(), FloatClass::Normal);
    assert_eq!(ordered[2].classify(), FloatClass::Subnormal);
    assert!(ordered[2].is_subnormal());
    assert_eq!(ordered[3].classify(), FloatClass::NegZero);
    assert!(ordered[3].is_neg_zero());
    assert_eq!(ordered[4].classify(), FloatClass::PosZero);
    assert_eq!(ordered[7].classify(), FloatClass::PosInf);
    assert_eq!(CanonF64::new(0.0).next_up(), CanonF64::from_bits(1));
    assert_eq!(
        CanonF64::new(0.0).next_down(),
        CanonF64::from_bits(0x8000_0000_0000_0001)
    );
    assert_eq!(CanonF64::new(1.5).to_string(), "1.5");

    let mut set64 = HashSet::new();
    set64.insert(n1);
    assert!(set64.contains(&n2));

    // CanonF64::sort_slice on small (< 128) and large (>= 128) slices, including uniform bytes.
    let mut small: Vec<CanonF64> = ordered.iter().copied().rev().collect();
    CanonF64::sort_slice(&mut small);
    assert_eq!(small.as_slice(), &ordered);

    let mut large = Vec::with_capacity(300);
    let mut seed = 0x1234_5678_9abc_def0u64;
    for i in 0..300usize {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        let v = match i % 16 {
            0 => f64::NAN,
            1 => -0.0,
            2 => 0.0,
            3 => f64::INFINITY,
            4 => f64::NEG_INFINITY,
            _ => f64::from_bits(seed),
        };
        large.push(CanonF64::new(v));
    }
    let mut expected = large.clone();
    expected.sort_unstable();
    CanonF64::sort_slice(&mut large);
    assert_eq!(large, expected);

    // Odd-pass radix exit (only 1 byte varies -> triggers !src_is_slice copy back).
    let mut odd_passes: Vec<CanonF64> = (0..200u64)
        .rev()
        .map(|k| CanonF64::from_bits(0x3ff0_0000_0000_0000 | (k & 0xff)))
        .collect();
    let mut odd_expected = odd_passes.clone();
    odd_expected.sort_unstable();
    CanonF64::sort_slice(&mut odd_passes);
    assert_eq!(odd_passes, odd_expected);

    // CanonF32 parity.
    let f32_n1 = CanonF32::new(f32::NAN);
    let f32_n2 = CanonF32::from_bits(0xffc0_0017);
    assert_eq!(f32_n1, f32_n2);
    assert_eq!(f32_n1.to_bits(), CANON_F32_NAN_BITS);
    assert!(f32_n1.is_nan());
    assert!(!f32_n1.is_finite());
    assert_eq!(f32_n1.classify(), FloatClass::Nan);
    assert_eq!(
        CanonF32::new(f32::NEG_INFINITY).classify(),
        FloatClass::NegInf
    );
    assert!(CanonF32::new(f32::INFINITY).is_infinite());
    assert_eq!(CanonF32::new(f32::INFINITY).classify(), FloatClass::PosInf);
    assert_eq!(CanonF32::new(-0.0).classify(), FloatClass::NegZero);
    assert!(CanonF32::new(-0.0).is_neg_zero());
    assert_eq!(CanonF32::new(0.0).classify(), FloatClass::PosZero);
    assert!(CanonF32::from_bits(1).is_subnormal());
    assert_eq!(CanonF32::new(2.5).classify(), FloatClass::Normal);
    assert!(CanonF32::new(-0.0) < CanonF32::new(0.0));
    assert_eq!(
        CanonF32::new(-0.0).partial_cmp(&CanonF32::new(0.0)),
        Some(Ordering::Less)
    );
    assert_eq!(CanonF32::new(0.0).next_up(), CanonF32::from_bits(1));
    assert_eq!(
        CanonF32::new(0.0).next_down(),
        CanonF32::from_bits(0x8000_0001)
    );
    assert_eq!(CanonF32::new(1.5).to_string(), "1.5");
    let mut set32 = HashSet::new();
    set32.insert(f32_n1);
    assert!(set32.contains(&f32_n2));
}

#[test]
fn float_pow_int_large_exponents_and_edge_cases() {
    // Exponents between 2^53 and 2^63 near base 1.0 must evaluate accurately, not clamp.
    let near_up = 1.0_f64.next_up(); // 1 + 2^-52
    let p53 = float_pow_int(near_up, &Int::from(1i64 << 53));
    let expected_53 = (2.0_f64).exp();
    assert!((p53 - expected_53).abs() <= 4.0 * f64::EPSILON * expected_53);

    let p54 = float_pow_int(near_up, &Int::from(1i64 << 54));
    let expected_54 = (4.0_f64).exp(); // ~54.598150033144236
    assert!((p54 - expected_54).abs() <= 4.0 * f64::EPSILON * expected_54);

    // Still finite at 2^61 (~2.2797e222).
    let p61 = float_pow_int(near_up, &Int::from(1i64 << 61));
    assert!(p61.is_finite());
    let expected_61 = (512.0_f64).exp();
    assert!((p61 - expected_61).abs() / expected_61 < 1e-12);

    // Overflows to +inf at 2^63.
    let exp_63 = Int::from(1u128 << 63);
    assert_eq!(float_pow_int(near_up, &exp_63), f64::INFINITY);
    assert_eq!(float_pow_int(near_up, &exp_63.neg()), 0.0);

    // 1 - 2^-53 is finite at 2^62 (~e^-512 ≈ 4.38e-223) and 0.0 at 2^63!
    let near_down = 1.0_f64.next_down(); // 1 - 2^-53
    let d62 = float_pow_int(near_down, &Int::from(1i64 << 62));
    assert!(d62.is_finite() && d62 > 0.0);
    let expected_d62 = (-512.0_f64).exp();
    assert!((d62 - expected_d62).abs() / expected_d62 < 1e-12);
    assert_eq!(float_pow_int(near_down, &exp_63), 0.0);
    assert_eq!(float_pow_int(near_down, &exp_63.neg()), f64::INFINITY);

    // Negative bases & odd/even sign handling.
    assert_eq!(float_pow_int(-near_up, &exp_63), f64::INFINITY);
    assert_eq!(
        float_pow_int(-near_up, &exp_63.add(&Int::one())),
        f64::NEG_INFINITY
    );
    assert_eq!(
        float_pow_int(-near_down, &exp_63.add(&Int::one())).to_bits(),
        (-0.0_f64).to_bits()
    );
    assert_eq!(
        CanonF64::new(3.0).pow_int(&Int::from(5)),
        CanonF64::new(243.0)
    );
    assert_eq!(float_pow_int(-2.0, &Int::from(3)), -8.0);
    assert_eq!(float_pow_int(-2.0, &Int::from(-3)), -0.125);

    // Subnormal results & subnormal bases & boundary underflow/overflow.
    assert_eq!(
        float_pow_int(2.0, &Int::from(1023)),
        f64::from_bits(0x7fe0_0000_0000_0000)
    );
    assert_eq!(float_pow_int(2.0, &Int::from(1024)), f64::INFINITY);
    assert_eq!(float_pow_int(2.0, &Int::from(-1074)), f64::from_bits(1));
    assert_eq!(float_pow_int(2.0, &Int::from(-1075)), 0.0);
    assert_eq!(
        float_pow_int(f64::from_bits(1), &Int::from(1)),
        f64::from_bits(1)
    );
    assert_eq!(
        float_pow_int(f64::from_bits(1), &Int::from(-1)),
        f64::INFINITY
    );
    assert_eq!(float_pow_int(10.0, &Int::from(-323)), 1e-323_f64);
    assert_eq!(float_pow_int(f64::MAX, &Int::from(2)), f64::INFINITY);
    assert_eq!(float_pow_int(f64::MAX, &Int::from(-2)), 0.0);
    assert_eq!(float_pow_int(f64::MIN_POSITIVE, &Int::from(2)), 0.0);
    assert_eq!(
        float_pow_int(f64::MIN_POSITIVE, &Int::from(-2)),
        f64::INFINITY
    );
    // Also exercise early-exit on odd bits & squaring paths with large bases.
    assert_eq!(float_pow_int(f64::MAX, &Int::from(3)), f64::INFINITY);
    assert_eq!(float_pow_int(f64::MAX, &Int::from(-3)), 0.0);
    assert_eq!(float_pow_int(f64::MIN_POSITIVE, &Int::from(3)), 0.0);
    assert_eq!(
        float_pow_int(f64::MIN_POSITIVE, &Int::from(-3)),
        f64::INFINITY
    );
    let p500 = 2.0_f64.powi(500);
    let m500 = 2.0_f64.powi(-500);
    assert_eq!(float_pow_int(p500, &Int::from(3)), f64::INFINITY);
    assert_eq!(float_pow_int(p500, &Int::from(-3)), 0.0);
    assert_eq!(float_pow_int(m500, &Int::from(3)), 0.0);
    assert_eq!(float_pow_int(m500, &Int::from(-3)), f64::INFINITY);
    assert_eq!(float_pow_int(2.0, &Int::from(-1076)), 0.0);

    // Zed numeric semantics: NaN ^ 0 == NaN (propagates NaN before exp == 0).
    let nan_pow_0 = float_pow_int(f64::NAN, &Int::zero());
    assert!(nan_pow_0.is_nan());
    assert_eq!(nan_pow_0.to_bits(), CANON_F64_NAN_BITS);
    assert!(CanonF64::new(f64::NAN).pow_int(&Int::zero()).is_nan());
    assert_eq!(float_pow_int(f64::INFINITY, &Int::zero()), 1.0);
    assert_eq!(float_pow_int(-0.0, &Int::zero()), 1.0);
    assert!(float_pow_int(f64::NAN, &Int::from(3)).is_nan());
    assert_eq!(float_pow_int(1.0, &Int::from(2).pow(200)), 1.0);
    assert_eq!(float_pow_int(-1.0, &Int::from(2).pow(200)), 1.0);
    assert_eq!(
        float_pow_int(-1.0, &Int::from(2).pow(200).add(&Int::one())),
        -1.0
    );
    assert_eq!(
        float_pow_int(0.0, &Int::from(3)).to_bits(),
        0.0_f64.to_bits()
    );
    assert_eq!(
        float_pow_int(-0.0, &Int::from(3)).to_bits(),
        (-0.0_f64).to_bits()
    );
    assert_eq!(
        float_pow_int(-0.0, &Int::from(2)).to_bits(),
        0.0_f64.to_bits()
    );
    assert_eq!(float_pow_int(0.0, &Int::from(-3)), f64::INFINITY);
    assert_eq!(float_pow_int(-0.0, &Int::from(-3)), f64::NEG_INFINITY);
    assert_eq!(float_pow_int(f64::INFINITY, &Int::from(3)), f64::INFINITY);
    assert_eq!(
        float_pow_int(f64::NEG_INFINITY, &Int::from(3)),
        f64::NEG_INFINITY
    );
    assert_eq!(
        float_pow_int(f64::NEG_INFINITY, &Int::from(-3)).to_bits(),
        (-0.0_f64).to_bits()
    );
    assert_eq!(
        float_pow_int(f64::INFINITY, &Int::from(-3)).to_bits(),
        0.0_f64.to_bits()
    );
}

#[test]
fn canon_f16_and_bf16_exhaustive_roundtrip_order_and_rounding() {
    // Exhaustively verify all 65,536 bit patterns of binary16 and bfloat16!
    for bits in 0..=u16::MAX {
        let h = CanonF16::from_bits(bits);
        let f = h.to_f32();
        let d = h.to_f64();
        assert_eq!(CanonF16::from_f32(f), h);
        assert_eq!(CanonF16::from_f64(d), h);
        if h.is_nan() {
            assert_eq!(h.to_bits(), CANON_F16_NAN_BITS);
            assert!(f.is_nan());
            assert_eq!(h.classify(), FloatClass::Nan);
            assert_eq!(h.next_up(), h);
            assert_eq!(h.next_down(), h);
        }

        let b = CanonBf16::from_bits(bits);
        let bf = b.to_f32();
        let bd = b.to_f64();
        assert_eq!(CanonBf16::from_f32(bf), b);
        assert_eq!(CanonBf16::from_f64(bd), b);
        if b.is_nan() {
            assert_eq!(b.to_bits(), CANON_BF16_NAN_BITS);
            assert!(bf.is_nan());
            assert_eq!(b.classify(), FloatClass::Nan);
            assert_eq!(b.next_up(), b);
            assert_eq!(b.next_down(), b);
        }
    }

    // Binary16 ordering, classification, stepping, and rounding.
    let f16_seq = [
        CanonF16::from_bits(0xfc00),
        CanonF16::from_bits(0xfbff),
        CanonF16::from_bits(0x8001),
        CanonF16::from_bits(0x8000),
        CanonF16::from_bits(0x0000),
        CanonF16::from_bits(0x0001),
        CanonF16::from_bits(0x3c00),
        CanonF16::from_bits(0x7bff),
        CanonF16::from_bits(0x7c00),
        CanonF16::from_bits(CANON_F16_NAN_BITS),
    ];
    for w in f16_seq.windows(2) {
        assert!(w[0] < w[1]);
        assert_eq!(w[0].partial_cmp(&w[1]), Some(Ordering::Less));
        if !w[1].is_nan() {
            assert_eq!(w[0].to_f32().total_cmp(&w[1].to_f32()), Ordering::Less);
        }
    }
    assert_eq!(f16_seq[0].classify(), FloatClass::NegInf);
    assert!(f16_seq[0].is_infinite());
    assert!(!f16_seq[0].is_finite());
    assert!(f16_seq[2].is_subnormal());
    assert_eq!(f16_seq[2].classify(), FloatClass::Subnormal);
    assert!(f16_seq[3].is_neg_zero());
    assert_eq!(f16_seq[3].classify(), FloatClass::NegZero);
    assert_eq!(f16_seq[4].classify(), FloatClass::PosZero);
    assert_eq!(f16_seq[6].classify(), FloatClass::Normal);
    assert_eq!(f16_seq[8].classify(), FloatClass::PosInf);
    assert_eq!(f16_seq[4].next_up(), f16_seq[5]);
    assert_eq!(f16_seq[3].next_up(), f16_seq[5]);
    assert_eq!(f16_seq[2].next_up(), f16_seq[3]);
    assert_eq!(f16_seq[4].next_down(), f16_seq[2]);
    assert_eq!(f16_seq[5].next_down(), f16_seq[4]);
    assert_eq!(f16_seq[0].next_down(), f16_seq[0]);
    assert_eq!(f16_seq[8].next_up(), f16_seq[8]);
    assert_eq!(f16_seq[6].next_up(), CanonF16::from_bits(0x3c01));
    assert_eq!(
        CanonF16::from_bits(0xbc00).next_down(),
        CanonF16::from_bits(0xbc01)
    );
    assert_eq!(f16_seq[6].to_string(), "1");

    assert_eq!(CanonF16::from_f32(65520.0_f32), CanonF16::from_bits(0x7c00));
    assert_eq!(CanonF16::from_f32(1e10_f32), CanonF16::from_bits(0x7c00));
    assert_eq!(CanonF16::from_f32(1e-20_f32), CanonF16::from_bits(0x0000));
    assert_eq!(
        CanonF16::from_f32(2.0_f32.powi(-25)),
        CanonF16::from_bits(0x0000)
    );
    assert_eq!(
        CanonF16::from_f32(2.0_f32.powi(-25) * 1.5),
        CanonF16::from_bits(0x0001)
    );
    assert_eq!(
        CanonF16::from_f64(2.0_f64.powi(-25)),
        CanonF16::from_bits(0x0000)
    );
    assert_eq!(
        CanonF16::from_f64(2.0_f64.powi(-25) + 2.0_f64.powi(-60)),
        CanonF16::from_bits(0x0001)
    );
    assert_eq!(CanonF16::from_f64(65520.0_f64), CanonF16::from_bits(0x7c00));
    assert_eq!(CanonF16::from_f64(1e20_f64), CanonF16::from_bits(0x7c00));
    assert_eq!(CanonF16::from_f64(1e-20_f64), CanonF16::from_bits(0x0000));
    assert_eq!(
        CanonF16::from_f64(f64::INFINITY),
        CanonF16::from_bits(0x7c00)
    );
    assert_eq!(
        CanonF16::from_f64(f64::NAN),
        CanonF16::from_bits(CANON_F16_NAN_BITS)
    );

    // Bfloat16 ordering, classification, stepping, and rounding.
    let bf_seq = [
        CanonBf16::from_bits(0xff80),
        CanonBf16::from_bits(0x8001),
        CanonBf16::from_bits(0x8000),
        CanonBf16::from_bits(0x0000),
        CanonBf16::from_bits(0x0001),
        CanonBf16::from_bits(0x3f80),
        CanonBf16::from_bits(0x7f80),
        CanonBf16::from_bits(CANON_BF16_NAN_BITS),
    ];
    for w in bf_seq.windows(2) {
        assert!(w[0] < w[1]);
        assert_eq!(w[0].partial_cmp(&w[1]), Some(Ordering::Less));
    }
    assert_eq!(bf_seq[0].classify(), FloatClass::NegInf);
    assert!(bf_seq[0].is_infinite());
    assert!(!bf_seq[0].is_finite());
    assert!(bf_seq[1].is_subnormal());
    assert_eq!(bf_seq[1].classify(), FloatClass::Subnormal);
    assert!(bf_seq[2].is_neg_zero());
    assert_eq!(bf_seq[2].classify(), FloatClass::NegZero);
    assert_eq!(bf_seq[3].classify(), FloatClass::PosZero);
    assert_eq!(bf_seq[5].classify(), FloatClass::Normal);
    assert_eq!(bf_seq[6].classify(), FloatClass::PosInf);
    assert_eq!(bf_seq[3].next_up(), bf_seq[4]);
    assert_eq!(bf_seq[1].next_up(), bf_seq[2]);
    assert_eq!(bf_seq[3].next_down(), bf_seq[1]);
    assert_eq!(bf_seq[4].next_down(), bf_seq[3]);
    assert_eq!(bf_seq[0].next_down(), bf_seq[0]);
    assert_eq!(bf_seq[6].next_up(), bf_seq[6]);
    assert_eq!(bf_seq[5].next_up(), CanonBf16::from_bits(0x3f81));
    assert_eq!(
        CanonBf16::from_bits(0xbf80).next_down(),
        CanonBf16::from_bits(0xbf81)
    );
    assert_eq!(bf_seq[5].to_string(), "1");
    assert_eq!(
        CanonBf16::from_f64(1.0 + 2.0_f64.powi(-8) * 1.5),
        CanonBf16::from_bits(0x3f81)
    );
    assert_eq!(
        CanonBf16::from_f64(2.0_f64.powi(-134)),
        CanonBf16::from_bits(0x0000)
    );
    assert_eq!(
        CanonBf16::from_f64(2.0_f64.powi(-134) + 2.0_f64.powi(-180)),
        CanonBf16::from_bits(0x0001)
    );
    assert_eq!(CanonBf16::from_f64(1e50_f64), CanonBf16::from_bits(0x7f80));
    assert_eq!(CanonBf16::from_f64(1e-50_f64), CanonBf16::from_bits(0x0000));
    assert_eq!(
        CanonBf16::from_f64(f64::INFINITY),
        CanonBf16::from_bits(0x7f80)
    );
    assert_eq!(
        CanonBf16::from_f64(f64::NAN),
        CanonBf16::from_bits(CANON_BF16_NAN_BITS)
    );

    // Double-rounding boundary tests (S1-18): converting f64 -> f32 -> f16/bf16 would
    // drop the 2^-40 sticky bit and misround ties down to even; direct f64 conversion rounds up.
    assert_eq!(
        CanonF16::from_f64(1.0 + 2.0_f64.powi(-11)),
        CanonF16::from_bits(0x3c00)
    );
    assert_eq!(
        CanonF16::from_f64(1.0 + 2.0_f64.powi(-11) + 2.0_f64.powi(-40)),
        CanonF16::from_bits(0x3c01)
    );
    assert_eq!(
        CanonBf16::from_f64(1.0 + 2.0_f64.powi(-8)),
        CanonBf16::from_bits(0x3f80)
    );
    assert_eq!(
        CanonBf16::from_f64(1.0 + 2.0_f64.powi(-8) + 2.0_f64.powi(-40)),
        CanonBf16::from_bits(0x3f81)
    );
}

#[test]
fn float_pow_int_faithful_rounding_against_exact_rat_oracle() {
    // Faithful rounding (< 1 ulp): exact value must equal actual OR lie strictly
    // between actual and an adjacent IEEE 754 f64 neighbor.
    let assert_faithful = |base: f64, exp: i32| {
        let actual = float_pow_int(base, &Int::from(exp));
        let exact = Rat::from_f64(base).unwrap().pow(exp).unwrap();
        let cmp = exact.cmp_f64(actual).unwrap();
        match cmp {
            Ordering::Equal => {}
            Ordering::Less => {
                assert_eq!(
                    exact.cmp_f64(actual.next_down()),
                    Some(Ordering::Greater),
                    "base={base} exp={exp} actual={actual} exceeded 1 ulp above exact"
                );
            }
            Ordering::Greater => {
                assert_eq!(
                    exact.cmp_f64(actual.next_up()),
                    Some(Ordering::Less),
                    "base={base} exp={exp} actual={actual} exceeded 1 ulp below exact"
                );
            }
        }
    };

    let bases = [
        0.1_f64,
        0.3_f64,
        1.1_f64,
        -1.3_f64,
        3.0_f64 / 7.0_f64,
        1.0 + 2.0_f64.powi(-20),
        1.0 - 2.0_f64.powi(-20),
        1.0_f64.next_up(),
        10.0_f64,
    ];
    for &base in &bases {
        for &exp in &[-40, -17, -7, -3, -1, 0, 1, 2, 3, 7, 17, 40] {
            assert_faithful(base, exp);
        }
    }
    // Subnormal result oracle check.
    assert_faithful(10.0_f64, -315);
    assert_faithful(10.0_f64, -320);
}
