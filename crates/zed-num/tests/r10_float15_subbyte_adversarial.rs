//! Adversarial numerical audit for Zed's 15-float and sub-byte integer type family:
//! single-step RNE vs double rounding, subnormal halfway ties (`shift == 53`),
//! signed zero vs FNUZ unsigned zero, `f8e4m3fn` saturation/NaN, `f4e2m1`/`f6*`
//! finite-only clamping, `e8m0` scale-only ties, `f128` quad arithmetic, and
//! exhaustive `i1`..`i7` / `u1`..`u7` / `t1_58` / `fp4` / `fp6` packed codecs.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_num::{
    CANON_F128_NAN_BITS, CanonE8M0, CanonF4E2M1, CanonF6E2M3, CanonF6E3M2, CanonF8E4M3,
    CanonF8E4M3Fn, CanonF8E4M3Fnuz, CanonF8E5M2, CanonF8E5M2Fnuz, CanonF16, CanonF128, CanonTf32,
    FloatFormat, Int, OverflowMode, Rat, dot_t1_58_2bit, pack_fp4_slice, pack_fp6_slice,
    pack_i1_bipolar, pack_i4_slice, pack_sub_byte_signed, pack_sub_byte_unsigned, pack_t1_58_2bit,
    pack_t1_58_base3, round_f64_by_format_tag, round_int_by_format_tag, round_rat_by_format_tag,
    unpack_fp4_slice, unpack_fp6_slice, unpack_i1_bipolar, unpack_i4_slice, unpack_sub_byte_signed,
    unpack_sub_byte_unsigned, unpack_t1_58_2bit, unpack_t1_58_base3, xnor_popcount_dot_i1,
};

type TestRes = Result<(), Box<dyn Error>>;

fn mk_rat(num: i128, den: i128) -> Result<Rat, Box<dyn Error>> {
    Ok(Rat::new(Int::from(num), Int::from(den))?)
}

#[test]
fn single_step_rne_beats_double_rounding_across_low_formats() -> TestRes {
    // Double-rounding trap for f4e2m1: halfway between 1.5 (0x3, odd) and 2.0 (0x4, even) is 1.75.
    // r = 1.75 - 2^-60 < 1.75 strictly -> single-step RNE MUST produce 1.5, whereas f64(r) == 1.75 -> 2.0!
    let den: i128 = 1i128 << 60;
    let trap_f4 = mk_rat((7i128 << 58) - 1, den)?;
    let f64_double = FloatFormat::F4E2M1.round_f64(trap_f4.to_f64_rne(), OverflowMode::Saturate);
    assert_eq!(
        f64_double, 2.0,
        "negative control: f64 double-rounds trap to 2.0"
    );
    assert_eq!(
        round_rat_by_format_tag(&trap_f4, FloatFormat::F4E2M1.tag()),
        Some(1.5)
    );

    // Same trap for f8e4m3fn: halfway between 1.125 (0x39, odd) and 1.25 (0x3a, even) is 1.1875.
    let trap_f8 = mk_rat((19i128 << 56) - 1, den)?;
    assert_eq!(
        FloatFormat::F8E4M3Fn.round_f64(trap_f8.to_f64_rne(), OverflowMode::NonSaturate),
        1.25,
        "negative control: f64 double-rounds f8 trap to 1.25"
    );
    assert_eq!(
        round_rat_by_format_tag(&trap_f8, FloatFormat::F8E4M3Fn.tag()),
        Some(1.125)
    );

    // Same trap for f16: halfway between 1.0 + 2^-10 (odd) and 1.0 + 2^-9 (even) is 1.0 + 3*2^-11.
    let trap_f16 = mk_rat((2051i128 << 49) - 1, den)?;
    let want_f16 = 1.0 + 2.0_f64.powi(-10);
    assert_ne!(
        CanonF16::from_f64(trap_f16.to_f64_rne()).to_f64(),
        want_f16,
        "negative control: f64 double-rounds f16 trap"
    );
    assert_eq!(
        round_rat_by_format_tag(&trap_f16, FloatFormat::F16.tag()),
        Some(want_f16)
    );

    // Single-step Int rounding for bf16 (8-bit significand: odd 129*2^51 vs even 130*2^51).
    // (259 << 50) - 1 = 129.5*2^51 - 1 rounds UP in f64 to 129.5*2^51 then to 130*2^51 (double rounding!),
    // whereas single-step RNE MUST round directly to 129*2^51!
    let big_trap = Int::from((259i128 << 50) - 1i128);
    let f64_dbl_bf16 = FloatFormat::Bf16.round_f64(
        zed_num::int_to_f64_round(&big_trap),
        OverflowMode::NonSaturate,
    );
    assert_eq!(
        f64_dbl_bf16,
        130.0_f64 * 2.0_f64.powi(51),
        "negative control: f64 double-rounds bf16"
    );
    let bf16_direct = round_int_by_format_tag(&big_trap, FloatFormat::Bf16.tag());
    assert_eq!(bf16_direct, Some(129.0_f64 * 2.0_f64.powi(51)));

    check_subnormal_shift53_ties();
    Ok(())
}

fn check_subnormal_shift53_ties() {
    for (fmt, half_exp, min_sub) in [
        (FloatFormat::F16, -25, 2.0_f64.powi(-24)),
        (FloatFormat::Bf16, -134, 2.0_f64.powi(-133)),
        (FloatFormat::F8E4M3, -10, 2.0_f64.powi(-9)),
        (FloatFormat::F8E4M3Fn, -10, 2.0_f64.powi(-9)),
        (FloatFormat::F8E4M3Fnuz, -11, 2.0_f64.powi(-10)),
        (FloatFormat::F8E5M2, -17, 2.0_f64.powi(-16)),
        (FloatFormat::F8E5M2Fnuz, -18, 2.0_f64.powi(-17)),
        (FloatFormat::F6E2M3, -4, 2.0_f64.powi(-3)),
        (FloatFormat::F6E3M2, -5, 2.0_f64.powi(-4)),
        (FloatFormat::F4E2M1, -2, 0.5),
    ] {
        let half = 2.0_f64.powi(half_exp);
        let above = f64::from_bits(half.to_bits() + 1);
        assert_eq!(
            fmt.round_f64(half, OverflowMode::NonSaturate),
            0.0,
            "{fmt:?} exact subnormal tie must round to even (0.0)"
        );
        assert_eq!(
            fmt.round_f64(above, OverflowMode::NonSaturate),
            min_sub,
            "{fmt:?} strictly above subnormal tie must round to min subnormal"
        );
    }
}

#[test]
fn all_15_formats_special_values_signed_zero_fnuz_nan_saturation() {
    assert_eq!(FloatFormat::ALL.len(), 15);
    assert_eq!(FloatFormat::F128.spec().canon_nan_bits, CANON_F128_NAN_BITS);

    // f8e4m3fn: no Inf, 0x7f/0xff are NaN -> canonical 0x7f, max finite is +/-448.0.
    assert!(CanonF8E4M3Fn::from_bits(0x7f).is_nan());
    assert!(CanonF8E4M3Fn::from_bits(0xff).is_nan());
    assert_eq!(CanonF8E4M3Fn::from_bits(0xff).to_bits(), 0x7f);
    assert_eq!(CanonF8E4M3Fn::from_bits(0x7e).to_f64(), 448.0);
    assert_eq!(CanonF8E4M3Fn::from_bits(0xfe).to_f64(), -448.0);
    assert_eq!(CanonF8E4M3Fn::from_f64(f64::INFINITY).to_bits(), 0x7f);
    assert_eq!(
        CanonF8E4M3Fn::from_f64_sat(f64::NEG_INFINITY).to_bits(),
        0xfe
    );
    assert_eq!(CanonF8E4M3Fn::from_f64(-0.0).to_bits(), 0x80);

    // FNUZ formats: 0x80 is canonical NaN, -0.0 MUST collapse to unsigned +0.0 (0x00).
    assert!(CanonF8E4M3Fnuz::from_bits(0x80).is_nan());
    assert_eq!(CanonF8E4M3Fnuz::from_f64(-0.0).to_bits(), 0x00);
    assert_eq!(CanonF8E4M3Fnuz::from_f64(-1e-30).to_bits(), 0x00);
    assert_eq!(CanonF8E4M3Fnuz::from_f64(f64::INFINITY).to_bits(), 0x80);
    assert_eq!(CanonF8E4M3Fnuz::from_f64_sat(-1000.0).to_bits(), 0xff);
    assert_eq!(CanonF8E4M3Fnuz::from_bits(0x7f).to_f64(), 240.0);

    assert!(CanonF8E5M2Fnuz::from_bits(0x80).is_nan());
    assert_eq!(CanonF8E5M2Fnuz::from_f64(-0.0).to_bits(), 0x00);
    assert_eq!(CanonF8E5M2Fnuz::from_f64(-1e-30).to_bits(), 0x00);
    assert_eq!(CanonF8E5M2Fnuz::from_f64(f64::INFINITY).to_bits(), 0x80);
    assert_eq!(CanonF8E5M2Fnuz::from_f64_sat(1e9).to_bits(), 0x7f);

    // Standard IEEE FP8 formats retain Inf and signed zero.
    assert_eq!(CanonF8E4M3::from_f64(-0.0).to_bits(), 0x80);
    assert!(CanonF8E4M3::from_f64(f64::INFINITY).to_f64().is_infinite());
    assert_eq!(CanonF8E5M2::from_f64(-0.0).to_bits(), 0x80);
    assert_eq!(CanonF8E5M2::from_f64(f64::NEG_INFINITY).to_bits(), 0xfc);

    // Finite-only OCP MX FP4/FP6 formats: no Inf, no NaN, signed zero preserved, clamp on overflow.
    assert_eq!(CanonF4E2M1::from_f64(-0.0).to_bits(), 0x8);
    assert_eq!(CanonF4E2M1::from_f64(999.0).to_f64(), 6.0);
    assert_eq!(CanonF4E2M1::from_f64(-999.0).to_f64(), -6.0);
    assert_eq!(
        FloatFormat::F4E2M1.encode_f64_bits(f64::NAN, OverflowMode::Saturate),
        0
    );
    assert_eq!(CanonF6E2M3::from_f64(999.0).to_f64(), 7.5);
    assert_eq!(CanonF6E3M2::from_f64(-999.0).to_f64(), -28.0);

    // E8M0 scale-only: power-of-two ties-to-even, negative -> NaN (0xff), zero -> 0xff / sat 0x00.
    assert_eq!(CanonE8M0::from_f64(-1.0).to_bits(), 0xff);
    assert_eq!(CanonE8M0::from_f64(0.0).to_bits(), 0xff);
    assert_eq!(CanonE8M0::from_f64(-0.0).to_bits(), 0xff);
    assert_eq!(CanonE8M0::from_f64_sat(0.0).to_bits(), 0x00);
    assert_eq!(CanonE8M0::from_f64_sat(-0.0).to_bits(), 0x00);
    assert_eq!(CanonE8M0::from_f64_sat(f64::INFINITY).to_bits(), 0xfe);
    assert_eq!(CanonE8M0::from_f64(1.5).to_bits(), 128);
    assert_eq!(CanonE8M0::from_f64(3.0).to_bits(), 128);
    assert_eq!(CanonE8M0::from_f64(0.75 * 2.0_f64.powi(-126)).to_bits(), 0);
    assert_eq!(
        CanonE8M0::from_f64(f64::from(f32::from_bits(0x0060_0001))).to_bits(),
        1
    );

    // TF32 and F128 spot checks (subnormals, signed zero, arithmetic).
    assert_eq!(CanonTf32::from_f64(-0.0).to_bits(), 0x4_0000);
    assert_eq!(CanonF128::from_f64(-0.0).to_bits(), 1u128 << 127);
    let q_sum = CanonF128::from_f64(1.0) + CanonF128::from_f64(2.0_f64.powi(-80));
    assert_eq!(
        (q_sum - CanonF128::from_f64(1.0)).to_f64(),
        2.0_f64.powi(-80)
    );
    assert_eq!(
        round_f64_by_format_tag(f64::NAN, FloatFormat::F128.tag()).map(f64::is_nan),
        Some(true)
    );
    assert_eq!(round_f64_by_format_tag(1.0, 255), None);
}

#[test]
fn sub_byte_integers_i1_to_i7_u1_to_u7_t1_58_packed_bit_exact() -> TestRes {
    for width in 1u8..=7u8 {
        let min_s = -(1i16 << (width - 1));
        let max_s = (1i16 << (width - 1)) - 1;
        let all_signed: Vec<i16> = (min_s..=max_s).collect();
        for len in [0usize, 1, 3, 7, 8, 13, 33] {
            let input: Vec<i16> = (0..len).map(|i| all_signed[i % all_signed.len()]).collect();
            let packed = pack_sub_byte_signed(width, &input).unwrap_or_default();
            assert_eq!(unpack_sub_byte_signed(width, &packed, len), Ok(input));
        }

        let max_u = (1u16 << width) - 1;
        let all_unsigned: Vec<u16> = (0..=max_u).collect();
        for len in [0usize, 1, 3, 7, 8, 13, 33] {
            let input: Vec<u16> = (0..len)
                .map(|i| all_unsigned[i % all_unsigned.len()])
                .collect();
            let packed = pack_sub_byte_unsigned(width, &input).unwrap_or_default();
            assert_eq!(unpack_sub_byte_unsigned(width, &packed, len), Ok(input));
        }
    }

    // Bipolar i1 XNOR-popcount, i4 nibble, t1_58 2-bit & base-3, fp4, fp6.
    let bip_a: Vec<i8> = (0..37).map(|i| if (i % 3) == 0 { -1 } else { 1 }).collect();
    let bip_b: Vec<i8> = (0..37).map(|i| if (i & 1) == 0 { 1 } else { -1 }).collect();
    let pa = pack_i1_bipolar(&bip_a).unwrap_or_default();
    let pb = pack_i1_bipolar(&bip_b).unwrap_or_default();
    assert_eq!(unpack_i1_bipolar(&pa, bip_a.len()), Ok(bip_a.clone()));
    let want_dot: i64 = bip_a
        .iter()
        .zip(&bip_b)
        .map(|(&a, &b)| i64::from(a) * i64::from(b))
        .sum();
    assert_eq!(xnor_popcount_dot_i1(&pa, &pb, bip_a.len()), Ok(want_dot));

    let i4_in: Vec<i8> = (-8..=7).collect();
    let p4 = pack_i4_slice(&i4_in).unwrap_or_default();
    assert_eq!(unpack_i4_slice(&p4, i4_in.len()), Ok(i4_in));

    let trits: Vec<i8> = vec![-1, 0, 1, 1, -1, 0, -1, 1, 0, 1, -1];
    let acts: Vec<i32> = vec![10, 20, -3, 7, 5, 11, -2, 4, 9, -6, 8];
    let pt2 = pack_t1_58_2bit(&trits).unwrap_or_default();
    assert_eq!(unpack_t1_58_2bit(&pt2, trits.len()), Ok(trits.clone()));
    let want_tdot: i64 = trits
        .iter()
        .zip(&acts)
        .map(|(&t, &a)| i64::from(t) * i64::from(a))
        .sum();
    assert_eq!(dot_t1_58_2bit(&pt2, &acts), Ok(want_tdot));
    let pt3 = pack_t1_58_base3(&trits).unwrap_or_default();
    assert_eq!(unpack_t1_58_base3(&pt3, trits.len()), Ok(trits));

    let fp4_raw: Vec<u8> = (0u8..16)
        .map(|b| CanonF4E2M1::from_bits(b).to_bits())
        .collect();
    let pfp4 = pack_fp4_slice(&fp4_raw).unwrap_or_default();
    assert_eq!(unpack_fp4_slice(&pfp4, fp4_raw.len()), Ok(fp4_raw));

    let fp6_raw: Vec<u8> = (0u8..64)
        .map(|b| CanonF6E2M3::from_bits(b).to_bits())
        .collect();
    let pfp6 = pack_fp6_slice(&fp6_raw).unwrap_or_default();
    assert_eq!(unpack_fp6_slice(&pfp6, fp6_raw.len()), Ok(fp6_raw));

    // Negative controls: invalid widths and truncated buffers fail closed.
    assert!(pack_sub_byte_signed(0, &[0]).is_err());
    assert!(pack_sub_byte_signed(9, &[0]).is_err());
    assert!(pack_sub_byte_unsigned(0, &[0]).is_err());
    assert!(unpack_sub_byte_signed(5, &[0u8], 4).is_err());
    assert!(unpack_fp4_slice(&[0u8], 5).is_err());
    assert!(unpack_fp6_slice(&[0u8], 3).is_err());
    Ok(())
}
