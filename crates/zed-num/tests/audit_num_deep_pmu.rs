//! Deep adversarial numerical soundness, all-15-FloatFormat OCP-MX, sub-byte
//! `IntWidth`, and hardware-PMU `1x -> 8x` scaling + negative-control suite
//! for `zed-num`.

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_num::{
    CanonE8M0, CanonF4E2M1, CanonF8E4M3Fn, CanonF32, CanonF64, FloatClass, FloatFormat, Int,
    IntWidth, NumError, OverflowMode, Rat, ceil_div, crt, crt_many, egcd, floor_div,
    pack_sub_byte_signed, pack_sub_byte_unsigned, pack_t1_58_2bit, unpack_sub_byte_signed,
    unpack_sub_byte_unsigned, unpack_t1_58_2bit,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn int_i64_min_and_euclidean_div_mod_soundness() {
    let min = Int::from(i64::MIN);
    let neg_min = min.neg();
    assert!(neg_min.is_positive());
    assert_eq!(min.abs(), neg_min);
    assert_eq!(neg_min.neg(), min);
    assert_eq!(min.sub(&Int::one()).add(&Int::one()), min);
    assert_eq!(min.bit_len(), 64);

    // Euclidean div/mod invariants: a == q * b + r, 0 <= r < |b| for all signs.
    let dividends = [
        Int::from(i64::MIN),
        Int::from(i64::MIN).sub(&Int::from(17)),
        Int::from(-13),
        Int::from(-1),
        Int::zero(),
        Int::from(1),
        Int::from(13),
        Int::from(i64::MAX),
        Int::from(i64::MAX).add(&Int::from(17)),
    ];
    let divisors = [
        Int::from(i64::MIN),
        Int::from(-7),
        Int::from(-1),
        Int::from(1),
        Int::from(7),
        Int::from(i64::MAX),
    ];
    for a in &dividends {
        assert_eq!(a.div_euclid(&Int::zero()), Err(NumError::DivisionByZero));
        assert_eq!(a.rem_euclid(&Int::zero()), Err(NumError::DivisionByZero));
        assert_eq!(floor_div(a, &Int::zero()), Err(NumError::DivisionByZero));
        assert_eq!(ceil_div(a, &Int::zero()), Err(NumError::DivisionByZero));
        for b in &divisors {
            let q = a.div_euclid(b).expect("nonzero divisor");
            let r = a.rem_euclid(b).expect("nonzero divisor");
            assert!(!r.is_negative(), "rem_euclid must be >= 0 for {a} / {b}");
            assert!(r < b.abs(), "rem_euclid must be < |b| for {a} / {b}");
            assert_eq!(q.mul(b).add(&r), *a, "a == q*b + r for {a} / {b}");

            let (g, x, y) = egcd(a, b);
            assert!(!g.is_negative());
            assert_eq!(a.mul(&x).add(&b.mul(&y)), g);
        }
    }

    // CRT refusal and permutation invariance.
    assert_eq!(
        crt(
            &Int::from(1),
            &Int::zero(),
            &Int::from(2),
            &Int::from(3),
            64
        ),
        Err(NumError::NonPositiveModulus)
    );
    assert_eq!(
        crt(
            &Int::from(1),
            &Int::from(-4),
            &Int::from(2),
            &Int::from(3),
            64
        ),
        Err(NumError::NonPositiveModulus)
    );
    let c1 = vec![
        (Int::from(2), Int::from(3)),
        (Int::from(3), Int::from(5)),
        (Int::from(2), Int::from(7)),
    ];
    let c2 = vec![c1[2].clone(), c1[0].clone(), c1[1].clone()];
    assert_eq!(crt_many(&c1, 64), crt_many(&c2, 64));
    assert_eq!(crt_many(&c1, 64), Ok(Some((Int::from(23), Int::from(105)))));
    assert_eq!(
        crt_many(&c1, 4),
        Err(NumError::ModulusOverflow { max_bits: 4 })
    );
}

#[test]
fn all_15_float_formats_ocp_mx_nan_inf_sat_and_total_order() {
    let all_formats = [
        FloatFormat::F128,
        FloatFormat::F64,
        FloatFormat::F32,
        FloatFormat::Tf32,
        FloatFormat::F16,
        FloatFormat::Bf16,
        FloatFormat::F8E5M2,
        FloatFormat::F8E5M2Fnuz,
        FloatFormat::F8E4M3,
        FloatFormat::F8E4M3Fn,
        FloatFormat::F8E4M3Fnuz,
        FloatFormat::F6E3M2,
        FloatFormat::F6E2M3,
        FloatFormat::F4E2M1,
        FloatFormat::E8M0,
    ];
    assert_eq!(all_formats.len(), 15);

    let half = Rat::new(Int::one(), Int::from(2)).expect("1/2");
    for fmt in all_formats {
        let spec = fmt.spec();
        let (lo_k, hi_k) = fmt.non_nan_key_bounds();
        assert!(lo_k <= hi_k, "ordered bounds for {fmt:?}");

        // Saturated huge magnitude must be finite for every format with finite values.
        let sat_pos = fmt.encode_f64_bits(1e300, OverflowMode::Saturate);
        let sat_val = fmt.decode_bits_to_f64(sat_pos);
        assert!(
            sat_val.is_finite(),
            "saturate overflow must be finite for {fmt:?}, got {sat_val}"
        );

        // Single-step RNE round_rat(1/2) must decode to 0.5 exactly on all 15 formats.
        let r_half = fmt.round_rat(&half, OverflowMode::Saturate);
        assert_eq!(r_half, 0.5, "1/2 must be exact in {fmt:?}");

        // NaN handling respects spec.has_nan.
        let nan_out = fmt.round_f64(f64::NAN, OverflowMode::NonSaturate);
        assert!(nan_out.is_nan(), "NaN round_f64 must stay NaN for {fmt:?}");

        // Subnormal / zero round-trip sanity for signed formats.
        if fmt != FloatFormat::E8M0 {
            let pz = fmt.encode_f64_bits(0.0, OverflowMode::NonSaturate);
            let nz = fmt.encode_f64_bits(-0.0, OverflowMode::NonSaturate);
            assert_eq!(fmt.decode_bits_to_f64(pz), 0.0);
            assert_eq!(fmt.decode_bits_to_f64(nz), 0.0);
            if fmt.is_fnuz() {
                assert_eq!(pz, nz, "FNUZ has unsigned zero only");
            } else {
                assert!(
                    fmt.total_order_key(nz) < fmt.total_order_key(pz),
                    "-0.0 must precede +0.0 in totalOrder for {fmt:?}"
                );
            }
            if !spec.has_inf {
                let non_sat_big = fmt.encode_f64_bits(1e300, OverflowMode::NonSaturate);
                assert!(
                    !fmt.decode_bits_to_f64(non_sat_big).is_infinite(),
                    "{fmt:?} has no Inf"
                );
            }
        }
    }

    // IEEE 754 totalOrder & NaN payload canonicalization on CanonF64 / CanonF32.
    let qnan1 = CanonF64::from_bits(0x7ff8_0000_0000_0001);
    let qnan2 = CanonF64::from_bits(0xfff8_1234_5678_9abc);
    assert_eq!(qnan1, qnan2);
    assert_eq!(qnan1.classify(), FloatClass::Nan);
    assert!(CanonF64::new(-0.0) < CanonF64::new(0.0));
    assert!(CanonF32::new(-0.0) < CanonF32::new(0.0));
    assert_eq!(
        CanonE8M0::from_exponent(0).map(CanonE8M0::to_f64),
        Some(1.0)
    );
}

#[test]
fn int_width_full_spectrum_and_sub_byte_codecs() {
    for n in 1u8..=128 {
        let s = IntWidth::Signed(n);
        let u = IntWidth::Unsigned(n);
        assert_eq!(IntWidth::parse(&s.canonical_name()), Some(s));
        assert_eq!(IntWidth::parse(&u.canonical_name()), Some(u));
        let (slo, shi) = s.bounds();
        let (ulo, uhi) = u.bounds();
        assert!(s.contains(&slo) && s.contains(&shi));
        assert!(!s.contains(&slo.sub(&Int::one())) && !s.contains(&shi.add(&Int::one())));
        assert!(u.contains(&ulo) && u.contains(&uhi));
        assert!(!u.contains(&Int::from(-1)) && !u.contains(&uhi.add(&Int::one())));
        assert!(s.packed_bytes(16) >= 2);
        assert!(u.packed_bytes(16) >= 2);
    }

    assert_eq!(
        IntWidth::tightest_for_bounds(&Int::from(-1), &Int::from(1)),
        Some(IntWidth::TernaryT158)
    );
    let t_vals: Vec<i8> = vec![-1, 0, 1, -1, 1, 0, 0, -1, 1];
    let t_packed = pack_t1_58_2bit(&t_vals).expect("pack t1_58");
    assert_eq!(unpack_t1_58_2bit(&t_packed, t_vals.len()), Ok(t_vals));

    for bits in 2u8..=7 {
        let max_u = (1u16 << bits) - 1;
        let u_in: Vec<u16> = (0..=max_u).collect();
        let u_pack = pack_sub_byte_unsigned(bits, &u_in).expect("pack unsigned");
        assert_eq!(
            unpack_sub_byte_unsigned(bits, &u_pack, u_in.len()),
            Ok(u_in)
        );

        let min_s = -(1i16 << (bits - 1));
        let max_s = (1i16 << (bits - 1)) - 1;
        let s_in: Vec<i16> = (min_s..=max_s).collect();
        let s_pack = pack_sub_byte_signed(bits, &s_in).expect("pack signed");
        assert_eq!(unpack_sub_byte_signed(bits, &s_pack, s_in.len()), Ok(s_in));
    }
}

#[test]
fn num_deep_pmu_scaling_and_negative_controls() -> Result<(), Box<dyn std::error::Error>> {
    // 1. Low-float OCP-MX encode/decode batch: strictly zero-alloc, linear O(n).
    let lf_rep = check_scaling(
        "low_float_ocp_mx_batch_4096_to_32768",
        4096,
        5,
        |n| {
            (0..n)
                .map(|i| ((i as f64) * 0.125) - ((n as f64) * 0.0625))
                .collect::<Vec<f64>>()
        },
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                let e8 = CanonF8E4M3Fn::from_f64_sat(x);
                let e4 = CanonF4E2M1::from_f64_sat(x);
                acc = acc.wrapping_add(e8.to_f64().to_bits() ^ e4.to_f64().to_bits());
            }
            black_box(acc)
        },
    )?;
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        lf_rep.name,
        lf_rep.work_ratio,
        lf_rep.work_small,
        lf_rep.work_large,
        lf_rep.bytes_ratio,
        lf_rep.bytes_small,
        lf_rep.bytes_large,
        lf_rep.metric
    );
    lf_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    lf_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(lf_rep.work_ratio <= PREFERRED_RATIO);

    // 2. Wide BigInt arithmetic batch: linear O(n) work & bytes, MustAllocate.
    let big_rep = check_scaling_allocating(
        "bigint_euclid_arith_batch_512_to_4096",
        512,
        5,
        |n| {
            let base = Int::pow2(192);
            let pairs: Vec<(Int, Int)> = (0..n)
                .map(|i| {
                    let a = base.add(&Int::from((i as i64) * 97 + 13));
                    let b = Int::pow2(96).add(&Int::from((i as i64) * 19 + 5));
                    (a, b)
                })
                .collect();
            pairs
        },
        |pairs| {
            let mut acc = 0u64;
            for (a, b) in pairs {
                let q = a.div_euclid(b).unwrap_or_default();
                let r = a.rem_euclid(b).unwrap_or_default();
                acc = acc.wrapping_add(q.bit_len() ^ r.bit_len());
            }
            black_box(acc)
        },
    )?;
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        big_rep.name,
        big_rep.work_ratio,
        big_rep.work_small,
        big_rep.work_large,
        big_rep.bytes_ratio,
        big_rep.bytes_small,
        big_rep.bytes_large,
        big_rep.metric
    );
    big_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    big_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(big_rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = big_rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO);
    }

    // 3. Fail-closed negative controls: quadratic work & unexpected allocation.
    let quad = check_scaling(
        "num_deep_quadratic_neg_ctrl",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "num_deep_expect_zero_neg_ctrl",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
