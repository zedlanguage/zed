//! Soundness edge-case closure (IEEE 754 `f128` subnormal carry, OCP MX `e8m0`
//! subnormal/NaN, total-order key round-trips, `packed_int` short-buffer refusals,
//! `Rat`-to-float overflow/underflow) and Core-0 Hardware-PMU `1x -> 8x` scaling
//! with fail-closed negative controls.

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_num::{
    CANON_E8M0_NAN_BITS, CanonE8M0, CanonF4E2M1, CanonF6E2M3, CanonF6E3M2, CanonF8E4M3,
    CanonF8E4M3Fn, CanonF8E4M3Fnuz, CanonF8E5M2, CanonF8E5M2Fnuz, CanonF128, FloatFormat, Int,
    NumError, OverflowMode, Rat, dot_t1_58_2bit, pack_sub_byte_signed, pack_t1_58_2bit,
    unpack_i1_bipolar, unpack_sub_byte_signed, unpack_sub_byte_unsigned, unpack_t1_58_2bit,
    unpack_t1_58_base3,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn f128_subnormal_carry_to_normal_and_rat_float_overflow_underflow() {
    // IEEE 754 binary128: largest subnormal (exp=0, frac=2^112 - 1) + min subnormal (1)
    // must carry across the subnormal/normal boundary into min normal (exp=1, frac=0).
    let max_sub = CanonF128::from_bits((1u128 << 112) - 1);
    let min_sub = CanonF128::from_bits(1u128);
    let min_norm = CanonF128::from_bits(1u128 << 112);
    assert_eq!(max_sub + min_sub, min_norm);

    // Subnormal multiplication carry into min normal:
    // (2^-16382 * (1 - 2^-112)) * (1 + 2^-111) rounds to min normal.
    let one_plus = CanonF128::from_bits((16383u128 << 112) | 1u128);
    let carried = max_sub * one_plus;
    assert_eq!(carried.to_bits(), min_norm.to_bits());

    // Exact Rat -> f64 / f32 overflow (e > e_max) and deep underflow (e < e_min - prec).
    let huge = Rat::from_int(Int::from(2).pow(2000));
    assert!(huge.to_f64_rne().is_infinite() && huge.to_f64_rne().is_sign_positive());
    assert!(huge.to_f32_rne().is_infinite() && huge.to_f32_rne().is_sign_positive());

    let tiny = Rat::new(Int::one(), Int::from(2).pow(2000)).unwrap();
    assert_eq!(tiny.to_f64_rne(), 0.0);
    assert_eq!(tiny.to_f32_rne(), 0.0);
}

#[test]
fn ocp_mx_e8m0_subnormal_nan_and_low_float_order_keys_and_try_from() {
    // E8M0 from subnormal f64 max_abs (hits subnormal normalization path) and non-finite inputs.
    let sub_f64 = f64::from_bits(1u64 << 20);
    let scale_sub = CanonE8M0::from_max_abs_ocp_mx(sub_f64, FloatFormat::F4E2M1);
    assert!(!scale_sub.is_nan());
    assert_eq!(
        CanonE8M0::from_max_abs_ocp_mx(f64::NAN, FloatFormat::F4E2M1).to_bits(),
        CANON_E8M0_NAN_BITS
    );
    assert_eq!(
        CanonE8M0::from_max_abs_ocp_mx(f64::INFINITY, FloatFormat::F4E2M1).to_bits(),
        CANON_E8M0_NAN_BITS
    );

    // Total-order key round-trips across E8M0, positive FNUZ, and negative standard formats.
    for bits in [0u8, 1, 127, 254, 255] {
        let e = CanonE8M0::from_bits(bits);
        assert_eq!(CanonE8M0::from_total_order_key(e.total_order_key()), e);
    }
    for bits in [0x00u8, 0x38, 0x7f, 0x81, 0xff] {
        let fnuz = CanonF8E4M3Fnuz::from_bits(bits);
        assert_eq!(
            CanonF8E4M3Fnuz::from_total_order_key(fnuz.total_order_key()),
            fnuz
        );
        let fnuz5 = CanonF8E5M2Fnuz::from_bits(bits);
        assert_eq!(
            CanonF8E5M2Fnuz::from_total_order_key(fnuz5.total_order_key()),
            fnuz5
        );
        let std_fn = CanonF8E4M3Fn::from_bits(bits);
        assert_eq!(
            CanonF8E4M3Fn::from_total_order_key(std_fn.total_order_key()),
            std_fn
        );
    }
    let neg_f4 = CanonF4E2M1::from_f64(-3.5);
    assert_eq!(
        CanonF4E2M1::from_total_order_key(neg_f4.total_order_key()),
        neg_f4
    );
    let neg_f6 = CanonF6E3M2::from_f64(-12.0);
    assert_eq!(
        CanonF6E3M2::from_total_order_key(neg_f6.total_order_key()),
        neg_f6
    );

    // try_from_f64 None/Some paths across all low-float wrappers.
    let sat = OverflowMode::Saturate;
    assert!(CanonF8E4M3::try_from_f64(1.5, sat).is_some());
    assert!(CanonF8E5M2::try_from_f64(1.5, sat).is_some());
    assert!(CanonF8E4M3Fn::try_from_f64(1.5, sat).is_some());
    assert!(CanonF8E4M3Fnuz::try_from_f64(1.5, sat).is_some());
    assert!(CanonF8E5M2Fnuz::try_from_f64(1.5, sat).is_some());
    assert!(CanonF6E2M3::try_from_f64(f64::NAN, sat).is_none());
    assert!(CanonF6E3M2::try_from_f64(f64::NAN, sat).is_none());
    assert!(CanonF4E2M1::try_from_f64(f64::NAN, sat).is_none());
    assert!(CanonE8M0::try_from_f64(2.0, sat).is_some());
    assert!(CanonE8M0::try_from_f64(-1.0, sat).is_some());
}

#[test]
fn packed_int_short_buffer_refusals_return_out_of_range() {
    assert_eq!(unpack_sub_byte_signed(3, &[], 4), Err(NumError::OutOfRange));
    assert_eq!(
        unpack_sub_byte_unsigned(5, &[0u8], 4),
        Err(NumError::OutOfRange)
    );
    assert_eq!(unpack_i1_bipolar(&[], 1), Err(NumError::OutOfRange));
    assert_eq!(unpack_t1_58_2bit(&[], 1), Err(NumError::OutOfRange));
    assert_eq!(dot_t1_58_2bit(&[], &[1, 2]), Err(NumError::OutOfRange));
    assert_eq!(unpack_t1_58_base3(&[], 1), Err(NumError::OutOfRange));
}

#[test]
fn pmu_f128_and_packed_int_scaling_with_negative_controls() {
    let f128_rep = check_scaling(
        "zed_num_f128_soft_arith_zero_alloc",
        256,
        2048,
        |n| n,
        |&n| {
            let mut acc = CanonF128::from_f64(1.25);
            let step = CanonF128::from_f64(0.0625);
            for _ in 0..n {
                acc = acc + step;
            }
            black_box(acc.to_bits())
        },
    )
    .expect("f128 zero-alloc 1x->8x scaling must pass");
    f128_rep
        .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .expect("f128 must scale linearly");
    f128_rep
        .assert_bytes(BytesExpectation::ExpectZero)
        .expect("f128 arithmetic must allocate 0 B");
    assert!(f128_rep.work_ratio <= PREFERRED_RATIO);

    let dot_rep = check_scaling(
        "zed_num_t1_58_dot_zero_alloc",
        1024,
        8192,
        |n| {
            let w = pack_t1_58_2bit(&[1i8, 0, -1, 1].repeat(n / 4)).unwrap();
            let a = [3i32, -2, 5, 7].repeat(n / 4);
            (w, a)
        },
        |(w, a)| black_box(dot_t1_58_2bit(w, a).unwrap()),
    )
    .expect("t1_58 2-bit dot zero-alloc 1x->8x scaling must pass");
    dot_rep
        .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .expect("t1_58 dot must scale linearly");
    dot_rep
        .assert_bytes(BytesExpectation::ExpectZero)
        .expect("t1_58 dot must allocate 0 B");
    assert!(dot_rep.work_ratio <= PREFERRED_RATIO);

    let pack_rep = check_scaling_allocating(
        "zed_num_sub_byte_pack_unpack_alloc",
        1024,
        8192,
        |n| -> Vec<i16> { (0..n).map(|i| ((i % 7) as i16) - 3).collect() },
        |vals| {
            let packed = pack_sub_byte_signed(4, vals).unwrap();
            let unpacked = unpack_sub_byte_signed(4, &packed, vals.len()).unwrap();
            black_box(unpacked.len())
        },
    )
    .expect("sub-byte pack/unpack 1x->8x scaling must pass");
    pack_rep
        .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .expect("sub-byte pack/unpack must scale linearly");
    pack_rep
        .assert_bytes(BytesExpectation::MustAllocate)
        .expect("sub-byte pack/unpack must allocate linearly");

    eprintln!(
        "[audit_zed_num_cov95_pmu] f128={:.2}x ({:?}) t1_58_dot={:.2}x ({:?}) pack={:.2}x (bytes={:.2}x)",
        f128_rep.work_ratio,
        f128_rep.metric,
        dot_rep.work_ratio,
        dot_rep.metric,
        pack_rep.work_ratio,
        pack_rep.bytes_ratio.unwrap_or(0.0),
    );

    // Negative control 1: quadratic O(n^2) work must fail closed with SuperlinearWork.
    let quad_err = check_scaling(
        "zed_num_neg_ctrl_quadratic",
        64,
        512,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    )
    .expect_err("quadratic negative control must fail closed");
    assert!(matches!(quad_err, BenchError::WorkLimitExceeded { .. }));

    // Negative control 2: unexpected heap allocation under ExpectZero must fail closed.
    let alloc_rep = check_scaling(
        "zed_num_neg_ctrl_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )
    .expect("allocating loop itself is O(n) work");
    let alloc_err = alloc_rep
        .assert_bytes(BytesExpectation::ExpectZero)
        .expect_err("unexpected allocation negative control must fail closed");
    assert!(matches!(alloc_err, BenchError::UnexpectedAllocation { .. }));
}
