//! Deep adversarial domain soundness, float-interval outward rounding,
//! congruence/bitwise transfers, widen/narrow monotonicity, and hardware-PMU
//! `1x -> 8x` scaling + negative-control suite for `zed-domains`.

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_domains::{
    Bound, CmpOp, Congruence, FiniteSet, FloatInterval, FormatFloatInterval, IntDomain, Interval,
    narrow_float_cmp_const,
};
use zed_num::{CanonF64, FloatFormat, Int, OverflowMode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn iv_i64(lo: i64, hi: i64) -> Interval {
    Interval::closed(Bound::Finite(Int::from(lo)), Bound::Finite(Int::from(hi)))
}

#[test]
fn interval_and_finite_set_soundness_including_i64_min() {
    let min_iv = iv_i64(i64::MIN, i64::MIN + 4);
    let neg_iv = min_iv.neg();
    assert!(neg_iv.contains(&Int::from(i64::MIN).neg()));
    assert!(neg_iv.contains(&Int::from(i64::MIN + 4).neg()));

    // Euclidean div/mod over intervals straddling zero must enclose every concrete result.
    let num_iv = iv_i64(-9, 9);
    let den_iv = iv_i64(-3, 3);
    let q_iv = num_iv.div_euclid(&den_iv);
    let r_iv = num_iv.rem_euclid(&den_iv);
    for a in -9i64..=9 {
        for b in -3i64..=3 {
            if b == 0 {
                continue;
            }
            let q = Int::from(a).div_euclid(&Int::from(b)).expect("nonzero");
            let r = Int::from(a).rem_euclid(&Int::from(b)).expect("nonzero");
            assert!(
                q_iv.contains(&q),
                "q_iv must contain {a} div_euclid {b} = {q}"
            );
            assert!(
                r_iv.contains(&r),
                "r_iv must contain {a} rem_euclid {b} = {r}"
            );
        }
    }

    // FiniteSet exact algebra.
    let a = FiniteSet::from_elements([-5, 0, 2, 7, 11].into_iter().map(Int::from));
    let b = FiniteSet::from_elements([-5, 1, 2, 11, 20].into_iter().map(Int::from));
    let u = a.union(&b);
    let inter = a.intersect(&b);
    let diff = a.diff(&b);
    assert!(a.is_subset_of(&u) && b.is_subset_of(&u));
    assert!(inter.is_subset_of(&a) && inter.is_subset_of(&b));
    assert_eq!(inter.len(), 3);
    assert_eq!(diff.len(), 2);
    assert!(diff.contains(&Int::from(0)) && diff.contains(&Int::from(7)));
}

#[test]
fn float_interval_outward_rounding_and_preimage_soundness() {
    let sub = CanonF64::from_bits(1);
    let neg_sub = CanonF64::new(-sub.get());
    let iv_a = FloatInterval::closed(neg_sub, sub, false);
    let iv_b = FloatInterval::closed(CanonF64::new(-0.0), CanonF64::new(0.0), false);
    let sum = iv_a.add(&iv_b);
    assert!(sum.contains(neg_sub) && sum.contains(sub));
    assert!(sum.may_neg_zero() && sum.may_pos_zero());

    // Outward-rounded arithmetic on non-exact decimal values must enclose concrete f64.
    let x = CanonF64::new(0.1);
    let y = CanonF64::new(0.2);
    let prod = FloatInterval::singleton(x).mul(&FloatInterval::singleton(y));
    assert!(prod.contains(CanonF64::new(0.1_f64 * 0.2_f64)));

    // Inf * 0 and 0 / 0 must set may_nan = true (never silently drop NaN).
    let inf_iv = FloatInterval::singleton(CanonF64::new(f64::INFINITY));
    let zero_iv = FloatInterval::singleton(CanonF64::new(0.0));
    assert!(inf_iv.mul(&zero_iv).may_nan());
    assert!(zero_iv.div(&zero_iv).may_nan());

    // IEEE 754 preimage narrowing: -0.0 == +0.0, NaN excluded by ordered ops.
    let with_nan = FloatInterval::closed(CanonF64::new(-1.0), CanonF64::new(1.0), true);
    let eq_zero = narrow_float_cmp_const(with_nan, CmpOp::Eq, CanonF64::new(0.0));
    assert!(!eq_zero.may_nan());
    assert!(eq_zero.contains(CanonF64::new(-0.0)));
    assert!(eq_zero.contains(CanonF64::new(0.0)));

    let lt_zero = narrow_float_cmp_const(with_nan, CmpOp::Lt, CanonF64::new(0.0));
    assert!(!lt_zero.may_nan());
    assert!(lt_zero.contains(CanonF64::new(-1.0)));
    assert!(!lt_zero.contains(CanonF64::new(0.0)));

    // FormatFloatInterval outward enclosure for low-precision OCP-MX FP8.
    let f8_a = FormatFloatInterval::from_f64_closed(
        FloatFormat::F8E4M3Fn,
        -1.5,
        2.0,
        OverflowMode::Saturate,
        false,
    );
    let f8_b = FormatFloatInterval::from_f64_closed(
        FloatFormat::F8E4M3Fn,
        0.5,
        4.0,
        OverflowMode::Saturate,
        false,
    );
    let f8_join = f8_a.join(f8_b).expect("same format");
    assert!(f8_a.is_subset_of(f8_join) && f8_b.is_subset_of(f8_join));
    assert!(
        f8_join.contains_bits(FloatFormat::F8E4M3Fn.encode_f64_bits(-1.5, OverflowMode::Saturate))
    );
    assert!(
        f8_join.contains_bits(FloatFormat::F8E4M3Fn.encode_f64_bits(4.0, OverflowMode::Saturate))
    );
}

#[test]
fn congruence_bitwise_transfer_and_widen_narrow_monotonicity() {
    // Exhaustive soundness check for bitwise transfers on small intervals.
    let lhs = iv_i64(0, 15);
    let rhs = iv_i64(3, 12);
    let band = lhs.bit_and(&rhs);
    let bor = lhs.bit_or(&rhs);
    let bxor = lhs.bit_xor(&rhs);
    for a in 0i64..=15 {
        for b in 3i64..=12 {
            assert!(band.contains(&Int::from(a & b)));
            assert!(bor.contains(&Int::from(a | b)));
            assert!(bxor.contains(&Int::from(a ^ b)));
        }
    }

    // Congruence arithmetic soundness.
    let c_even = Congruence::new(Int::from(2), Int::zero());
    let c_odd = Congruence::new(Int::from(2), Int::one());
    let c_sum = c_even.add(&c_odd);
    assert!(c_sum.contains(&Int::from(3)) && !c_sum.contains(&Int::from(4)));
    let c_mul = c_even.mul(&c_odd);
    assert!(c_mul.contains(&Int::from(6)) && !c_mul.contains(&Int::from(5)));

    // Widen / narrow monotonicity & termination on Interval and IntDomain.
    let a = iv_i64(0, 4);
    let b = iv_i64(0, 8);
    let w = a.widen(&b);
    assert!(a.is_subset_of(&w) && b.is_subset_of(&w));
    assert_eq!(w.hi(), Some(&Bound::PosInf));

    let n = w.narrow(&b);
    assert!(b.is_subset_of(&n) && n.is_subset_of(&w));
    assert_eq!(n, b);

    let d1 = IntDomain::reduce(a, Congruence::top(), None).expect("nonempty");
    let d2 = IntDomain::reduce(b, Congruence::top(), None).expect("nonempty");
    let dw = d1.widen(&d2);
    assert!(d1.is_subset_of(&dw) && d2.is_subset_of(&dw));
    let dn = dw.narrow(&d2).expect("nonempty narrow");
    assert!(d2.is_subset_of(&dn) && dn.is_subset_of(&dw));
}

#[test]
fn domains_deep_pmu_scaling_and_negative_controls() -> Result<(), Box<dyn std::error::Error>> {
    // 1. FiniteSet union + intersect: linear O(|A| + |B|) work & bytes.
    let fs_rep = check_scaling_allocating(
        "finite_set_union_intersect_1024_to_8192",
        1024,
        5,
        |n| {
            let a = FiniteSet::from_elements((0..n as i64).map(|i| Int::from(i * 2)));
            let b = FiniteSet::from_elements((0..n as i64).map(|i| Int::from(i * 2 + 1)));
            (a, b)
        },
        |(a, b)| {
            let u = a.union(b);
            let inter = u.intersect(a);
            black_box((u.len(), inter.len()))
        },
    )?;
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        fs_rep.name,
        fs_rep.work_ratio,
        fs_rep.work_small,
        fs_rep.work_large,
        fs_rep.bytes_ratio,
        fs_rep.bytes_small,
        fs_rep.bytes_large,
        fs_rep.metric
    );
    fs_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    fs_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(fs_rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = fs_rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO);
    }

    // 2. Interval bitwise + Congruence transfer batch on inline small Ints: zero-alloc O(n).
    let xfer_rep = check_scaling(
        "interval_bits_congruence_transfer_1024_to_8192",
        1024,
        5,
        |n| {
            (0..n as i64)
                .map(|i| {
                    let lo = (i & 0x3ff) * 2;
                    let hi = lo + 64;
                    let iv1 = iv_i64(lo, hi);
                    let iv2 = iv_i64(3, 127);
                    let c1 = Congruence::new(Int::from(4), Int::from(lo & 3));
                    let c2 = Congruence::new(Int::from(4), Int::from(2));
                    (iv1, iv2, c1, c2)
                })
                .collect::<Vec<_>>()
        },
        |items| {
            let mut acc = 0usize;
            for (iv1, iv2, c1, c2) in items {
                let b = iv1.bit_and(iv2).bit_or(iv2);
                let c = c1.add(c2);
                if !b.is_empty() && !c.modulus.is_negative() {
                    acc += 1;
                }
            }
            black_box(acc)
        },
    )?;
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        xfer_rep.name,
        xfer_rep.work_ratio,
        xfer_rep.work_small,
        xfer_rep.work_large,
        xfer_rep.bytes_ratio,
        xfer_rep.bytes_small,
        xfer_rep.bytes_large,
        xfer_rep.metric
    );
    xfer_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    xfer_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(xfer_rep.work_ratio <= PREFERRED_RATIO);

    // 3. Fail-closed negative controls: quadratic work & unexpected allocation.
    let quad = check_scaling(
        "domains_deep_quadratic_neg_ctrl",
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
        "domains_deep_expect_zero_neg_ctrl",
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
