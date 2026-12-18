//! Core-0 Hardware-PMU scaling, zero-alloc fast-path, and BigInt fallback
//! soundness tests for `zed-num`.

use std::fmt::Debug;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_num::{Int, Rat};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const RUNS: usize = 5;

#[expect(clippy::panic, reason = "integration test assertion helper")]
fn must<T, E: Debug>(res: Result<T, E>, ctx: &str) -> T {
    match res {
        Ok(v) => v,
        Err(e) => panic!("{ctx}: {e:?}"),
    }
}

fn rat(n: Int, d: Int) -> Rat {
    must(Rat::new(n, d), "rat")
}

fn report_and_assert(r: &ScalingReport, expect_bytes: BytesExpectation) {
    println!(
        "PMU_METRIC {} | metric={:?} | work_1x={} | work_8x={} | work_ratio={:.2}x | bytes_1x={} | bytes_8x={} | bytes_ratio={:?}",
        r.name,
        r.metric,
        r.work_small,
        r.work_large,
        r.work_ratio,
        r.bytes_small,
        r.bytes_large,
        r.bytes_ratio
    );
    assert!(
        !r.above_preferred && r.work_ratio <= PREFERRED_RATIO,
        "{}: {r:?}",
        r.name
    );
    assert!(
        r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{}: {r:?}",
        r.name
    );
    assert!(r.assert_bytes(expect_bytes).is_ok(), "{}: {r:?}", r.name);
    if matches!(expect_bytes, BytesExpectation::MustAllocate) {
        assert!(
            r.bytes_ratio.is_some_and(|x| x <= PREFERRED_RATIO),
            "{}: {r:?}",
            r.name
        );
    }
}

#[test]
fn zed_num_hot_path_pmu_scaling_and_negative_controls() {
    let rat_report = must(
        check_scaling(
            "rat_small_int_arith",
            256,
            RUNS,
            |n| n,
            |&n| {
                let mut acc = Rat::zero();
                for i in 1..=n {
                    let a = rat(Int::from((i as i64) * 3 + 1), Int::from((i as i64) + 5));
                    let b = rat(Int::from((i as i64) * 2 - 7), Int::from((i as i64) + 11));
                    let s = a.add(&b);
                    let d = s.sub(&a);
                    let p = d.mul(&b);
                    let q = if p.is_zero() {
                        Rat::one()
                    } else {
                        must(p.div(&b), "div nonzero")
                    };
                    acc = if q > a { q } else { a };
                }
                black_box(acc)
            },
        ),
        "rat_small_int_arith",
    );
    report_and_assert(&rat_report, BytesExpectation::ExpectZero);

    let mid_report = must(
        check_scaling(
            "rat_i128_intermediate_arith",
            128,
            RUNS,
            |n| n,
            |&n| {
                let base_den = 1_000_000_000i64;
                let mut acc = 0i64;
                for i in 1..=n {
                    let k = i as i64;
                    let a = rat(Int::from(k * 7 + 3), Int::from(base_den * 6));
                    let b = rat(Int::from(k * 5 + 1), Int::from(base_den * 10));
                    let sum = a.add(&b);
                    let diff = sum.sub(&b);
                    let prod = a.mul(&b);
                    acc = acc.wrapping_add(
                        diff.num_ref().to_i64().unwrap_or(0) ^ prod.den_ref().to_i64().unwrap_or(0),
                    );
                }
                black_box(acc)
            },
        ),
        "rat_i128_intermediate_arith",
    );
    report_and_assert(&mid_report, BytesExpectation::MustAllocate);

    let int_report = must(
        check_scaling(
            "int_small_arith_burst",
            512,
            RUNS,
            |n| n,
            |&n| {
                let mut acc = Int::zero();
                for i in 1..=n {
                    let a = Int::from((i as i64) * 13 + 7);
                    let b = Int::from((i as i64) * 5 + 3);
                    let g = a.gcd(&b);
                    let q = must(a.div_floor(&b), "div");
                    let r = must(a.mod_floor(&b), "mod");
                    acc = acc.add(&q).sub(&r).add(&g);
                }
                black_box(acc)
            },
        ),
        "int_small_arith_burst",
    );
    report_and_assert(&int_report, BytesExpectation::ExpectZero);

    let quad = check_scaling(
        "num_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad,
        Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > HARD_LIMIT_RATIO
    ));
}

#[test]
fn rat_small_i128_and_bigint_fallback_edge_cases() {
    let min_neg1 = rat(Int::from(i64::MIN), Int::from(-1));
    assert_eq!(min_neg1.num(), Int::from(-(i128::from(i64::MIN))));
    assert_eq!(min_neg1.den(), Int::one());
    assert_eq!(rat(Int::from(i64::MIN), Int::from(i64::MIN)), Rat::one());

    let r34 = rat(Int::from(3), Int::from(4));
    let rn98 = rat(Int::from(-9), Int::from(8));
    assert_eq!(r34.div(&rn98), Ok(rat(Int::from(-2), Int::from(3))));
    assert_eq!(Rat::zero().sub(&rn98), rn98.neg());
    assert_eq!(rn98.sub(&Rat::zero()), rn98);
    assert_eq!(Rat::zero().div(&r34), Ok(Rat::zero()));

    // Overflow i128 numerator in add_small_signed -> BigInt fallback.
    let ha = rat(Int::from(i64::MAX), Int::from(i64::MAX - 1));
    let hb = rat(Int::from(i64::MAX), Int::from(i64::MAX - 2));
    let hsum = ha.add(&hb);
    assert!(hsum.is_positive());
    assert_eq!(hsum.sub(&hb), ha);
    assert_eq!(ha.sub(&hb.neg()), hsum);

    // BigInt fallback paths in rat.rs (neg den, coprime zero-sum, g2 > 1, mul g1/g2 > 1, div).
    let big = Int::from(1i128 << 80);
    let neg_den = rat(big.clone(), big.add(&Int::one()).neg());
    assert!(neg_den.is_negative());
    let big_r = Rat::from_int(big.clone());
    assert_eq!(big_r.add(&big_r.neg()), Rat::zero());
    let big_den = big.mul(&Int::from(6));
    let r1 = rat(Int::from(1), big_den.clone());
    let r2 = rat(Int::from(5), big_den);
    assert_eq!(r1.add(&r2), rat(Int::from(1), big.clone()));

    let m1 = rat(
        big.mul(&Int::from(3)),
        big.add(&Int::one()).mul(&Int::from(7)),
    );
    let m2 = rat(Int::from(7), Int::from(3));
    let prod = m1.mul(&m2);
    assert_eq!(prod.div(&m2), Ok(m1.clone()));
    assert_eq!(Rat::one().mul(&m1), m1);
    assert_eq!(m1.mul(&Rat::one()), m1);
    let one_over_big = rat(Int::one(), big);
    assert!(one_over_big.mul(&one_over_big).is_positive());
    assert!(big_r.div(&Rat::zero()).is_err());
}
