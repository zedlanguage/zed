//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for the
//! audited `units_affine::float_exact` comparison paths:
//! 1. `affine_cmp_fast_zero_alloc_1024_to_8192`: same-map negative/positive/zero-scale
//!    and infinity comparisons (`<= 9.0x` work, **`ExpectZero` `0 -> 0 B`**).
//! 2. `affine_cmp_general_exact_rat_256_to_2048`: distinct affine map exact `Rat`
//!    comparisons (`<= 9.0x` work & bytes, `MustAllocate`).
//! 3. Quadratic & `ExpectZero` negative controls proving every check can fail.

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_domains::units_affine::float_exact::{cmp_float_affine_f32, cmp_float_affine_f64};
use zed_num::{Int, Rat};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn log_report(rep: &ScalingReport) {
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.metric,
    );
}

#[test]
fn layer0_2_audit_pmu_scaling_and_negative_controls() {
    // 1. Zero-allocation fast path (negative/positive/zero scales + infinities).
    let fast_rep = check_scaling(
        "affine_cmp_fast_zero_alloc_1024_to_8192",
        1024,
        5,
        |n| {
            let neg1 = Rat::from_int(Int::from(-1));
            let pos1 = Rat::from_int(Int::from(1));
            let zero = Rat::zero();
            let off = Rat::from_int(Int::from(5));
            let xs: Vec<f64> = (0..n).map(|i| (i as f64) * 1e-16 + 0.2).collect();
            let ys: Vec<f64> = (0..n).map(|i| ((i + 1) as f64) * 1e-16 + 0.2).collect();
            (xs, ys, neg1, pos1, zero, off)
        },
        |(xs, ys, neg1, pos1, zero, off)| {
            let mut acc = 0u64;
            for i in 0..xs.len() {
                if cmp_float_affine_f64(xs[i], neg1, off, ys[i], neg1, off).is_some() {
                    acc += 1;
                }
                if cmp_float_affine_f64(xs[i], zero, off, ys[i], zero, off).is_some() {
                    acc += 1;
                }
                if cmp_float_affine_f32(xs[i] as f32, pos1, off, ys[i] as f32, pos1, off).is_some()
                {
                    acc += 1;
                }
            }
            black_box(acc);
        },
    )
    .expect("fast-path PMU scaling benchmark must succeed");
    log_report(&fast_rep);
    assert!(
        fast_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "work ratio {:.2}x out of linear bounds",
        fast_rep.work_ratio
    );
    assert!(
        fast_rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x exceeded preferred {:.1}x",
        fast_rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        fast_rep.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "fast path must remain strictly zero-allocation (got {} -> {} B)",
        fast_rep.bytes_small,
        fast_rep.bytes_large
    );

    // 2. General distinct-affine exact Rat comparison path (allocating, linear).
    let general_rep = check_scaling_allocating(
        "affine_cmp_general_exact_rat_256_to_2048",
        256,
        5,
        |n| {
            let s1 = Rat::new(Int::from(-9), Int::from(5)).unwrap();
            let o1 = Rat::from_int(Int::from(32));
            let s2 = Rat::from_int(Int::from(1));
            let o2 = Rat::from_int(Int::from(273));
            let xs: Vec<f64> = (0..n).map(|i| (i as f64) * 1e-16 + 0.1).collect();
            let ys: Vec<f64> = (0..n).map(|i| (i as f64) * 1e-16 + 0.2).collect();
            (xs, ys, s1, o1, s2, o2)
        },
        |(xs, ys, s1, o1, s2, o2)| {
            let mut acc = 0u64;
            for i in 0..xs.len() {
                if cmp_float_affine_f64(xs[i], s1, o1, ys[i], s2, o2).is_some() {
                    acc += 1;
                }
            }
            black_box(acc);
        },
    )
    .expect("general exact-Rat PMU scaling benchmark must succeed");
    log_report(&general_rep);
    assert!(
        general_rep
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "general work ratio {:.2}x out of linear bounds",
        general_rep.work_ratio
    );
    assert!(
        general_rep.work_ratio <= PREFERRED_RATIO,
        "general work ratio {:.2}x exceeded preferred {:.1}x",
        general_rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        general_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_ok()
    );
    if let Some(br) = general_rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "general bytes ratio {:.2}x exceeded preferred {:.1}x",
            br,
            PREFERRED_RATIO
        );
    }

    // 3. Negative controls proving both work and zero-allocation checks can fail.
    let quad_err = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with SuperLinear, got {quad_err:?}"
    );
    assert!(
        general_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocating general path must fail ExpectZero negative control"
    );
}
