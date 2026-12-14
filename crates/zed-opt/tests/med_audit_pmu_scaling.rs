//! Hardware-PMU `1x -> 8x` scaling test & negative controls for `OPT-B-4`
//! (`revolve_min_reps` `O(log n)` scaling and `plan_revolve` `O(1)` DoS cap).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{BenchError, BytesExpectation, CountingAllocator, check_scaling};
use zed_opt::ad_opt::{MAX_REVOLVE_STEPS, plan_revolve, revolve_min_reps};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn revolve_min_reps_scales_logarithmically_and_dos_cap_is_o1() -> TestRes {
    // Positive control 1: `revolve_min_reps(steps, 2)` scales O(log n) (`<= 2.0x` across 8x).
    let rep_log = check_scaling(
        "revolve_min_reps_slots2_1m_to_8m",
        1_000_000,
        3,
        |n| n,
        |&steps| {
            let mut acc = 0usize;
            for k in 0..256 {
                acc = acc.wrapping_add(revolve_min_reps(steps + k, 2));
            }
            black_box(acc)
        },
    )?;
    assert!(
        rep_log.work_ratio <= 2.0,
        "revolve_min_reps must scale O(log n) (<= 2.0x across 8x), got {:.3}x",
        rep_log.work_ratio
    );
    rep_log.assert_bytes(BytesExpectation::ExpectZero)?;

    // Positive control 2: `plan_revolve` rejects `steps > MAX_REVOLVE_STEPS` in O(1) with 0 bytes.
    let rep_cap = check_scaling(
        "plan_revolve_dos_cap_o1_1x_to_8x",
        1_000_000,
        3,
        |n| MAX_REVOLVE_STEPS + n,
        |&steps| {
            let mut errs = 0usize;
            for k in 0..256 {
                if plan_revolve(steps + k, 4).is_err() {
                    errs += 1;
                }
            }
            black_box(errs)
        },
    )?;
    assert!(
        rep_cap.work_ratio <= 1.5,
        "plan_revolve DoS cap must be O(1) (<= 1.5x across 8x), got {:.3}x",
        rep_cap.work_ratio
    );
    rep_cap.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "PMU_METRICS: revolve_min_reps={:.3}x ({}->{}, {:?}) plan_revolve_cap={:.3}x ({}->{}, {:?})",
        rep_log.work_ratio,
        rep_log.work_small,
        rep_log.work_large,
        rep_log.metric,
        rep_cap.work_ratio,
        rep_cap.work_small,
        rep_cap.work_large,
        rep_cap.metric,
    );

    // Negative control: quadratic loop must be rejected by `check_scaling` HARD_LIMIT_RATIO.
    let neg_quad = check_scaling(
        "med_audit_quadratic_neg_control",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i.wrapping_mul(j)) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail check_scaling with WorkLimitExceeded, got {neg_quad:?}"
    );
    eprintln!("PMU_NEG_CONTROL: {neg_quad:?}");
    Ok(())
}
