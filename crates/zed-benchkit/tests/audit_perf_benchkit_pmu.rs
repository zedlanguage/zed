//! Core-0 Hardware-PMU scaling, harness-overhead, and negative-control audit
//! for `zed-benchkit`.

use std::fmt::Debug;
use std::hint::black_box;
use std::time::Instant;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[expect(clippy::panic, reason = "integration test assertion helper")]
fn must<T, E: Debug>(res: Result<T, E>, ctx: &str) -> T {
    match res {
        Ok(v) => v,
        Err(e) => panic!("{ctx}: {e:?}"),
    }
}

fn report_and_assert(r: &ScalingReport, expect_bytes: BytesExpectation) {
    println!(
        "PMU_METRIC {} | metric={:?} | work_1x={} | work_8x={} \
         | work_ratio={:.2}x | bytes_1x={} | bytes_8x={} | bytes_ratio={:?}",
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
}

#[test]
fn zed_benchkit_harness_pmu_scaling_and_negative_controls() {
    let t0 = Instant::now();
    let shared_rep = must(
        check_scaling(
            "benchkit_shared_zero_alloc",
            1_024,
            25,
            |n| n,
            |&n| {
                let mut acc = 0u64;
                for i in 0..(n as u64) {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(3));
                }
                black_box(acc)
            },
        ),
        "benchkit_shared_zero_alloc",
    );
    let shared_us = t0.elapsed().as_micros();
    println!("HARNESS_WALL_US benchkit_shared_25reps={shared_us}");
    report_and_assert(&shared_rep, BytesExpectation::ExpectZero);

    let t1 = Instant::now();
    let fresh_rep = must(
        check_scaling_fresh(
            "benchkit_fresh_zero_alloc",
            1_024,
            25,
            |n| n,
            |n| {
                let mut acc = 0u64;
                for i in 0..(n as u64) {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(5));
                }
                black_box(acc)
            },
        ),
        "benchkit_fresh_zero_alloc",
    );
    let fresh_us = t1.elapsed().as_micros();
    println!("HARNESS_WALL_US benchkit_fresh_25reps={fresh_us}");
    report_and_assert(&fresh_rep, BytesExpectation::ExpectZero);

    // Negative controls: WorkLimitExceeded, UnexpectedAllocation, UnexpectedZeroBytes.
    let quad = check_scaling(
        "benchkit_neg_ctrl_quadratic",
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

    let alloc_rep = must(
        check_scaling(
            "benchkit_neg_ctrl_unexpected_alloc",
            128,
            3,
            |n| n,
            |&n| black_box((0..(n as u64)).collect::<Vec<u64>>()),
        ),
        "allocating linear closure",
    );
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let zero_rep = must(
        check_scaling(
            "benchkit_neg_ctrl_missing_alloc",
            512,
            3,
            |n| n,
            |&n| {
                let mut s = 0u64;
                for i in 0..(n as u64) {
                    s = s.wrapping_add(i);
                }
                black_box(s)
            },
        ),
        "zero-alloc linear closure",
    );
    assert!(matches!(
        zero_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
}
