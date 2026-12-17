//! Core-0 Hardware-PMU `1x -> 8x` scaling verification and negative controls
//! for UMP-1B-RT (`crates/zed-rt/src/heap_unique_drop.rs`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-rt --test ump_unique_drop_pmu --all-features -- --test-threads=1`

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_rt::{RtHeap, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn assert_linear(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[ump_rt_pmu] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work {:.2}x >= {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[ump_rt_pmu] note: {label} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    Ok(())
}

#[test]
fn pmu_drop_unique_linear_64_to_512_teardown() -> BenchRes {
    let rep = check_scaling(
        "ump_drop_unique_64_to_512",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut local = RtHeap::new();
            for i in 0..n {
                #[expect(unsafe_code, reason = "allocating scalar-only tuple on benchmark heap")]
                // SAFETY: All elements are inline scalars with no heap ownership preconditions.
                let res = unsafe {
                    local.alloc_tuple(&[Word::int(i as i64), Word::int(1), Word::int(2)])
                };
                if let Ok(w) = res {
                    let _ = local.drop_unique_inner(w);
                }
            }
            black_box(local.live_objects())
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert_linear("ump_drop_unique_64_to_512", &rep)
}

#[test]
fn pmu_assert_unique_constant_zero_alloc() -> BenchRes {
    let rep = check_scaling(
        "ump_assert_unique_o1",
        1024,
        RUNS,
        |n| {
            let mut heap = RtHeap::new();
            let w = heap.alloc_flat_i64(&[1, 2, 3, 4], 4).ok();
            (n, heap, w)
        },
        |(n, _heap, w)| {
            let _ = n;
            let mut local = RtHeap::new();
            let mut ok_cnt = 0u64;
            if let Some(word) = *w {
                for _ in 0..256 {
                    if local.assert_unique_inner(black_box(word)).is_ok() {
                        ok_cnt += 1;
                    }
                }
            }
            black_box(ok_cnt)
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_unique_drop_negative_controls_can_fail() -> BenchRes {
    let quad = check_scaling(
        "ump_rt_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "ump_rt_neg_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![0u64; n].len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
