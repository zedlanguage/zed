//! Core-0 Hardware-PMU `1x -> 8x` scaling verification and negative controls
//! for UMP-3B scoped bump `RegionArena` (`crates/zed-rt/src/region_arena.rs`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test -p zed-rt`\
//! `  --test ump_region_arena_pmu --all-features -- --test-threads=1`

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_rt::heap::region_arena::ArenaMark;
use zed_rt::{RtHeap, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn assert_linear(label: &str, rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[ump3b_rt_pmu] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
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
            "[ump3b_rt_pmu] note: {label} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    Ok(())
}

#[test]
fn pmu_region_arena_linear_alloc_1000_to_8000_zero_churn() -> BenchRes {
    // Pre-warm a chunk large enough for 8,000 objects so steady-state bump alloc + O(1) teardown
    // performs zero global heap allocations and scales strictly O(N).
    let rep = check_scaling(
        "ump3b_arena_alloc_1k_to_8k",
        1_000,
        RUNS,
        |n| {
            let mut heap = RtHeap::new();
            heap.set_arena_chunk_bytes(1024 * 1024);
            let m = heap.enter_region();
            let _ = heap.alloc_arena_tuple(&[Word::int(0), Word::int(1)]);
            heap.leave_region(m);
            (n, RefCell::new(heap))
        },
        |(n, heap_cell)| {
            let mut heap = heap_cell.borrow_mut();
            let mark = heap.enter_region();
            let mut last = Word::int(0);
            for i in 0..*n {
                if let Ok(w) = heap.alloc_arena_tuple(&[Word::int(i as i64), Word::int(1)]) {
                    last = w;
                }
            }
            let live_before = heap.live_objects();
            heap.leave_region(mark);
            debug_assert_eq!(heap.live_objects(), 0);
            black_box((last, live_before, heap.live_objects()))
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_linear("ump3b_arena_alloc_1k_to_8k", &rep)
}

#[test]
fn pmu_region_arena_leave_o1_1000_to_8000_vs_heap() -> BenchRes {
    // Prepare pre-populated arenas so each measured call executes a genuine O(1) `leave_region`
    // over 1,000 vs 8,000 live objects with zero per-object frees.
    let rep = check_scaling(
        "ump3b_arena_leave_o1_1k_to_8k",
        1_000,
        RUNS,
        |n| {
            let mut pool: Vec<(RtHeap, ArenaMark)> = Vec::with_capacity(12);
            for _ in 0..12 {
                let mut heap = RtHeap::new();
                heap.set_arena_chunk_bytes(512 * 1024);
                let m = heap.enter_region();
                for i in 0..n {
                    let _ = heap.alloc_arena_tuple(&[Word::int(i as i64), Word::int(2)]);
                }
                pool.push((heap, m));
            }
            RefCell::new((0usize, pool))
        },
        |state| {
            let mut guard = state.borrow_mut();
            let idx = guard.0 % guard.1.len();
            guard.0 += 1;
            let (ref mut heap, mark) = guard.1[idx];
            heap.leave_region(mark);
            black_box((heap.live_objects(), heap.arena_reset_count()))
        },
    )?;
    eprintln!(
        "[ump3b_rt_pmu] ump3b_arena_leave_o1_1k_to_8k: {:?} work={:.2}x ({} -> {}) bytes={:?}",
        rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio,
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_region_arena_negative_controls_can_fail() -> BenchRes {
    let quad = check_scaling(
        "ump3b_rt_neg_quadratic",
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
        "ump3b_rt_neg_unexpected_alloc",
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
