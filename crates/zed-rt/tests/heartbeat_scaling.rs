//! Dual-metric (`RetiredInstructions` + `CountingAllocator`) `1x -> 8x`
//! hardware-PMU scaling benchmarks for the Chase–Lev work-stealing deque and
//! heartbeat task promotion scheduler (`R3-04/heartbeat`).
//!
//! Enforces:
//! - `heartbeat_deque_push_pop_on`: `1x -> 8x <= 9.0x` work and bytes (deque
//!   constructed in `setup` outside measurement, dropped outside measurement),
//! - `heartbeat_deque_push_steal_on`: `1x -> 8x <= 9.0x` work and bytes (deque
//!   constructed in `setup` outside measurement, dropped outside measurement),
//! - `heartbeat_sequential_fast_path_on`: `1x -> 8x <= 9.0x` work and `<= 2.0x`
//!   `O(log n)` stack-frame bytes (0 promotions even with a live 4-worker pool!),
//! - `heartbeat_par_for_each_mut_multiworker_on`: `1x -> 8x <= 9.0x` work across
//!   `worker_count == 4 >= 2` with genuine promotions (`promoted_tasks > 0`),
//! - `heartbeat_promoted_zero_alloc_multiworker_on`: `1x -> 8x <= 9.0x` work and
//!   strict `BytesExpectation::ExpectZero` with active promotions (`promoted_tasks > 0`)
//!   on `worker_count == 4 >= 2`,
//! - `heartbeat_manual_clock_advance_on`: `1x -> 8x <= 9.0x` work and
//!   `ExpectZero` heap bytes.

use std::cell::RefCell;
use std::time::Duration;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
    check_scaling_allocating, check_scaling_fresh, check_scaling_with_threads,
};
use zed_rt::{HeartbeatConfig, HeartbeatScheduler, Steal, par_fold_map, work_deque};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(
    report: &ScalingReport,
    expected_bytes: BytesExpectation,
    max_work_ratio: f64,
    max_bytes_ratio: f64,
) {
    eprintln!(
        "[heartbeat_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    assert!(
        report.assert_bytes(expected_bytes).is_ok(),
        "bytes expectation {:?} failed in `{}`: {report:?}",
        expected_bytes,
        report.name
    );
    assert!(
        report.work_ratio <= max_work_ratio,
        "work ratio exceeded {max_work_ratio:.2}x in `{}`: {:.2}x",
        report.name,
        report.work_ratio
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes_ratio,
            "bytes ratio exceeded {max_bytes_ratio:.2}x in `{}`: {:.2}x",
            report.name,
            br
        );
    }
}

#[test]
fn heartbeat_scaling_suite() {
    // 1. O(n) Chase–Lev deque push + LIFO pop with power-of-two growth (n = 4_096 -> 32_768).
    //    `work_deque` is constructed in `setup` and returned for deferred drop outside measurement!
    let r_deque_pop = check_scaling_fresh(
        "heartbeat_deque_push_pop_on",
        4_096,
        3,
        |n| {
            let (worker, stealer) = work_deque::<u64>(64, 65_536).unwrap();
            (n, worker, stealer)
        },
        |(n, worker, stealer)| {
            for i in 0..n as u64 {
                worker.push(i).unwrap();
            }
            let mut sum = 0u64;
            while let Some(v) = worker.pop() {
                sum = sum.wrapping_add(v);
            }
            (sum, worker, stealer)
        },
    )
    .unwrap();
    assert_scaling(
        &r_deque_pop,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 2. O(n) Chase–Lev deque push + FIFO steal (n = 4_096 -> 32_768).
    //    `work_deque` is constructed in `setup` and returned for deferred drop outside measurement!
    let r_deque_steal = check_scaling_fresh(
        "heartbeat_deque_push_steal_on",
        4_096,
        3,
        |n| {
            let (worker, stealer) = work_deque::<u64>(64, 65_536).unwrap();
            (n, worker, stealer)
        },
        |(n, worker, stealer)| {
            for i in 0..n as u64 {
                worker.push(i).unwrap();
            }
            let mut sum = 0u64;
            loop {
                match stealer.steal() {
                    Steal::Success(v) => sum = sum.wrapping_add(v),
                    Steal::Empty => break,
                    Steal::Retry => {}
                }
            }
            (sum, worker, stealer)
        },
    )
    .unwrap();
    assert_scaling(
        &r_deque_steal,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 3. O(n) fine-grained sequential fast path on a live 4-worker pool (Manual, 0 pulses):
    // proves zero promotions, <= 9.0x work, and O(log n) <= 2.0x bytes!
    let r_fast_path = check_scaling_allocating(
        "heartbeat_sequential_fast_path_on",
        4_096,
        3,
        |n| {
            let sched =
                HeartbeatScheduler::new(HeartbeatConfig::manual(4, Duration::from_micros(100)))
                    .unwrap();
            let vals: Vec<u64> = (1..=n as u64).collect();
            (sched, vals)
        },
        |(sched, vals)| {
            let out = sched.scope(|ctx| {
                ctx.par_reduce_canonical_tree(vals, 0u64, &|&x| x, &|l, r| l.wrapping_add(r))
            });
            assert_eq!(sched.stats().promoted_tasks, 0);
            out
        },
    )
    .unwrap();
    assert_scaling(
        &r_fast_path,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        2.0,
    );

    // 4. O(n) fine-grained `par_for_each_mut` with deterministic ticks on 4 workers (`worker_count >= 2`):
    // proves active promotions (`promoted_tasks > 0`), <= 9.0x multi-thread PMU work, and 0 heap bytes!
    let sched_fe = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 256)).unwrap();
    let r_for_each = check_scaling_with_threads(
        "heartbeat_par_for_each_mut_multiworker_on",
        4_096,
        3,
        |n| RefCell::new((0..n as u64).collect::<Vec<_>>()),
        |cell| {
            let mut vals = cell.borrow_mut();
            sched_fe.scope(|ctx| {
                ctx.par_for_each_mut(&mut vals, &|x| {
                    *x = (*x).wrapping_mul(3).wrapping_add(1);
                });
            });
            vals[0].wrapping_add(vals[vals.len() - 1])
        },
    )
    .unwrap();
    assert!(
        sched_fe.stats().promoted_tasks > 0,
        "expected promoted_tasks > 0 on 4-worker par_for_each_mut"
    );
    sched_fe.shutdown();
    assert_scaling(
        &r_for_each,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    );

    // 5. O(n) actively promoted multi-worker `par_fold_map` (`worker_count == 4 >= 2`):
    // proves `BytesExpectation::ExpectZero` (0 heap allocations during promotions!) and <= 9.0x work!
    let sched_zero = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1)).unwrap();
    let r_promoted_zero = check_scaling_with_threads(
        "heartbeat_promoted_zero_alloc_multiworker_on",
        4_096,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |vals| {
            par_fold_map(
                &sched_zero,
                vals,
                0i64,
                &|&x| x.wrapping_mul(3) ^ 7,
                &|a, b| a.wrapping_add(b),
            )
        },
    )
    .unwrap();
    assert!(
        sched_zero.stats().promoted_tasks > 0,
        "expected promoted_tasks > 0 on 4-worker zero-alloc heartbeat benchmark"
    );
    sched_zero.shutdown();
    assert_scaling(
        &r_promoted_zero,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    );

    // 6. O(n) deterministic mock-clock `advance_by` driving (n = 4_096 -> 32_768):
    // proves strictly zero heap allocations (`ExpectZero`) and <= 9.0x work!
    let r_clock = check_scaling(
        "heartbeat_manual_clock_advance_on",
        4_096,
        3,
        |n| {
            let (sched, clock) = HeartbeatScheduler::new_with_clock(HeartbeatConfig::manual(
                1,
                Duration::from_micros(100),
            ))
            .unwrap();
            (sched, clock, n)
        },
        |(_sched, clock, n)| {
            let mut pulses = 0u64;
            for _ in 0..*n {
                pulses = pulses.wrapping_add(clock.advance_by(Duration::from_micros(50)));
            }
            pulses
        },
    )
    .unwrap();
    assert_scaling(&r_clock, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    use zed_benchkit::{BenchError, BytesExpectation, black_box, check_scaling};
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        2,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
