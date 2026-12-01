//! Dual-metric (`RetiredInstructions` + `CountingAllocator`) `1x -> 8x`
//! hardware-PMU scaling benchmarks for the Chase–Lev work-stealing deque and
//! heartbeat task promotion scheduler (`R3-04/heartbeat`).
//!
//! Enforces:
//! - `heartbeat_deque_push_pop_on`: `1x -> 8x <= 9.0x` work and bytes,
//! - `heartbeat_deque_push_steal_on`: `1x -> 8x <= 9.0x` work and bytes,
//! - `heartbeat_sequential_fast_path_on`: `1x -> 8x <= 9.0x` work and `<= 2.0x`
//!   `O(log n)` stack-frame bytes (0 promotions even with a live 4-worker pool!),
//! - `heartbeat_par_for_each_mut_on`: `1x -> 8x <= 9.0x` work and `<= 2.0x`
//!   `O(log n)` bytes,
//! - `heartbeat_manual_clock_advance_on`: `1x -> 8x <= 9.0x` work and
//!   `ExpectZero` heap bytes.

use std::time::Duration;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
    check_scaling_allocating, check_scaling_fresh,
};
use zed_rt::{HeartbeatConfig, HeartbeatScheduler, Steal, work_deque};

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
    let r_deque_pop = check_scaling_allocating(
        "heartbeat_deque_push_pop_on",
        4_096,
        3,
        |n| n,
        |&n| {
            let (worker, _stealer) = work_deque::<u64>(64, 65_536).unwrap();
            for i in 0..n as u64 {
                worker.push(i).unwrap();
            }
            let mut sum = 0u64;
            while let Some(v) = worker.pop() {
                sum = sum.wrapping_add(v);
            }
            sum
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
    let r_deque_steal = check_scaling_allocating(
        "heartbeat_deque_push_steal_on",
        4_096,
        3,
        |n| n,
        |&n| {
            let (worker, stealer) = work_deque::<u64>(64, 65_536).unwrap();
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
            sum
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

    // 4. O(n) fine-grained `par_for_each_mut` with deterministic ticks on 1-worker:
    // proves O(n) work and O(log n) <= 2.0x bytes with zero per-leaf heap alloc!
    // Return `(sched, vals)` so `Vec` drop occurs outside the PMU measurement window.
    let r_for_each = check_scaling_fresh(
        "heartbeat_par_for_each_mut_on",
        4_096,
        3,
        |n| {
            let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(1, 256)).unwrap();
            let vals: Vec<u64> = (0..n as u64).collect();
            (sched, vals)
        },
        |(sched, mut vals)| {
            sched.scope(|ctx| {
                ctx.par_for_each_mut(&mut vals, &|x| {
                    *x = (*x).wrapping_mul(3).wrapping_add(1);
                });
            });
            let checksum = vals[0].wrapping_add(vals[vals.len() - 1]);
            (checksum, sched, vals)
        },
    )
    .unwrap();
    assert_scaling(
        &r_for_each,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        2.0,
    );

    // 5. O(n) deterministic mock-clock `advance_by` driving (n = 4_096 -> 32_768):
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
