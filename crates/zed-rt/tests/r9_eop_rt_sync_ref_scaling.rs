//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks (`RetiredInstructions` +
//! `CountingAllocator`) and negative controls for `R9-02c/eop-workflows`:
//! 1. `O(1)` `ExpectZero` (`<= 1.5x`, `0 -> 0 B`) `PureRef::get_snapshot` / `update_pure`
//!    scalar CAS indexed across `64 -> 512` refs.
//! 2. `O(N)` linear (`<= 9.0x`, `MustAllocate`) `CancelGroup` `race_serial` / `on_interrupt`
//!    batch over `64 -> 512` groups.
//! 3. `O(N log N)` / linear (`<= 9.0x` / `< 10.5x`, `MustAllocate`) `TestClockRt`
//!    schedule + `adjust_ms` firing batch over `64 -> 512` timers.
//! 4. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` fail closed.

#![forbid(unsafe_code)]

use std::error::Error;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh, keep, nlogn_ratio_limit,
};
use zed_rt::cancel_group::{
    CancelGroup, PureRef, RaceBranchResult, RaceOutcome, TestClockRt, UpdaterEffectContract,
    race_serial,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const O1_CAP: f64 = 1.5;

fn assert_report(report: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[r9_eop_rt_sync_ref_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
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
        report.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {report:?}",
        bytes,
        report.name
    );
    assert!(
        report.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
}

#[test]
fn r9_eop_rt_sync_ref_pmu_scaling_and_negative_controls() -> Result<(), Box<dyn Error>> {
    // 1. O(1) ExpectZero (`<= 1.5x`, `0 -> 0 B`) PureRef::get_snapshot + update_pure
    //    scalar CAS independent of ref-table scale `64 -> 512`.
    let r_cas_o1 = check_scaling(
        "pure_ref_snapshot_and_cas_o1_64_to_512",
        64,
        3,
        |n| (0..n).map(|i| PureRef::new(i as u64)).collect::<Vec<_>>(),
        |refs| {
            let mask = refs.len() - 1;
            let mut acc = 0u64;
            for step in 0..4_096usize {
                let r = &refs[black_box(step) & mask];
                if let Ok(snap) = r.get_snapshot() {
                    acc = acc.wrapping_add(snap);
                }
                if let Ok(out) = r.update_pure(UpdaterEffectContract::PURE, |v| v.wrapping_add(1)) {
                    acc = acc.wrapping_add(out.current);
                }
            }
            keep(refs);
            black_box(acc)
        },
    )?;
    assert_report(&r_cas_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP);
    r_cas_o1.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;

    // 2. O(N) linear (`<= 9.0x`, `MustAllocate`) CancelGroup race_serial + on_interrupt
    //    batch over `64 -> 512` structured groups.
    let r_race_on = check_scaling(
        "cancel_group_race_and_on_interrupt_on_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let hooks = Arc::new(AtomicUsize::new(0));
            let mut wins = 0usize;
            for i in 0..black_box(n) {
                let g = CancelGroup::new(3);
                let h = Arc::clone(&hooks);
                let _ = g.on_lane_interrupt(2, move || {
                    h.fetch_add(1, Ordering::Relaxed);
                });
                let out = race_serial::<usize, u8, _>(&g, |idx, _| match idx {
                    0 => RaceBranchResult::ok_at(i + 1, 20),
                    1 => RaceBranchResult::ok_at(i + 2, 10),
                    _ => RaceBranchResult::ok_at(i + 3, 30),
                });
                if matches!(out, RaceOutcome::Won { branch: 1, .. }) {
                    wins += 1;
                }
            }
            black_box((wins, hooks.load(Ordering::Relaxed)))
        },
    )?;
    assert_report(
        &r_race_on,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 3. O(N log N) TestClockRt schedule + deterministic heap firing batch (`64 -> 512`).
    let r_clock = check_scaling_fresh(
        "test_clock_rt_heap_schedule_fire_64_to_512",
        64,
        3,
        |n| {
            (0..n)
                .map(|i| ((i as u64).wrapping_mul(37)) % 500 + 1)
                .collect::<Vec<_>>()
        },
        |delays| {
            let mut clock = TestClockRt::new();
            for &d in &delays {
                let _ = clock.schedule_after(black_box(d), None);
            }
            let fired = clock.adjust_ms(1_000);
            let count = fired.len();
            let last_ts = fired.last().map_or(0, |f| f.fire_at_ms);
            (black_box((count, last_ts)), delays, clock)
        },
    )?;
    let clock_work_cap = nlogn_ratio_limit(64, 0.10).min(10.4);
    assert_report(
        &r_clock,
        BytesExpectation::MustAllocate,
        clock_work_cap,
        PREFERRED_RATIO,
    );

    // 4. Negative controls: WorkLimitExceeded, UnexpectedAllocation, SublinearLimitExceeded.
    let neg_quad = check_scaling(
        "neg_control_quadratic_work",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a) ^ b);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic loop must fail closed with WorkLimitExceeded, got {neg_quad:?}"
    );
    assert!(
        matches!(
            r_race_on.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating race batch must fail ExpectZero"
    );
    assert!(
        matches!(
            r_race_on.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "O(N) linear workload must fail Sublinear(2.0x) check"
    );
    Ok(())
}
