//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for [`CancelToken`],
//! [`CancelGroup`], and [`HeartbeatScheduler::idle_workers`].

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
    check_scaling_fresh,
};
use zed_rt::{
    CancelGroup, CancelToken, HeartbeatConfig, HeartbeatScheduler, ParBoolLaneResult, RtParBoolOp,
    SerialScheduler, eval_par_bool_serial,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const O1_CAP: f64 = 1.5;

fn assert_report(report: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[r6_cancel_group_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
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
fn r6_cancel_group_pmu_scaling_and_negative_controls() -> Result<(), Box<dyn std::error::Error>> {
    // 1. O(1) zero-alloc `CancelToken::is_cancelled()` independent of sibling tree size N.
    let r_tok = check_scaling(
        "cancel_token_is_cancelled_o1",
        512,
        3,
        |n| {
            let root = CancelToken::new();
            let mut children = Vec::with_capacity(n);
            for _ in 0..n {
                children.push(root.child());
            }
            (root, children)
        },
        |(root, _children)| {
            let mut acc = 0u64;
            for _ in 0..4_096 {
                acc = acc.wrapping_add(u64::from(root.is_cancelled()));
            }
            std::hint::black_box(acc)
        },
    )?;
    assert_report(&r_tok, BytesExpectation::ExpectZero, O1_CAP, O1_CAP);

    // 2. O(1) zero-alloc `HeartbeatScheduler::idle_workers()` independent of workload scale N.
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(2, 1))?;
    let r_idle = check_scaling(
        "heartbeat_idle_workers_o1",
        1_024,
        3,
        |n| n,
        |_n| {
            let mut acc = 0usize;
            for _ in 0..4_096 {
                acc = acc.wrapping_add(sched.idle_workers());
            }
            std::hint::black_box(acc)
        },
    )?;
    assert_report(&r_idle, BytesExpectation::ExpectZero, O1_CAP, O1_CAP);
    sched.shutdown();

    // 3. O(N) iterative cascading `CancelToken::cancel()` across N-node chain (N = 1024 -> 8192).
    let r_cascade = check_scaling_fresh(
        "cancel_token_cascade_chain_on",
        1_024,
        3,
        |n| {
            let root = CancelToken::new();
            let mut cur = root.clone();
            let mut keep = Vec::with_capacity(n);
            for _ in 0..n {
                cur = cur.child();
                keep.push(cur.clone());
            }
            (root, keep)
        },
        |(root, keep)| {
            root.cancel();
            let last = keep.last().is_some_and(CancelToken::is_cancelled);
            (last, root, keep)
        },
    )?;
    assert_report(
        &r_cascade,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 4. O(N) `CancelGroup` construction + cooperative `eval_par_bool_serial` over N lanes.
    let serial = SerialScheduler;
    let r_group = check_scaling(
        "cancel_group_eval_serial_on",
        512,
        3,
        |n| n,
        |&n| {
            let out = eval_par_bool_serial::<u32, _>(RtParBoolOp::And, true, &serial, n, |_, _| {
                ParBoolLaneResult::Bool(true)
            });
            std::hint::black_box(out)
        },
    )?;
    assert_report(
        &r_group,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 5. O(N) `CancelGroup::cancel_all_except` across N pre-built lanes (zero heap alloc!).
    let r_cancel_all = check_scaling_fresh(
        "cancel_group_cancel_all_except_on",
        1_024,
        3,
        CancelGroup::new,
        |group| {
            group.cancel_all_except(0);
            let last = group.is_lane_cancelled(group.lane_count() - 1);
            (last, group)
        },
    )?;
    assert_report(
        &r_cancel_all,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        O1_CAP,
    );

    // 5b. O(1) zero-alloc `CancelToken::cancel()` after creating/dropping N ephemeral children.
    //     Uses 63-multiple `small_n = 504` so residual weak slots match across 1x -> 8x.
    let r_dropped = check_scaling_fresh(
        "cancel_after_dropped_children_o1",
        504,
        3,
        |n| {
            let mut roots = Vec::with_capacity(64);
            for _ in 0..64 {
                let root = CancelToken::new();
                for _ in 0..n {
                    let _ephemeral = root.child();
                }
                roots.push(root);
            }
            roots
        },
        |roots| {
            let mut cancelled = 0usize;
            for r in &roots {
                r.cancel();
                cancelled += usize::from(r.is_cancelled());
            }
            (cancelled, roots)
        },
    )?;
    assert_report(&r_dropped, BytesExpectation::ExpectZero, O1_CAP, O1_CAP);

    // 6. Negative controls: prove both quadratic work and unexpected allocation are caught.
    let r_quad = check_scaling(
        "negative_control_quadratic",
        128,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut sum = 0u64;
            for &a in xs {
                for &b in xs {
                    sum = sum.wrapping_add(std::hint::black_box(a) ^ b);
                }
            }
            std::hint::black_box(sum)
        },
    );
    assert!(
        matches!(r_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must trip WorkLimitExceeded, got {r_quad:?}"
    );
    eprintln!("[r6_cancel_group_scaling] negative_control_quadratic rejected: {r_quad:?}");
    assert!(
        r_group.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "allocating workload must fail ExpectZero"
    );
    Ok(())
}
