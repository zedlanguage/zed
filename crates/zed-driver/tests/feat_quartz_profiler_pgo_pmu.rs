//! Feature #6: Post-Hoc Quartz Multi-Core Critical-Path Profiler, Untrusted PGO Profile
//! Fail-Closed Invariance (4-Way Parity), and Core-0 Hardware-PMU `1x -> 8x` Scaling Suite.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test -p zed-driver \
//!   --test feat_quartz_profiler_pgo_pmu -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_driver::quartz_prof::{
    QuartzError, TraceEdge, TraceSpan, TraceTaskKind, WaitKind, WorkStealingTrace,
    analyze_quartz_trace, quartz_report_to_pgo,
};
use zed_opt::pgo_profile::{
    UntrustedPgoProfile, build_pgo_advisory_plan, encode_pgo_binary, parse_untrusted_pgo_binary,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn make_span(
    task_id: u32,
    fn_id: u32,
    worker_id: u16,
    kind: TraceTaskKind,
    window: (u64, u64),
    wait: (u64, WaitKind),
) -> TraceSpan {
    TraceSpan {
        task_id,
        fn_id,
        worker_id,
        kind,
        start_ns: window.0,
        end_ns: window.1,
        wait_ns: wait.0,
        wait_kind: wait.1,
    }
}

fn build_linear_dag_trace(n: usize) -> WorkStealingTrace {
    let mut spans = Vec::with_capacity(n);
    let mut edges = Vec::with_capacity(n.saturating_sub(1));
    for i in 0..n {
        let tid = i as u32;
        let t0 = (i as u64) * 100;
        let kind = match i % 4 {
            0 => TraceTaskKind::SerialRoot,
            1 => TraceTaskKind::ParForkBranch,
            2 => TraceTaskKind::DagScheduleChunk,
            _ => TraceTaskKind::JoinBarrier,
        };
        let (wait_ns, wait_kind) = if i % 4 == 3 {
            (15, WaitKind::BarrierWait)
        } else {
            (0, WaitKind::None)
        };
        spans.push(make_span(
            tid,
            (i % 8) as u32,
            (i % 4) as u16,
            kind,
            (t0, t0 + 80),
            (wait_ns, wait_kind),
        ));
        if i > 0 {
            edges.push(TraceEdge {
                from_task: tid - 1,
                to_task: tid,
                handoff_ns: 5,
            });
        }
    }
    WorkStealingTrace {
        num_workers: 4,
        spans,
        edges,
    }
}

fn build_linear_pgo_binary(n: usize) -> Vec<u8> {
    let mut prof = UntrustedPgoProfile::empty();
    for i in 0..n {
        let fid = (i % 16) as u32;
        let site = i as u32;
        prof.record_entry(fid, 100);
        prof.record_edge(fid, site, site + 1, 80);
        prof.record_edge(fid, site, site + 2, 20);
        prof.record_call(fid, site, 50);
    }
    encode_pgo_binary(&prof)
}

#[test]
fn quartz_profiler_determinism_attribution_and_errors() -> TestRes {
    // 1. Overlapping multi-core ParFork + DagSchedule diamond trace:
    //    t0 (SerialRoot, fn 1, [0..100], alone=100)
    //      -> t1 (ParForkBranch, fn 2, [100..300], busy=160, lock=40)
    //      -> t2 (ParForkBranch, fn 3, [100..200], busy=100, steal_wait=0)
    //      -> t3 (DagScheduleChunk, fn 4, [200..260], busy=50, steal_wait=10)
    //    t1 + t3 -> t4 (JoinBarrier, fn 5, [300..360], busy=40, barrier=20, alone=60)
    let trace = WorkStealingTrace {
        num_workers: 4,
        spans: vec![
            make_span(
                0,
                1,
                0,
                TraceTaskKind::SerialRoot,
                (0, 100),
                (0, WaitKind::None),
            ),
            make_span(
                1,
                2,
                0,
                TraceTaskKind::ParForkBranch,
                (100, 300),
                (40, WaitKind::LockContention),
            ),
            make_span(
                2,
                3,
                1,
                TraceTaskKind::ParForkBranch,
                (100, 200),
                (0, WaitKind::None),
            ),
            make_span(
                3,
                4,
                1,
                TraceTaskKind::DagScheduleChunk,
                (200, 260),
                (10, WaitKind::StealQueueWait),
            ),
            make_span(
                4,
                5,
                0,
                TraceTaskKind::JoinBarrier,
                (300, 360),
                (20, WaitKind::BarrierWait),
            ),
        ],
        edges: vec![
            TraceEdge {
                from_task: 0,
                to_task: 1,
                handoff_ns: 5,
            },
            TraceEdge {
                from_task: 0,
                to_task: 2,
                handoff_ns: 5,
            },
            TraceEdge {
                from_task: 2,
                to_task: 3,
                handoff_ns: 5,
            },
            TraceEdge {
                from_task: 1,
                to_task: 4,
                handoff_ns: 10,
            },
            TraceEdge {
                from_task: 3,
                to_task: 4,
                handoff_ns: 10,
            },
        ],
    };

    let rep1 = analyze_quartz_trace(&trace)?;
    let rep2 = analyze_quartz_trace(&trace)?;
    assert_eq!(
        rep1, rep2,
        "Quartz critical-path report must be bit-deterministic"
    );

    // Critical path: t0 (100) + 5 + t1 (200) + 10 + t4 (60) = 375 ns.
    assert_eq!(rep1.critical_path_ns, 375);
    assert_eq!(rep1.critical_path_tasks, vec![0, 1, 4]);
    assert_eq!(rep1.total_wall_ns, 360);
    assert_eq!(rep1.total_locks_ns, 60); // 40 (LockContention) + 20 (BarrierWait), NOT 10 (StealQueueWait)
    assert_eq!(rep1.per_fn[&1].alone_ns, 100);
    assert_eq!(rep1.per_fn[&2].locks_ns, 40);
    assert_eq!(rep1.per_fn[&2].busy_ns, 160);
    assert_eq!(rep1.per_fn[&2].alone_ns, 40); // [260..300] only t1 active
    assert_eq!(rep1.per_fn[&4].locks_ns, 0); // StealQueueWait is not lock contention
    assert_eq!(rep1.per_fn[&5].alone_ns, 60);
    assert_eq!(rep1.per_fn[&2].critical_path_ns, 200);
    assert_eq!(rep1.per_fn[&3].critical_path_ns, 0);

    // Export Quartz report -> UntrustedPgoProfile and verify hot ranking.
    let pgo = quartz_report_to_pgo(&rep1);
    let plan = build_pgo_advisory_plan(&pgo, &[], &[], 32, 1);
    assert_eq!(plan.hot_fn_order.first().copied(), Some(2));

    // Non-overlapping fast path test.
    let linear_rep = analyze_quartz_trace(&build_linear_dag_trace(8))?;
    assert_eq!(linear_rep.critical_path_tasks.len(), 8);

    // Exercise every fail-closed QuartzError variant and Display formatting.
    let empty_err = analyze_quartz_trace(&WorkStealingTrace {
        num_workers: 0,
        spans: vec![],
        edges: vec![],
    })
    .unwrap_err();
    assert_eq!(empty_err, QuartzError::EmptyTrace);
    assert!(!empty_err.to_string().is_empty());

    let dup_err = analyze_quartz_trace(&WorkStealingTrace {
        num_workers: 2,
        spans: vec![
            make_span(
                7,
                1,
                0,
                TraceTaskKind::SerialRoot,
                (0, 10),
                (0, WaitKind::None),
            ),
            make_span(
                7,
                2,
                1,
                TraceTaskKind::SerialRoot,
                (10, 20),
                (0, WaitKind::None),
            ),
        ],
        edges: vec![],
    })
    .unwrap_err();
    assert_eq!(dup_err, QuartzError::DuplicateTaskId(7));
    assert!(dup_err.to_string().contains("7"));

    let bad_time = analyze_quartz_trace(&WorkStealingTrace {
        num_workers: 1,
        spans: vec![make_span(
            3,
            1,
            0,
            TraceTaskKind::SerialRoot,
            (50, 10),
            (0, WaitKind::None),
        )],
        edges: vec![],
    })
    .unwrap_err();
    assert_eq!(bad_time, QuartzError::InvalidSpanTiming(3));
    assert!(bad_time.to_string().contains("3"));

    let unk_edge = analyze_quartz_trace(&WorkStealingTrace {
        num_workers: 1,
        spans: vec![make_span(
            0,
            1,
            0,
            TraceTaskKind::SerialRoot,
            (0, 10),
            (0, WaitKind::None),
        )],
        edges: vec![TraceEdge {
            from_task: 0,
            to_task: 99,
            handoff_ns: 0,
        }],
    })
    .unwrap_err();
    assert_eq!(
        unk_edge,
        QuartzError::UnknownEdgeTask {
            from_task: 0,
            to_task: 99
        }
    );
    assert!(unk_edge.to_string().contains("99"));

    let cyc_err = analyze_quartz_trace(&WorkStealingTrace {
        num_workers: 2,
        spans: vec![
            make_span(
                0,
                1,
                0,
                TraceTaskKind::ParForkBranch,
                (0, 10),
                (0, WaitKind::None),
            ),
            make_span(
                1,
                2,
                1,
                TraceTaskKind::ParForkBranch,
                (10, 20),
                (0, WaitKind::None),
            ),
        ],
        edges: vec![
            TraceEdge {
                from_task: 0,
                to_task: 1,
                handoff_ns: 0,
            },
            TraceEdge {
                from_task: 1,
                to_task: 0,
                handoff_ns: 0,
            },
        ],
    })
    .unwrap_err();
    assert_eq!(cyc_err, QuartzError::CycleDetected);
    assert!(cyc_err.to_string().contains("cycle"));

    Ok(())
}

#[test]
fn quartz_pgo_core0_pmu_scaling_and_negative_controls() -> TestRes {
    // Positive #1: O(V + E) Quartz critical-path attribution scales linearly 1x -> 8x on Core 0.
    let rep_q = check_scaling(
        "feat6_quartz_critical_path_linear",
        256,
        3,
        build_linear_dag_trace,
        |trace| {
            let r = analyze_quartz_trace(trace).expect("valid linear trace");
            black_box(r.critical_path_ns ^ (r.critical_path_tasks.len() as u64))
        },
    )?;
    eprintln!(
        "PMU quartz_analyze: work_s={} work_l={} ratio={:.2}x",
        rep_q.work_small, rep_q.work_large, rep_q.work_ratio
    );
    rep_q.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep_q.work_ratio <= PREFERRED_RATIO,
        "quartz ratio exceeded preferred: {rep_q:?}"
    );

    // Positive #2: O(V + E) untrusted PGO binary parser scales linearly 1x -> 8x on Core 0.
    let rep_pgo = check_scaling(
        "feat6_pgo_parse_binary_linear",
        256,
        3,
        build_linear_pgo_binary,
        |bytes| {
            let p = parse_untrusted_pgo_binary(bytes).expect("valid pgo binary");
            black_box(p.functions.len() as u64)
        },
    )?;
    eprintln!(
        "PMU pgo_parse_bin: work_s={} work_l={} ratio={:.2}x",
        rep_pgo.work_small, rep_pgo.work_large, rep_pgo.work_ratio
    );
    rep_pgo.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep_pgo.work_ratio <= PREFERRED_RATIO,
        "pgo ratio exceeded preferred: {rep_pgo:?}"
    );

    // Negative Control #1: O(n^2) quadratic workload MUST trip WorkLimitExceeded.
    let neg_quad = check_scaling(
        "feat6_neg_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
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

    // Negative Control #2: Allocating closure MUST fail BytesExpectation::ExpectZero.
    let neg_alloc = check_scaling(
        "feat6_neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..(n as u64)).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    neg_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    // Negative Control #3: O(1) constant-time workload MUST fail Linear { min_ratio: 3.0 }.
    let neg_const = check_scaling(
        "feat6_neg_constant_time",
        256,
        3,
        |n| n,
        |&n| black_box((n as u64).wrapping_mul(31).wrapping_add(7)),
    )?;
    assert!(
        neg_const
            .assert_work(WorkExpectation::Linear { min_ratio: 3.0 })
            .is_err()
    );

    Ok(())
}
