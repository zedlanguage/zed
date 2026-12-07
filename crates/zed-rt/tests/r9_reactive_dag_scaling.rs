//! Hardware-PMU `1x -> 8x` scaling verification for `zed_rt::reactive_dag`
//! (`R9-01c/reactive-engine`, `ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Verifies with ZERO setup/teardown noise inside measured closures:
//! 1. `r9_reactive_dag_sublinear_wave_update_256_to_2048`: **sublinear `<= 1.5x`**
//!    incremental wave update mutating 1 input on an `8x` larger DAG (`256 -> 2,048` nodes)
//!    where `InitOnce` + untouched cones are skipped and narrow-waist early cutoff halts downstream!
//! 2. `r9_reactive_dag_init_once_read_o1_expect_zero`: `O(1)` `<= 1.5x` `0 -> 0 B`
//!    `ExpectZero` direct indexed `read_init_once_slot` across `1,024 -> 8,192` slots!
//! 3. `r9_reactive_dag_compile_linear_128_to_1024`: `O(V + E)` `<= 9.0x` `MustAllocate`
//!    `ReactiveDag::compile` with `release_all` running in `Drop` outside the measured region (`live_objects() == 0`)!
//! 4. Quadratic (`WorkLimitExceeded`), `ExpectZero` (`UnexpectedAllocation`), and
//!    `Sublinear` (`SublinearLimitExceeded`) negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::reactive_dag::{
    ReactiveDag, ReactiveDagConfig, RtAction, RtNodeId, RtNodeSpec, RtOp, RtStratum,
};
use zed_rt::{OwnedWord, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

/// Releases all retained [`OwnedWord`]s cleanly OUTSIDE the measured closure when dropped.
struct DagDropGuard {
    heap: RtHeap,
    dag: ReactiveDag,
    metric_tag: usize,
}

impl Drop for DagDropGuard {
    fn drop(&mut self) {
        let _ = black_box(self.metric_tag);
        let _ = self.dag.release_all(&mut self.heap);
        assert_eq!(
            self.heap.live_objects(),
            0,
            "DAG leak detected in drop guard"
        );
    }
}

fn mk_node(
    id: u32,
    stratum: RtStratum,
    action: RtAction,
    op: RtOp,
    inputs: Vec<u32>,
) -> RtNodeSpec {
    RtNodeSpec {
        id: RtNodeId(id),
        stratum,
        action,
        op,
        inputs: inputs.into_iter().map(RtNodeId).collect(),
        is_untrusted: false,
        is_secret: false,
    }
}

/// Builds a DAG of `n + 5` nodes:
/// - `n / 2` `InitOnce` chain nodes (reused in `O(1)` on waves >= 1),
/// - active narrow-waist reactive branch (`InputSlot(1) -> Add -> ThresholdGt(100_000)`),
/// - `n / 2` downstream nodes behind the checkpoint (skipped on early cutoff!).
fn build_wave_specs(n: usize) -> (Vec<RtNodeSpec>, Vec<RtNodeId>) {
    let mut specs = Vec::with_capacity(n + 8);
    specs.push(mk_node(
        0,
        RtStratum::Static,
        RtAction::FoldStatic,
        RtOp::ConstInt(7),
        vec![],
    ));
    specs.push(mk_node(
        1,
        RtStratum::InitOnce,
        RtAction::HoistInitOnce,
        RtOp::InputSlot(0),
        vec![],
    ));
    let init_len = n / 2;
    let mut prev_init = 1u32;
    for _ in 0..init_len {
        let id = specs.len() as u32;
        specs.push(mk_node(
            id,
            RtStratum::InitOnce,
            RtAction::HoistInitOnce,
            RtOp::Add,
            vec![prev_init, 0],
        ));
        prev_init = id;
    }

    let in_slot = specs.len() as u32;
    specs.push(mk_node(
        in_slot,
        RtStratum::WaveReactive,
        RtAction::InlineRecompute,
        RtOp::InputSlot(1),
        vec![],
    ));
    let add_id = specs.len() as u32;
    specs.push(mk_node(
        add_id,
        RtStratum::WaveReactive,
        RtAction::InlineRecompute,
        RtOp::Add,
        vec![in_slot, prev_init],
    ));
    let waist_id = specs.len() as u32;
    specs.push(mk_node(
        waist_id,
        RtStratum::WaveReactive,
        RtAction::MemoCheckpoint { max_entries: 64 },
        RtOp::ThresholdGt(100_000),
        vec![add_id],
    ));

    let down_len = n - init_len;
    let mut prev_down = waist_id;
    for _ in 0..down_len {
        let id = specs.len() as u32;
        specs.push(mk_node(
            id,
            RtStratum::WaveReactive,
            RtAction::InlineRecompute,
            RtOp::Not,
            vec![prev_down],
        ));
        prev_down = id;
    }
    (specs, vec![RtNodeId(prev_down)])
}

fn setup_warmed_dag(n: usize) -> Option<(RtHeap, ReactiveDag)> {
    let mut heap = RtHeap::new();
    let (specs, outs) = build_wave_specs(n);
    let mut dag =
        ReactiveDag::compile(&mut heap, specs, outs, ReactiveDagConfig::balanced()).ok()?;
    dag.set_input(&mut heap, 0, OwnedWord::int(1)).ok()?;
    let (w0, _) = dag
        .eval_wave(&mut heap, vec![(1, OwnedWord::int(10))])
        .ok()?;
    for w in w0 {
        heap.release(w).ok()?;
    }
    Some((heap, dag))
}

fn log_report(rep: &ScalingReport) {
    println!(
        "[r9_reactive_dag_scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        rep.name,
        rep.metric,
        rep.small_n,
        rep.large_n,
        rep.work_small,
        rep.work_large,
        rep.work_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.bytes_ratio,
    );
}

#[test]
fn r9_reactive_dag_sublinear_wave_update_256_to_2048() -> BenchRes {
    let mut setup_ok = true;
    let rep = check_scaling_fresh(
        "r9_reactive_dag_sublinear_wave_update",
        256,
        5,
        |n| match setup_warmed_dag(n) {
            Some(pair) => Some(pair),
            None => {
                setup_ok = false;
                None
            }
        },
        |pair_opt| -> Option<DagDropGuard> {
            let (mut heap, mut dag) = pair_opt?;
            let mut cutoffs = 0usize;
            for step in 1..=8_i64 {
                if let Ok((outs, tel)) =
                    dag.eval_wave(&mut heap, vec![(1, OwnedWord::int(10 + step))])
                {
                    cutoffs += tel.early_cutoffs;
                    for w in outs {
                        let _ = heap.release(w);
                    }
                }
            }
            assert_eq!(cutoffs, 8, "expected 8 early cutoffs across 8 waves");
            Some(DagDropGuard {
                heap,
                dag,
                metric_tag: black_box(cutoffs),
            })
        },
    )?;
    assert!(setup_ok, "warmed DAG setup failed");
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= 1.5, "sublinear wave bytes {:.2}x > 1.5x", br);
    }
    Ok(())
}

#[test]
fn r9_reactive_dag_init_once_read_o1_expect_zero() -> BenchRes {
    let mut setup_ok = true;
    let rep = check_scaling(
        "r9_reactive_dag_init_once_read_o1",
        1_024,
        5,
        |n| -> Option<(DagDropGuard, Vec<RtNodeId>)> {
            let Some((heap, dag)) = setup_warmed_dag(n) else {
                setup_ok = false;
                return None;
            };
            let init_end = (n / 2) + 2;
            let queries: Vec<RtNodeId> = (0..128)
                .map(|i| RtNodeId((1 + ((i * 131) % init_end)) as u32))
                .collect();
            Some((
                DagDropGuard {
                    heap,
                    dag,
                    metric_tag: 0,
                },
                queries,
            ))
        },
        |opt| {
            let mut acc = 0i64;
            if let Some((guard, queries)) = opt {
                for &nid in queries {
                    if let Some(w) = guard.dag.read_init_once_slot(nid)
                        && let Some(v) = w.as_int()
                    {
                        acc = acc.wrapping_add(v);
                    }
                }
            }
            black_box(acc)
        },
    )?;
    assert!(setup_ok, "init-once fixture setup failed");
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn r9_reactive_dag_compile_linear_128_to_1024() -> BenchRes {
    let rep = check_scaling_fresh(
        "r9_reactive_dag_compile_linear",
        128,
        5,
        build_wave_specs,
        |(specs, outs)| -> Option<DagDropGuard> {
            let mut heap = RtHeap::new();
            let dag =
                ReactiveDag::compile(&mut heap, specs, outs, ReactiveDagConfig::balanced()).ok()?;
            let tag = dag
                .read_static_slot(RtNodeId(0))
                .and_then(|w| w.as_int())
                .unwrap_or(0) as usize;
            Some(DagDropGuard {
                heap,
                dag,
                metric_tag: black_box(tag),
            })
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO && !rep.above_preferred,
        "compile work {:.2}x > preferred {:.1}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO, "compile bytes {:.2}x > 9.0x", br);
    }
    Ok(())
}

#[test]
fn r9_reactive_dag_scaling_negative_controls_fail_as_expected() -> BenchRes {
    let quad = check_scaling(
        "neg_quadratic_reactive_dag",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i + j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_expect_zero_reactive_dag",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<i64> = (0..n as i64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        alloc_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

fn setup_memo_churn_dag(warmup_waves: usize) -> Option<(RtHeap, ReactiveDag)> {
    let mut heap = RtHeap::new();
    let specs = vec![
        mk_node(
            0,
            RtStratum::WaveReactive,
            RtAction::InlineRecompute,
            RtOp::InputSlot(0),
            vec![],
        ),
        mk_node(
            1,
            RtStratum::WaveReactive,
            RtAction::MemoCheckpoint { max_entries: 16 },
            RtOp::Add,
            vec![0, 0],
        ),
    ];
    let mut dag = ReactiveDag::compile(
        &mut heap,
        specs,
        vec![RtNodeId(1)],
        ReactiveDagConfig::balanced(),
    )
    .ok()?;
    for w in 0..warmup_waves as i64 {
        let (outs, _) = dag
            .eval_wave(&mut heap, vec![(0, OwnedWord::int(w))])
            .ok()?;
        for o in outs {
            heap.release(o).ok()?;
        }
    }
    Some((heap, dag))
}

#[test]
fn r9_reactive_dag_p0_2_distinct_waves_linear_and_steady_state_o1() -> BenchRes {
    // 1. Linear 500 -> 4,000 distinct waves on bounded max_entries=16 memo checkpoint (<= 9.0x).
    let lin_rep = check_scaling_fresh(
        "r9_reactive_dag_p0_2_distinct_waves_500_to_4000",
        500,
        5,
        |n| (n, setup_memo_churn_dag(0)),
        |(n, pair_opt)| -> Option<DagDropGuard> {
            let (mut heap, mut dag) = pair_opt?;
            let mut acc = 0i64;
            for i in 0..n as i64 {
                if let Ok((outs, _)) = dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(i))]) {
                    acc = acc.wrapping_add(outs[0].as_int().unwrap_or(0));
                    for o in outs {
                        let _ = heap.release(o);
                    }
                }
            }
            let st = dag.memo_queue_stats();
            assert!(st.node_max <= 2 * st.live + 16);
            Some(DagDropGuard {
                heap,
                dag,
                metric_tag: black_box(acc as usize),
            })
        },
    )?;
    log_report(&lin_rep);
    lin_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    lin_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(lin_rep.work_ratio < HARD_LIMIT_RATIO && !lin_rep.above_preferred);
    assert!(lin_rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));

    // 2. Steady-state 32 waves AFTER 500 -> 4,000 distinct warmup waves stays O(1) (<= 1.5x)!
    let o1_rep = check_scaling_fresh(
        "r9_reactive_dag_p0_2_steady_state_after_warmup_500_to_4000",
        500,
        5,
        |n| (n, setup_memo_churn_dag(n)),
        |(n, pair_opt)| -> Option<DagDropGuard> {
            let (mut heap, mut dag) = pair_opt?;
            let mut acc = 0i64;
            for i in 0..32i64 {
                if let Ok((outs, _)) =
                    dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(n as i64 + i))])
                {
                    acc = acc.wrapping_add(outs[0].as_int().unwrap_or(0));
                    for o in outs {
                        let _ = heap.release(o);
                    }
                }
            }
            Some(DagDropGuard {
                heap,
                dag,
                metric_tag: black_box(acc as usize),
            })
        },
    )?;
    log_report(&o1_rep);
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(o1_rep.bytes_ratio.is_some_and(|r| r <= 1.5));
    Ok(())
}
