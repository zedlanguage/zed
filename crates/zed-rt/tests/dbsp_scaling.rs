//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `zed_rt::dbsp` (`R5-02a/delay-op`, `design/03-05 §§5.1–5.5`).
//!
//! Enforces:
//! - `dbsp_delay_ring_steady_swap_zero_alloc_2048_to_16384`: `O(n)` (`<= 9.0x` work,
//!   strictly `0 -> 0` B `ExpectZero`, bounded `O(1)` retained slots `depth = 8`),
//! - `dbsp_pipeline_diff_distinct_window_integrate_1024_to_8192`: `O(n log |state|)`
//!   (`<= 9.0x` work & bytes, `MustAllocate`, bounded `active_windows() <= 1`),
//! - `dbsp_kway_altneu_join_linear_k_2_to_16`: `O(k)` linear `k`-term scaling as
//!   join arity scales `k = 2 -> 16` (`<= 9.0x` work & bytes, `MustAllocate`,
//!   ruling out `2^k` exponential blowup),
//! - `dbsp_frontier_antichain_diamond_1024_to_8192`: `O(n)` (`<= 9.0x` work & bytes,
//!   `MustAllocate`) advancing a glitch-free diamond `WaveScheduler` + `FrontierAntichain`,
//! - Explicit negative controls proving the linear (`< 10.5x`), sublinear (`<= 2.0x`),
//!   and zero-alloc (`ExpectZero`) bounds all reject regressions.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::{
    DbspDistinctPipeline, DbspError, DbspKWayJoinCircuit, FrontierAntichain, LatePolicy, OrderMode,
    PathGraph, PathSummary, TumblingWindow, WaveScheduler, WaveStamp, ZBatch, ZDelay,
    ZDifferentiator, ZEntry, ZIntegrator,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

const SUBLINEAR_MAX: f64 = 2.0;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[dbsp_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    min_work: f64,
    max_work: f64,
    max_bytes: f64,
) -> TestResult {
    log_report(rep);
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn build_diamond_graph() -> Result<PathGraph, DbspError> {
    let mut g = PathGraph::new(4, 0);
    let z = PathSummary::zero(0);
    g.add_edge(0, 1, z.clone())?;
    g.add_edge(0, 2, z.clone())?;
    g.add_edge(1, 3, z.clone())?;
    g.add_edge(2, 3, z)?;
    Ok(g)
}

#[test]
fn dbsp_hardware_pmu_scaling_suite() -> TestResult {
    // 1. Steady-state z^{-8} delay ring over N = 2_048 -> 16_384 waves:
    //    strictly 0 -> 0 B ExpectZero on ring-slot swaps and bounded depth = 8!
    let r_delay = check_scaling_fresh(
        "dbsp_delay_ring_steady_swap_zero_alloc_2048_to_16384",
        2_048,
        3,
        |n| {
            let mut delay = ZDelay::<i64, i64>::new(8).expect("delay depth 8");
            for i in 0..8i64 {
                let _ = delay.step(ZBatch::singleton(i, i * 3, 1));
            }
            let batches: Vec<ZBatch<i64, i64>> = (0..n)
                .map(|i| ZBatch::singleton(i as i64, (i as i64) + 1, 1))
                .collect();
            (delay, batches)
        },
        |(mut delay, mut batches)| {
            let mut weight_acc = 0i64;
            for slot in &mut batches {
                let incoming = std::mem::replace(slot, ZBatch::empty());
                let out = delay.step(incoming);
                weight_acc = weight_acc.wrapping_add(out.len() as i64);
                *slot = out;
            }
            assert_eq!(delay.depth(), 8);
            black_box((delay, batches, weight_acc))
        },
    )?;
    assert_linear(
        &r_delay,
        BytesExpectation::ExpectZero,
        5.0,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 2. Advancing N = 1_024 -> 8_192 waves through D -> diff_distinct -> tumbling_window -> I
    //    with bounded active_windows() <= 1 and <= 9.0x work & bytes.
    let r_pipe = check_scaling_fresh(
        "dbsp_pipeline_diff_distinct_window_integrate_1024_to_8192",
        1_024,
        3,
        |n| {
            let diff = ZDifferentiator::<i64, i64>::new();
            let distinct = DbspDistinctPipeline::<i64, i64>::new();
            let win = TumblingWindow::<i64, i64>::new(8, 0, LatePolicy::Drop).expect("window");
            let integ = ZIntegrator::<i64, i64>::new();
            let closed_cap = (n / 8) + 2;
            (
                n,
                diff,
                distinct,
                win,
                integ,
                Vec::with_capacity(closed_cap),
            )
        },
        |(n, mut diff, mut distinct, mut win, mut integ, mut closed_all)| {
            for t in 0..n as i64 {
                let snap = ZBatch::singleton(t % 64, t % 16, 1);
                let delta = diff.step(snap).expect("diff step");
                let d_out = distinct.step_delta(&delta).expect("diff_distinct");
                for e in d_out.entries() {
                    let outcome = win.push(t, e.key, e.val, e.weight).expect("window push");
                    for cw in outcome.closed {
                        integ.step(&cw.entries).expect("integrate closed window");
                        closed_all.push(cw);
                    }
                }
            }
            assert!(win.active_windows() <= 1);
            black_box((diff, distinct, win, integ, closed_all))
        },
    )?;
    assert_linear(
        &r_pipe,
        BytesExpectation::MustAllocate,
        5.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 3. Linear k-way AltNeu join scaling k = 2 -> 16 (proving linear k-term cost, NOT 2^k!).
    let r_kway = check_scaling_fresh(
        "dbsp_kway_altneu_join_linear_k_2_to_16",
        2,
        3,
        |k| {
            let mut circuit = DbspKWayJoinCircuit::<i64, i64>::new(k).expect("k-way circuit");
            let base: Vec<ZBatch<i64, i64>> = (0..k)
                .map(|r| {
                    let entries: Vec<ZEntry<i64, i64>> = (0..128i64)
                        .map(|key| ZEntry::new(key, (r as i64) * 1_000 + key, 1))
                        .collect();
                    ZBatch::from_canonical_checked(entries).expect("canonical base")
                })
                .collect();
            let _ = circuit.step_deltas(&base).expect("warm base join");
            let wave_deltas: Vec<Vec<ZBatch<i64, i64>>> = (0..64usize)
                .map(|step| {
                    let target_rel = step % k;
                    let key = (step as i64) % 128;
                    (0..k)
                        .map(|r| {
                            if r == target_rel {
                                ZBatch::singleton(key, (r as i64) * 1_000 + key, 1)
                            } else {
                                ZBatch::empty()
                            }
                        })
                        .collect()
                })
                .collect();
            (circuit, wave_deltas, Vec::with_capacity(64))
        },
        |(mut circuit, wave_deltas, mut outs)| {
            for deltas in &wave_deltas {
                outs.push(circuit.step_deltas(deltas).expect("k-way step"));
            }
            black_box((circuit, wave_deltas, outs))
        },
    )?;
    // `f(k) = C_{stage+integ} + c * (k - 1)` grows ~3.3x from k = 2 to k = 16
    // (clearly non-constant >= 2.5x and strictly linear <= 9.0x vs 16,384x for 2^k).
    assert_linear(
        &r_kway,
        BytesExpectation::MustAllocate,
        2.5,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. Frontier antichain + glitch-free diamond scheduler over 1_024 -> 8_192 waves.
    let r_frontier = check_scaling_fresh(
        "dbsp_frontier_antichain_diamond_1024_to_8192",
        1_024,
        3,
        |n| {
            let g = build_diamond_graph().expect("diamond graph");
            let sched = WaveScheduler::<i64>::from_graph(&g, OrderMode::Lex).expect("scheduler");
            (n, sched, Vec::with_capacity(n))
        },
        |(n, mut sched, mut drained_counts)| {
            for epoch in 0..n as u64 {
                let s = WaveStamp::root(epoch);
                sched.mark_inflight(1, s.clone()).expect("mark left");
                sched.mark_inflight(2, s.clone()).expect("mark right");
                sched
                    .buffer_output(3, s.clone(), epoch as i64)
                    .expect("buf");
                sched.mark_complete(1, &s).expect("done left");
                let mid = sched.drain_ready(3).expect("mid drain");
                assert!(mid.is_empty());
                sched.mark_complete(2, &s).expect("done right");
                let ready = sched.drain_ready(3).expect("final drain");
                assert_eq!(ready.len(), 1);
                drained_counts.push(ready);
            }
            black_box((sched, drained_counts))
        },
    )?;
    assert_linear(
        &r_frontier,
        BytesExpectation::MustAllocate,
        5.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 5. Negative control A: linear scan MUST fail Sublinear(<= 2.0x).
    let neg_sub = check_scaling(
        "dbsp_linear_neg_control_for_sublinear",
        512,
        3,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut sum = 0i64;
            for &x in xs {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear {
            max_ratio: SUBLINEAR_MAX,
        }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // 6. Negative control B: heap allocation MUST fail ExpectZero.
    let neg_alloc = check_scaling(
        "dbsp_alloc_neg_control_for_expect_zero",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 7. Negative control C: O(n^2) loop MUST fail < 10.5x hard cap.
    let neg_quad = check_scaling(
        "dbsp_quadratic_neg_control",
        256,
        3,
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
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[dbsp_scaling] quadratic negative control rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}

#[test]
fn dbsp_frontier_concurrent_root_drain_1024_to_8192() -> TestResult {
    let rep = check_scaling_fresh(
        "dbsp_frontier_concurrent_root_drain_1024_to_8192",
        1_024,
        3,
        |n| -> Result<(FrontierAntichain, usize), DbspError> {
            let mut fr = FrontierAntichain::new();
            for e in 0..n as u64 {
                fr.add_inflight(WaveStamp::root(e))?;
            }
            Ok((fr, n))
        },
        |setup_res| -> Result<FrontierAntichain, DbspError> {
            let (mut fr, n) = setup_res?;
            for e in 0..n as u64 {
                fr.complete_inflight(&WaveStamp::root(e))?;
            }
            assert_eq!(fr.active_len(), 0);
            Ok(black_box(fr))
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::ExpectZero,
        5.0,
        PREFERRED_RATIO,
        1.0,
    )?;
    Ok(())
}

struct Depth2WaveFixture {
    sched: WaveScheduler<i64>,
    blockers: Vec<WaveStamp>,
    targets: Vec<WaveStamp>,
}

#[test]
fn dbsp_wave_sched_concurrent_depth2_1024_to_8192() -> TestResult {
    let rep = check_scaling_fresh(
        "dbsp_wave_sched_concurrent_depth2_1024_to_8192",
        1_024,
        3,
        |n| -> Result<Depth2WaveFixture, DbspError> {
            let mut g = PathGraph::new(2, 2);
            g.add_edge(0, 1, PathSummary::zero(2))?;
            let mut sched = WaveScheduler::<i64>::from_graph(&g, OrderMode::Wave)?;
            // Hold epoch-0 `(0, [0, 9])` active so every `(e, [0, 9])` for `e >= 1`
            // is product-dominated out of `frontier()` and exercises `min_active_in_epoch`.
            sched.mark_inflight(0, WaveStamp::new(0, vec![0, 9]))?;
            let mut blockers = Vec::with_capacity(n);
            let mut targets = Vec::with_capacity(n);
            for e in 1..=(n as u64) {
                let b = WaveStamp::new(e, vec![0, 9]);
                let t = WaveStamp::new(e, vec![1, 0]);
                sched.mark_inflight(0, b.clone())?;
                blockers.push(b);
                targets.push(t);
            }
            Ok(Depth2WaveFixture {
                sched,
                blockers,
                targets,
            })
        },
        |setup_res| -> Result<(Depth2WaveFixture, usize), DbspError> {
            let mut fx = setup_res?;
            let mut ready_count = 0usize;
            for (b, t) in fx.blockers.iter().zip(&fx.targets) {
                assert!(!fx.sched.is_sink_stamp_ready(1, t)?);
                fx.sched.mark_complete(0, b)?;
                assert!(fx.sched.is_sink_stamp_ready(1, t)?);
                ready_count += 1;
            }
            Ok(black_box((fx, ready_count)))
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        5.0,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;
    Ok(())
}
