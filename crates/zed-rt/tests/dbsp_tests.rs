//! Comprehensive unit, DBSP fundamental-identity (`I(Q^Δ(D(s))) == Q(s[0..=t])`),
//! diamond glitch-freedom, tumbling-window corpus (`#16`, `#17`, `#18`, `#29`),
//! nested-stream `fix`, and strong-exception-safety test suite for `zed_rt::dbsp`
//! (`R5-02a/delay-op`, `design/03-05 §§5.1–5.5`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::error::Error;

use zed_rt::{
    CanonF64, CanonicalF64Sum, DbspDistinctPipeline, DbspError, DbspKWayJoinCircuit,
    FirstArrivalDedupWindow, FrontierAntichain, KeyedCoalescer, LatePolicy, LatestSignal,
    MergeStream, MergeTag, OrderMode, PamBudget, PamError, PathGraph, PathSummary, TumblingWindow,
    WaveScheduler, WaveStamp, ZBatch, ZDelay, ZDifferentiator, ZEntry, ZFloatTree, ZIntegrator,
    ZSetError,
};

type TestResult = Result<(), Box<dyn Error>>;

fn entry<K, V>(k: K, v: V, w: i64) -> ZEntry<K, V> {
    ZEntry::new(k, v, w)
}

fn batch_i64(rows: &[(i64, i64, i64)]) -> Result<ZBatch<i64, i64>, ZSetError> {
    ZBatch::from_unsorted(rows.iter().map(|&(k, v, w)| entry(k, v, w)))
}

fn batch_k_way_oracle(fulls: &[ZBatch<i64, i64>]) -> Result<ZBatch<i64, Vec<i64>>, ZSetError> {
    let mut acc: ZBatch<i64, Vec<i64>> = ZBatch::from_unsorted(
        fulls[0]
            .entries()
            .iter()
            .map(|e| entry(e.key, vec![e.val], e.weight)),
    )?;
    for rel in &fulls[1..] {
        let joined = acc.bilinear_join(rel)?;
        acc = ZBatch::from_unsorted(joined.into_entries().into_iter().map(|e| {
            let (mut prefix, last) = e.val;
            prefix.push(last);
            entry(e.key, prefix, e.weight)
        }))?;
    }
    Ok(acc)
}

#[test]
fn wave_stamp_orders_path_summaries_and_frontier_antichain() -> TestResult {
    let r0 = WaveStamp::root(0);
    let r1 = WaveStamp::root(1);
    let s10 = r1.enter_scope(0);
    let s12 = r1.enter_scope(2);
    let s20 = WaveStamp::new(2, vec![0]);
    let s21 = s20.advance_inner(1)?;

    assert_eq!(r0.depth(), 1);
    assert_eq!(s12.depth(), 2);
    assert_eq!(r0.leave_scope(), None);
    assert_eq!(s12.leave_scope(), Some(r1.clone()));
    assert_eq!(r0.advance_inner(1)?, r1);
    assert_eq!(s21, WaveStamp::new(2, vec![1]));

    // Lexicographic total order (shorter prefix precedes longer extension).
    assert_eq!(r1.cmp(&s10), Ordering::Less);
    assert_eq!(s12.cmp(&s20), Ordering::Less);
    assert_eq!(s12.partial_cmp(&s20), Some(Ordering::Less));

    // Product partial order: (1, 2) and (2, 0) are incomparable; depth mismatch is None.
    assert_eq!(s12.partial_cmp_product(&s20), None);
    assert!(!s12.le_product(&s20));
    assert!(!s20.le_product(&s12));
    assert_eq!(s10.partial_cmp_product(&s21), Some(Ordering::Less));
    assert_eq!(s21.partial_cmp_product(&s10), Some(Ordering::Greater));
    assert_eq!(s10.partial_cmp_product(&s10), Some(Ordering::Equal));
    assert_eq!(r1.partial_cmp_product(&s10), None);
    assert!(s10.le_product(&s21));

    // Checked overflow errors on WaveStamp & PathSummary.
    assert!(matches!(
        WaveStamp::root(u64::MAX).advance_inner(1),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        WaveStamp::new(0, vec![u64::MAX]).advance_inner(1),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        PathSummary::inner_step(1, 1, 1),
        Err(DbspError::InvalidWaveOrder { .. })
    ));

    let z1 = PathSummary::zero(1);
    let ep1 = PathSummary::epoch_step(1, 1);
    let in1 = PathSummary::inner_step(1, 0, 1)?;
    assert!(z1.is_zero());
    assert!(!ep1.is_zero());
    assert!(z1.dominates(&ep1));
    assert!(!ep1.dominates(&in1));
    let both = ep1.compose(&in1)?;
    assert_eq!(both.apply(&s10)?, WaveStamp::new(2, vec![1]));
    assert!(matches!(
        ep1.compose(&PathSummary::zero(0)),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        PathSummary::epoch_step(u64::MAX, 0).compose(&PathSummary::epoch_step(1, 0)),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        PathSummary::inner_step(1, 0, u64::MAX)?.compose(&in1),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        ep1.apply(&r0),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        PathSummary::epoch_step(1, 0).apply(&WaveStamp::root(u64::MAX)),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        in1.apply(&WaveStamp::new(0, vec![u64::MAX])),
        Err(DbspError::InvalidWaveOrder { .. })
    ));

    // PathGraph edge validation, positive feedback cycle convergence, and zero-cycle rejection.
    let mut g = PathGraph::new(3, 1);
    assert_eq!(g.node_count(), 3);
    assert!(matches!(
        g.add_edge(3, 0, z1.clone()),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        g.add_edge(0, 1, PathSummary::zero(0)),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    g.add_edge(0, 1, z1.clone())?;
    g.add_edge(1, 2, ep1.clone())?;
    g.add_edge(1, 2, in1.clone())?;
    g.add_edge(1, 0, in1.clone())?; // positive feedback cycle converges cleanly!
    let pairs = g.compute_all_pairs()?;
    // Two incomparable minimal summaries from 0 -> 2: (1, [0]) and (0, [1]).
    assert_eq!(pairs[0][2], vec![in1.clone(), ep1.clone()]);

    let mut bad_cycle = PathGraph::new(2, 0);
    bad_cycle.add_edge(0, 1, PathSummary::zero(0))?;
    bad_cycle.add_edge(1, 0, PathSummary::zero(0))?;
    assert!(matches!(
        bad_cycle.compute_all_pairs(),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        WaveScheduler::<i64>::from_graph(&bad_cycle, OrderMode::Lex),
        Err(DbspError::InvalidWaveOrder { .. })
    ));

    // FrontierAntichain: incomparable elements, refcounts, rebuild, and strong error safety.
    let mut fa = FrontierAntichain::default();
    assert_eq!(fa.active_len(), 0);
    assert!(fa.is_complete_product(&s10));
    assert!(fa.is_complete_lex(&s10));
    fa.add_inflight(s12.clone())?;
    fa.add_inflight(s12.clone())?;
    fa.add_inflight(s20.clone())?;
    fa.add_inflight(s21.clone())?; // dominated by (2, 0)
    assert_eq!(fa.active_len(), 3);
    assert_eq!(fa.frontier(), &[s12.clone(), s20.clone()]);
    assert!(!fa.is_complete_product(&s21));
    assert!(fa.is_complete_product(&s10));
    assert!(!fa.is_complete_lex(&s12));
    assert!(fa.is_complete_lex(&s10));

    // Completing unknown stamp fails without altering frontier.
    assert!(matches!(
        fa.complete_inflight(&s10),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert_eq!(fa.active_len(), 3);

    fa.complete_inflight(&s12)?; // count 2 -> 1
    assert_eq!(fa.frontier(), &[s12.clone(), s20.clone()]);
    fa.complete_inflight(&s21)?; // non-frontier removed cleanly
    assert_eq!(fa.frontier(), &[s12.clone(), s20.clone()]);
    fa.add_inflight(WaveStamp::new(3, vec![0]))?;
    fa.complete_inflight(&s20)?; // triggers frontier rebuild
    assert_eq!(fa.frontier(), &[s12.clone(), WaveStamp::new(3, vec![0])]);
    fa.complete_inflight(&s12)?;
    fa.complete_inflight(&WaveStamp::new(3, vec![0]))?;
    assert_eq!(fa.active_len(), 0);
    assert!(fa.frontier().is_empty());
    Ok(())
}

#[test]
fn wave_scheduler_diamond_glitch_freedom_order_modes_merge_and_latest() -> TestResult {
    // Diamond DAG: src(0) -> left(1) -> join(3), src(0) -> right(2) -> join(3).
    let mut diamond = PathGraph::new(4, 1);
    let z = PathSummary::zero(1);
    diamond.add_edge(0, 1, z.clone())?;
    diamond.add_edge(0, 2, z.clone())?;
    diamond.add_edge(1, 3, z.clone())?;
    diamond.add_edge(2, 3, z)?;

    // 1. Lex mode: diamond never glitches half-updated wave, AND holds (2, 0) until (1, 5) completes!
    let mut lex_sched: WaveScheduler<&str> = WaveScheduler::from_graph(&diamond, OrderMode::Lex)?;
    let w15 = WaveStamp::new(1, vec![5]);
    let w20 = WaveStamp::new(2, vec![0]);

    lex_sched.mark_inflight(1, w15.clone())?;
    lex_sched.mark_inflight(2, w15.clone())?;
    lex_sched.mark_inflight(1, w20.clone())?;
    lex_sched.mark_inflight(2, w20.clone())?;

    // Left finishes (1, 5) and buffers partial output; right is still active -> ZERO glitch!
    lex_sched.buffer_output(3, w15.clone(), "w15-left")?;
    lex_sched.mark_complete(1, &w15)?;
    assert!(lex_sched.drain_ready(3)?.is_empty());

    // Both branches finish (2, 0) BEFORE (1, 5): under Lex, (2, 0) MUST wait for (1, 5)!
    lex_sched.buffer_output(3, w20.clone(), "w20-both")?;
    lex_sched.mark_complete(1, &w20)?;
    lex_sched.mark_complete(2, &w20)?;
    assert!(lex_sched.drain_ready(3)?.is_empty());

    // Right finishes (1, 5) -> BOTH (1, 5) and (2, 0) emit immediately in canonical <=lex order!
    lex_sched.buffer_output(3, w15.clone(), "w15-right")?;
    lex_sched.mark_complete(2, &w15)?;
    let emitted = lex_sched.drain_ready(3)?;
    assert_eq!(
        emitted,
        vec![
            (w15.clone(), "w15-left"),
            (w15.clone(), "w15-right"),
            (w20.clone(), "w20-both"),
        ]
    );

    // 2. Wave mode: incomparable (2, 0) CAN emit ahead of still-active (1, 5), while
    //    (1, 5) itself stays glitch-free until both branches finish!
    let mut wave_sched: WaveScheduler<&str> = WaveScheduler::from_graph(&diamond, OrderMode::Wave)?;
    wave_sched.mark_inflight(2, w15.clone())?;
    wave_sched.buffer_output(3, w15.clone(), "w15-partial")?;
    wave_sched.buffer_output(3, w20.clone(), "w20-ready")?;
    assert_eq!(wave_sched.drain_ready(3)?, vec![(w20.clone(), "w20-ready")]);
    wave_sched.mark_complete(2, &w15)?;
    assert_eq!(
        wave_sched.drain_ready(3)?,
        vec![(w15.clone(), "w15-partial")]
    );

    // 2b. Depth-3 Wave mode intra-wave ordering regression (`design/03-05 §5.1`):
    //     Within the same outermost wave `epoch = 1`, `(1, 1, 0)` MUST wait while
    //     product-incomparable `(1, 0, 5)` is still active, whereas distinct outermost
    //     wave `(2, 0, 0)` emits immediately!
    let mut diamond3 = PathGraph::new(4, 2);
    let z2 = PathSummary::zero(2);
    diamond3.add_edge(0, 1, z2.clone())?;
    diamond3.add_edge(0, 2, z2.clone())?;
    diamond3.add_edge(1, 3, z2.clone())?;
    diamond3.add_edge(2, 3, z2)?;
    let mut wave3: WaveScheduler<&str> = WaveScheduler::from_graph(&diamond3, OrderMode::Wave)?;
    let w105 = WaveStamp::new(1, vec![0, 5]);
    let w110 = WaveStamp::new(1, vec![1, 0]);
    let w200 = WaveStamp::new(2, vec![0, 0]);
    assert!(!w105.le_product(&w110));
    assert!(!w105.le_product(&w200));
    wave3.mark_inflight(1, w105.clone())?;
    wave3.buffer_output(3, w110.clone(), "wave1-second")?;
    wave3.buffer_output(3, w200.clone(), "wave2-interleaved")?;
    assert!(!wave3.is_sink_stamp_ready(3, &w110)?);
    assert!(wave3.is_sink_stamp_ready(3, &w200)?);
    assert_eq!(
        wave3.drain_ready(3)?,
        vec![(w200.clone(), "wave2-interleaved")]
    );
    wave3.buffer_output(3, w105.clone(), "wave1-first")?;
    wave3.mark_complete(1, &w105)?;
    assert_eq!(
        wave3.drain_ready(3)?,
        vec![
            (w105.clone(), "wave1-first"),
            (w110.clone(), "wave1-second")
        ]
    );

    // 3. Arrival mode: emits immediately in arrival order regardless of active frontier.
    let mut arr_sched: WaveScheduler<&str> =
        WaveScheduler::from_graph(&diamond, OrderMode::Arrival)?;
    arr_sched.mark_inflight(1, w15.clone())?;
    assert!(arr_sched.is_sink_stamp_ready(3, &w15)?);
    arr_sched.buffer_output(3, w20.clone(), "first-arrived")?;
    arr_sched.buffer_output(3, w15.clone(), "second-arrived")?;
    assert_eq!(
        arr_sched.drain_ready(3)?,
        vec![
            (w20.clone(), "first-arrived"),
            (w15.clone(), "second-arrived"),
        ]
    );

    // OOB node bounds errors across every WaveScheduler method.
    assert!(matches!(
        arr_sched.mark_inflight(9, w15.clone()),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        arr_sched.mark_complete(9, &w15),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        arr_sched.buffer_output(9, w15.clone(), "x"),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        arr_sched.is_sink_stamp_ready(9, &w15),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        arr_sched.drain_ready(9),
        Err(DbspError::InvalidWaveOrder { .. })
    ));

    // Unreachable sink path-skip (`paths.is_empty()`) + depth-mismatch error propagation
    // inside `is_sink_stamp_ready` and `drain_ready`.
    assert!(lex_sched.is_sink_stamp_ready(0, &w15)?);
    let mut bad_depth_sched: WaveScheduler<&str> =
        WaveScheduler::from_graph(&diamond, OrderMode::Lex)?;
    bad_depth_sched.mark_inflight(1, WaveStamp::root(0))?;
    bad_depth_sched.buffer_output(3, w15.clone(), "bad")?;
    assert!(matches!(
        bad_depth_sched.drain_ready(3),
        Err(DbspError::InvalidWaveOrder { .. })
    ));

    // MergeStream records exact arrival provenance & sequence numbers (`new` and `default`).
    assert!(
        MergeStream::<i64, &str>::default()
            .drain_events()
            .is_empty()
    );
    let mut merged: MergeStream<i64, &str> = MergeStream::new();
    assert_eq!(merged.push_left(WaveStamp::root(0), 10)?, 0);
    assert_eq!(merged.push_right(WaveStamp::root(0), "cfg")?, 1);
    assert_eq!(merged.push_left(WaveStamp::root(1), 20)?, 2);
    let evs = merged.drain_events();
    assert_eq!(evs.len(), 3);
    assert_eq!(evs[0].payload, MergeTag::Left(10));
    assert_eq!(evs[1].payload, MergeTag::Right("cfg"));
    assert_eq!(evs[2].arrival_seq, 2);

    // LatestSignal retains strictly the latest committed value and rejects regressions (`new` & `default`).
    assert_eq!(LatestSignal::<i64>::default().get(), None);
    let mut latest: LatestSignal<i64> = LatestSignal::new();
    assert_eq!(latest.get(), None);
    latest.commit(WaveStamp::root(1), 100)?;
    latest.commit(WaveStamp::root(1), 101)?;
    latest.commit(WaveStamp::root(2), 200)?;
    assert_eq!(latest.get(), Some((&WaveStamp::root(2), &200)));
    assert!(matches!(
        latest.commit(WaveStamp::root(1), 99),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert_eq!(latest.get(), Some((&WaveStamp::root(2), &200)));
    Ok(())
}

#[test]
fn dbsp_delay_diff_integrate_fundamental_identity_and_kway_joins() -> TestResult {
    // 1. ZDelay depth validation & exact z^{-3} shift with bounded retention.
    assert!(matches!(
        ZDelay::<i64, i64>::new(0),
        Err(DbspError::InvalidDelayDepth { depth: 0 })
    ));
    let mut delay = ZDelay::<i64, i64>::new(3)?;
    assert_eq!(delay.depth(), 3);
    let wave_inputs: Vec<ZBatch<i64, i64>> =
        (0..7i64).map(|t| ZBatch::singleton(t, t * 10, 1)).collect();
    for (t, batch) in wave_inputs.iter().enumerate() {
        let delayed = delay.step(batch.clone());
        if t < 3 {
            assert!(delayed.is_empty());
        } else {
            assert_eq!(delayed, wave_inputs[t - 3]);
        }
    }
    assert_eq!(delay.step_count(), 7);
    assert_eq!(delay.peek_oldest(), &wave_inputs[4]);

    // 2. D and I exact inverse laws: I(D(s))[t] == s[t], plus linear map/filter & distinct
    //    AND bit-exact ZFloatTree retractions at every wave t!
    let mut diff = ZDifferentiator::<i64, i64>::default();
    let mut integ = ZIntegrator::<i64, i64>::default();
    let mut dist_pipe = DbspDistinctPipeline::<i64, i64>::default();
    let mut float_tree = ZFloatTree::<i64>::new();
    let mut prev_float_snap = ZBatch::<i64, CanonF64>::empty();

    let snapshots: &[&[(i64, i64, i64)]] = &[
        &[(1, 10, 1), (2, 20, 2)],
        &[(1, 10, 2), (2, 20, 1), (3, 30, 1)],
        &[(1, 10, 1), (3, 30, 3), (4, 40, -1)],
        &[(2, 20, 1), (4, 40, 2)],
        &[(1, 10, 0)],
    ];
    let float_waves: &[&[(i64, f64)]] = &[
        &[(1, 1.0e16), (2, 1.0), (3, -1.0e16)],
        &[(1, 1.0e16), (2, 2.5), (4, f64::INFINITY)],
        &[(2, 2.5), (3, 0.125)],
        &[(2, -0.0), (3, 0.125), (5, 0.25)],
        &[],
    ];

    for (t, (&snap_rows, &f_rows)) in snapshots.iter().zip(float_waves.iter()).enumerate() {
        let s_t = batch_i64(snap_rows)?;
        let d_t = diff.step(s_t.clone())?;
        integ.step(&d_t)?;
        assert_eq!(integ.to_batch(), s_t, "wave {t}: I(D(s)) != s");

        // Linear filter + map identity: I(L(D(s))) == L(s).
        let _ = dist_pipe.step_snapshot(s_t.clone())?;
        assert_eq!(
            dist_pipe.output_state().to_batch(),
            s_t.distinct_batch(),
            "wave {t}: I(diff_distinct(D(s))) != distinct(s)"
        );

        // Bit-identical ZFloatTree over D(float_stream) with Inf & catastrophic cancellation retractions.
        let cur_f =
            ZBatch::from_unsorted(f_rows.iter().map(|&(k, v)| entry(k, CanonF64::new(v), 1)))?;
        let df = cur_f.sub(&prev_float_snap)?;
        float_tree.apply_delta(&df)?;
        prev_float_snap = cur_f;
        let oracle_vals: Vec<f64> = f_rows.iter().map(|&(_, v)| v).collect();
        assert_eq!(
            float_tree.canonical_sum().to_bits(),
            CanonicalF64Sum::reduce_slice(&oracle_vals).to_bits(),
            "wave {t}: incremental ZFloatTree canonical_sum drifted from batch"
        );
    }

    // Also test DbspDistinctPipeline::step_delta directly + error safety + ZIntegrator::snapshot & step_budgeted OOM.
    let mut dist_direct = DbspDistinctPipeline::new();
    let d1 = dist_direct.step_delta(&batch_i64(&[(1, 1, 2), (2, 2, 1)])?)?;
    assert_eq!(d1, batch_i64(&[(1, 1, 1), (2, 2, 1)])?);
    assert!(matches!(
        dist_direct.step_delta(&ZBatch::singleton(1, 1, i64::MAX)),
        Err(DbspError::ZSet(ZSetError::WeightOverflow))
    ));
    assert!(matches!(
        dist_direct.step_snapshot(ZBatch::singleton(1, 1, i64::MAX)),
        Err(DbspError::ZSet(ZSetError::WeightOverflow))
    ));
    assert_eq!(dist_direct.output_state().to_batch(), d1);
    assert!(
        dist_pipe
            .step_snapshot(ZBatch::singleton(9, 9, i64::MAX))
            .is_ok()
    );
    assert!(matches!(
        dist_pipe.step_snapshot(ZBatch::singleton(9, 9, -2)),
        Err(DbspError::ZSet(ZSetError::WeightOverflow))
    ));
    let snap_i = integ.snapshot()?;
    assert_eq!(snap_i.to_batch(), integ.to_batch());
    let before_oom = integ.to_batch();
    assert!(matches!(
        integ.step_budgeted(&batch_i64(&[(99, 1, 1)])?, &mut PamBudget::with_limit(0)),
        Err(DbspError::ZSet(ZSetError::Pam(
            PamError::OutOfMemory { .. }
        )))
    ));
    assert_eq!(integ.to_batch(), before_oom);
    integ.step_budgeted(&batch_i64(&[(99, 1, i64::MAX)])?, &mut PamBudget::new())?;
    let before_step_ov = integ.to_batch();
    assert!(matches!(
        integ.step(&ZBatch::singleton(99, 1, 1)),
        Err(DbspError::ZSet(ZSetError::WeightOverflow))
    ));
    assert_eq!(integ.to_batch(), before_step_ov);

    // Strong exception safety on ZDifferentiator overflow (previous() unchanged).
    let mut ov_diff = ZDifferentiator::new();
    let _ = ov_diff.step(ZBatch::singleton(1i64, 1i64, -1))?;
    assert!(matches!(
        ov_diff.step(ZBatch::singleton(1i64, 1i64, i64::MAX)),
        Err(DbspError::ZSet(ZSetError::WeightOverflow))
    ));
    assert_eq!(ov_diff.previous(), &ZBatch::singleton(1i64, 1i64, -1));

    // 3. Linear k-way AltNeu join circuit across k = 2, 4, 8 proving exact incremental == batch
    //    at every wave plus full rollback on arity mismatch & overflow!
    assert!(matches!(
        DbspKWayJoinCircuit::<i64, i64>::new(0),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    for k in [2usize, 4, 8] {
        let mut circuit = DbspKWayJoinCircuit::<i64, i64>::new(k)?;
        assert_eq!(circuit.arity(), k);
        let mut fulls = vec![ZBatch::<i64, i64>::empty(); k];
        for wave in 0..5i64 {
            let mut deltas = Vec::with_capacity(k);
            for (rel, full_slot) in fulls.iter_mut().enumerate() {
                let mut rows = Vec::new();
                if wave == 0 {
                    rows.push((1, (rel as i64) * 10 + 1, 1));
                    rows.push((2, (rel as i64) * 10 + 2, 1));
                } else if wave == 1 && rel % 2 == 0 {
                    rows.push((1, (rel as i64) * 10 + 1, 1));
                } else if wave == 2 && rel == k - 1 {
                    rows.push((2, (rel as i64) * 10 + 2, -1));
                } else if wave == 3 {
                    rows.push((3, (rel as i64) * 10 + 3, 1));
                } else if wave == 4 && rel == 0 {
                    rows.push((1, 1, -2));
                }
                let d = batch_i64(&rows)?;
                *full_slot = full_slot.add(&d)?;
                deltas.push(d);
            }
            let _ = circuit.step_deltas(&deltas)?;
            let oracle = batch_k_way_oracle(&fulls)?;
            assert_eq!(
                circuit.output_state().to_batch(),
                oracle,
                "k={k} wave={wave}: k-way AltNeu circuit diverged from batch oracle"
            );
        }

        // Rollback on arity mismatch, stage overflow on rel > 0, and join product overflow.
        let before_err = circuit.output_state().to_batch();
        assert!(matches!(
            circuit.step_deltas(&[]),
            Err(DbspError::InvalidWaveOrder { .. })
        ));
        let mut stage_ov = vec![ZBatch::singleton(9i64, 1i64, 1); k];
        stage_ov[k - 1] = ZBatch::singleton(3i64, ((k - 1) as i64) * 10 + 3, i64::MAX);
        assert!(matches!(
            circuit.step_deltas(&stage_ov),
            Err(DbspError::ZSet(ZSetError::WeightOverflow))
        ));
        assert_eq!(circuit.output_state().to_batch(), before_err);

        // Join product overflow (rel 0 has MAX, rel 1 has weight 2 on fresh key 50).
        let mut mul_ov = vec![ZBatch::singleton(50i64, 1i64, 1); k];
        mul_ov[0] = ZBatch::singleton(50i64, 1i64, i64::MAX);
        mul_ov[1] = ZBatch::singleton(50i64, 1i64, 2);
        assert!(matches!(
            circuit.step_deltas(&mul_ov),
            Err(DbspError::ZSet(ZSetError::WeightOverflow))
        ));
        assert_eq!(circuit.output_state().to_batch(), before_err);

        // Output integrator overflow: rels[0] goes 1 -> MAX (output weight = MAX); then
        // rels[1] goes 1 -> 2 (stage & join succeed with delta_out = MAX) so `output.step`
        // overflows MAX + MAX and rolls back every relation (proved by subsequent -1 removal).
        let mut out_ov = vec![ZBatch::empty(); k];
        out_ov[0] = ZBatch::singleton(3i64, 3i64, i64::MAX - 1);
        let _ = circuit.step_deltas(&out_ov)?;
        let before_out_ov = circuit.output_state().to_batch();
        let mut out_ov2 = vec![ZBatch::empty(); k];
        out_ov2[1] = ZBatch::singleton(3i64, 13i64, 1);
        assert!(matches!(
            circuit.step_deltas(&out_ov2),
            Err(DbspError::ZSet(ZSetError::WeightOverflow))
        ));
        assert_eq!(circuit.output_state().to_batch(), before_out_ov);
        let mut retract_r1 = vec![ZBatch::empty(); k];
        retract_r1[1] = ZBatch::singleton(3i64, 13i64, -1);
        let _ = circuit.step_deltas(&retract_r1)?;
        assert!(!circuit.output_state().has_key(&3));
    }
    Ok(())
}

#[test]
fn tumbling_window_corpus_16_17_18_29_and_late_policies() -> TestResult {
    // 0. Invalid configs & overflow checks.
    assert!(matches!(
        TumblingWindow::<i64, i64>::new(0, 0, LatePolicy::Drop),
        Err(DbspError::InvalidWindowConfig { .. })
    ));
    assert!(matches!(
        TumblingWindow::<i64, i64>::new(10, -1, LatePolicy::Drop),
        Err(DbspError::InvalidWindowConfig { .. })
    ));
    assert!(matches!(
        FirstArrivalDedupWindow::<i64, i64>::new(0, 0, LatePolicy::Drop),
        Err(DbspError::InvalidWindowConfig { .. })
    ));

    // 1. Corpus #18 (socket-wordfreq): width=5, lateness=0 -> closes MID-STREAM before EOF!
    let mut w18 = TumblingWindow::<String, ()>::new(5, 0, LatePolicy::Reject)?;
    assert_eq!(w18.width(), 5);
    assert_eq!(w18.allowed_lateness(), 0);
    assert_eq!(w18.late_policy(), LatePolicy::Reject);
    assert_eq!(w18.watermark(), None);
    assert_eq!(w18.max_event_time(), None);
    let corpus18: &[(i64, &[&str])] = &[
        (0, &["hello", "world"]),
        (1, &["hello", "there"]),
        (4, &["world", "peace"]),
        (5, &["new", "window"]),
        (7, &["hello"]),
        (13, &["later", "words", "here"]),
        (14, &["here"]),
    ];
    let mut emitted_lines = Vec::new();
    for &(t, words) in corpus18 {
        for &word in words {
            let out = w18.push(t, word.to_owned(), (), 1)?;
            for cw in out.closed {
                let parts: Vec<String> = cw
                    .entries
                    .entries()
                    .iter()
                    .map(|e| format!("{}={}", e.key, e.weight))
                    .collect();
                emitted_lines.push(format!("{}: {}", cw.start, parts.join(" ")));
            }
        }
    }
    // Windows 0 and 5 ALREADY closed mid-stream before finish()!
    assert_eq!(emitted_lines.len(), 2);
    assert_eq!(w18.active_windows(), 1);
    for cw in w18.finish() {
        let parts: Vec<String> = cw
            .entries
            .entries()
            .iter()
            .map(|e| format!("{}={}", e.key, e.weight))
            .collect();
        emitted_lines.push(format!("{}: {}", cw.start, parts.join(" ")));
    }
    assert_eq!(
        emitted_lines,
        vec![
            "0: hello=2 peace=1 there=1 world=2",
            "5: hello=1 new=1 window=1",
            "10: here=2 later=1 words=1",
        ]
    );
    assert_eq!(w18.active_windows(), 0);

    // 2. Corpus #17 (sensor-pipeline): width=10, lateness=0, exact count/sum/max!
    let mut w17 = TumblingWindow::<String, i64>::new(10, 0, LatePolicy::Drop)?;
    let corpus17: &[(i64, &str, i64)] = &[
        (0, "temp", 20),
        (1, "hum", 55),
        (3, "temp", 22),
        (9, "temp", 25),
        (10, "hum", 60),
        (14, "temp", 19),
        (15, "hum", 58),
        (27, "temp", 30),
        (29, "hum", 61),
        (31, "temp", 18),
    ];
    let mut closed17 = Vec::new();
    for &(t, sensor, v) in corpus17 {
        closed17.extend(w17.push(t, sensor.to_owned(), v, 1)?.closed);
    }
    closed17.extend(w17.finish());
    let lines17: Vec<String> = closed17
        .iter()
        .map(|cw| {
            let mut by_sensor: BTreeMap<&str, (i64, i64, i64)> = BTreeMap::new();
            for e in cw.entries.entries() {
                let s = by_sensor.entry(e.key.as_str()).or_insert((0, 0, i64::MIN));
                s.0 += e.weight;
                s.1 += e.val * e.weight;
                s.2 = s.2.max(e.val);
            }
            let parts: Vec<String> = by_sensor
                .into_iter()
                .map(|(k, (n, sum, max))| format!("{k} n={n} sum={sum} max={max}"))
                .collect();
            format!("{}: {}", cw.start, parts.join("; "))
        })
        .collect();
    assert_eq!(
        lines17,
        vec![
            "0: hum n=1 sum=55 max=55; temp n=3 sum=67 max=25",
            "10: hum n=2 sum=118 max=60; temp n=1 sum=19 max=19",
            "20: hum n=1 sum=61 max=61; temp n=1 sum=30 max=30",
            "30: temp n=1 sum=18 max=18",
        ]
    );

    // 3. Corpus #29 (late-dedup): width=10, lateness=5, LatePolicy::Drop!
    let mut w29 = FirstArrivalDedupWindow::<String, i64>::new(10, 5, LatePolicy::Drop)?;
    let corpus29: &[(&str, i64, i64)] = &[
        ("a", 1, 10),
        ("b", 2, 20),
        ("a", 1, 10),
        ("c", 12, 30),
        ("a", 3, 11),
        ("g", 7, 5),
        ("b", 18, 40),
        ("d", 4, 50),
        ("c", 12, 31),
        ("e", 25, 60),
        ("a", 15, 70),
        ("f", 21, 80),
        ("b", 9, 90),
    ];
    let mut closed29 = Vec::new();
    let mut dropped29 = 0usize;
    for &(id, t, v) in corpus29 {
        let out = w29.push(t, id.to_owned(), v)?;
        dropped29 += out.dropped_late;
        closed29.extend(out.closed);
    }
    // Windows 0 and 10 closed mid-stream; 3 late arrivals (d 4, a 15, b 9) dropped explicitly!
    assert_eq!(closed29.len(), 2);
    assert_eq!(dropped29, 3);
    assert_eq!(w29.active_windows(), 1);
    assert_eq!(w29.watermark(), Some(20));
    closed29.extend(w29.finish());
    let lines29: Vec<String> = closed29
        .iter()
        .map(|cw| {
            let parts: Vec<String> = cw
                .entries
                .entries()
                .iter()
                .map(|e| format!("{}={}", e.key, e.val))
                .collect();
            format!("{}: {}", cw.start, parts.join(" "))
        })
        .collect();
    assert_eq!(
        lines29,
        vec!["0: a=10 b=20 g=5", "10: b=40 c=30", "20: e=60 f=80",]
    );

    // 4. All 4 LatePolicy behaviors + external advance_watermark + cancellation + overflow safety.
    for policy in [
        LatePolicy::Drop,
        LatePolicy::Retract,
        LatePolicy::SideOutput,
        LatePolicy::Reject,
    ] {
        let mut tw = TumblingWindow::<i64, i64>::new(10, 0, policy)?;
        let _ = tw.push(2, 1, 10, 1)?;
        // Weight-0 event advances time without creating empty window; cancellation removes empty window.
        let _ = tw.push(3, 1, 10, 0)?;
        let _ = tw.push(12, 2, 20, 1)?;
        let _ = tw.push(12, 2, 20, -1)?;
        assert_eq!(tw.active_windows(), 0);
        assert_eq!(tw.max_event_time(), Some(12));
        // Late event at t = 4 (window [0, 10) already closed at wm = 12).
        let res = tw.push(4, 7, 77, 1);
        match policy {
            LatePolicy::Drop => assert_eq!(res?.dropped_late, 1),
            LatePolicy::SideOutput => assert_eq!(res?.side_output, vec![(0, 7, 77)]),
            LatePolicy::Retract => {
                assert_eq!(res?.retractions, vec![(0, ZBatch::singleton(7, 77, 1))]);
            }
            LatePolicy::Reject => assert_eq!(
                res,
                Err(DbspError::LateRejected {
                    event_time: 4,
                    window_start: 0,
                    watermark: 12,
                })
            ),
        }
    }
    let mut wm_win = TumblingWindow::<i64, i64>::new(10, 5, LatePolicy::Reject)?;
    let _ = wm_win.push(1, 1, 1, i64::MAX)?;
    // Overflow inside window integrate leaves window state unmodified.
    assert!(matches!(
        wm_win.push(2, 1, 1, 1),
        Err(DbspError::ZSet(ZSetError::WeightOverflow))
    ));
    assert_eq!(wm_win.max_event_time(), Some(1));
    assert!(matches!(
        wm_win.push(i64::MAX, 1, 1, 1),
        Err(DbspError::WindowTimeOverflow)
    ));
    assert!(wm_win.advance_watermark(-10).is_empty()); // non-advancing no-op
    let forced = wm_win.advance_watermark(10);
    assert_eq!(forced.len(), 1);
    assert_eq!(forced[0].start, 0);

    // 5. Corpus #16 (game-tick): keyed coalescing per tick before 0..=10 clamping!
    assert!(KeyedCoalescer::<&str, i64>::default().is_empty());
    let mut err_coal = KeyedCoalescer::<&str, i64>::new();
    err_coal.push_with("ann", i64::MAX, |a, b| {
        a.checked_add(*b)
            .ok_or(DbspError::ZSet(ZSetError::WeightOverflow))
    })?;
    assert!(matches!(
        err_coal.push_with("ann", 1, |a, b| {
            a.checked_add(*b)
                .ok_or(DbspError::ZSet(ZSetError::WeightOverflow))
        }),
        Err(DbspError::ZSet(ZSetError::WeightOverflow))
    ));
    assert_eq!(err_coal.drain_sorted(), vec![("ann", i64::MAX)]);
    let mut pos: BTreeMap<&str, i64> = BTreeMap::from([("ann", 5), ("bob", 5)]);
    let ticks: &[&[(&str, i64)]] = &[
        &[("ann", 3), ("bob", -2)],
        &[("ann", 8), ("ann", -6), ("bob", -4)],
        &[],
        &[("bob", 1), ("ann", -10), ("ann", 2)],
    ];
    let mut game_lines = Vec::new();
    for (tick, evs) in ticks.iter().enumerate() {
        let mut coal = KeyedCoalescer::<&str, i64>::new();
        assert!(coal.is_empty());
        for &(p, dx) in *evs {
            coal.push_with(p, dx, |a, b| {
                a.checked_add(*b)
                    .ok_or(DbspError::ZSet(ZSetError::WeightOverflow))
            })?;
        }
        assert_eq!(coal.is_empty(), evs.is_empty());
        if !evs.is_empty() {
            assert_eq!(coal.len(), 2);
        }
        for (p, sum_dx) in coal.drain_sorted() {
            if let Some(cur) = pos.get_mut(p) {
                *cur = (*cur + sum_dx).clamp(0, 10);
            }
        }
        game_lines.push(format!("{tick} ann={} bob={}", pos["ann"], pos["bob"]));
    }
    assert_eq!(
        game_lines,
        vec![
            "0 ann=8 bob=3",
            "1 ann=10 bob=0",
            "2 ann=10 bob=0",
            "3 ann=2 bob=1",
        ]
    );
    Ok(())
}
