//! Regression tests for DBSP Wave-mode frontier readiness, incremental
//! `FrontierAntichain` removal, and wave-pinned `LatestSignal::get_for_wave`
//! (`design/03-05 §§5.1–5.3`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;

use zed_rt::{
    DbspError, FrontierAntichain, LatestSignal, OrderMode, PathGraph, PathSummary, WaveScheduler,
    WaveStamp,
};

type TestResult = Result<(), Box<dyn Error>>;

fn stamp(epoch: u64, coords: &[u64]) -> WaveStamp {
    WaveStamp::new(epoch, coords.to_vec())
}

fn naive_frontier(active: &BTreeSet<WaveStamp>) -> Vec<WaveStamp> {
    let mut out = Vec::new();
    for cand in active {
        if !active
            .iter()
            .any(|other| other != cand && other.le_product(cand))
        {
            out.push(cand.clone());
        }
    }
    out.sort();
    out
}

#[test]
fn wave_mode_blocks_product_dominated_same_epoch_zero_delta() -> TestResult {
    let mut g = PathGraph::new(2, 2);
    g.add_edge(0, 1, PathSummary::zero(2))?;
    let mut sched = WaveScheduler::<i64>::from_graph(&g, OrderMode::Wave)?;

    // `(0, [0, 9]) <=p (1, [0, 9])`, so `(1, [0, 9])` is dominated out of `frontier()`,
    // yet `(1, [0, 9])` shares epoch 1 with target `(1, [1, 0])` and precedes it in `<=lex`.
    let dom = stamp(0, &[0, 9]);
    let same_wave_blocker = stamp(1, &[0, 9]);
    let target = stamp(1, &[1, 0]);

    sched.mark_inflight(0, dom)?;
    sched.mark_inflight(0, same_wave_blocker.clone())?;
    sched.buffer_output(1, target.clone(), 42)?;

    assert!(!sched.is_sink_stamp_ready(1, &target)?);
    assert!(sched.drain_ready(1)?.is_empty());

    // Completing `(1, [0, 9])` leaves only `(0, [0, 9])`, which is in a distinct epoch
    // and product-incomparable with `(1, [1, 0])`, so Wave mode now unblocks `(1, [1, 0])`.
    sched.mark_complete(0, &same_wave_blocker)?;
    assert!(sched.is_sink_stamp_ready(1, &target)?);
    let drained = sched.drain_ready(1)?;
    assert_eq!(drained, vec![(target, 42)]);
    Ok(())
}

#[test]
fn wave_mode_blocks_product_dominated_same_epoch_with_epoch_step() -> TestResult {
    let mut g = PathGraph::new(2, 2);
    g.add_edge(0, 1, PathSummary::epoch_step(1, 2))?;
    let mut sched = WaveScheduler::<i64>::from_graph(&g, OrderMode::Wave)?;

    let dom = stamp(0, &[0, 9]);
    let blocker = stamp(1, &[0, 9]);
    let target_epoch2 = stamp(2, &[1, 0]);
    let target_epoch0 = stamp(0, &[0, 0]);

    sched.mark_inflight(0, dom)?;
    sched.mark_inflight(0, blocker.clone())?;

    // Edge advances epoch by +1, so active `(1, [0, 9])` reaches `(2, [0, 9]) <=lex (2, [1, 0])`
    // while epoch-0 target has `target.epoch < p.epoch_delta` and is unblocked.
    assert!(sched.is_sink_stamp_ready(1, &target_epoch0)?);
    assert!(!sched.is_sink_stamp_ready(1, &target_epoch2)?);

    sched.mark_complete(0, &blocker)?;
    assert!(sched.is_sink_stamp_ready(1, &target_epoch2)?);
    Ok(())
}

#[test]
fn frontier_min_active_in_epoch_and_incremental_remove_match_naive() -> TestResult {
    let initial = [
        stamp(0, &[0, 5]),
        stamp(0, &[2, 1]),
        stamp(1, &[0, 5]),
        stamp(1, &[1, 0]),
        stamp(1, &[3, 2]),
        stamp(2, &[0, 5]),
        stamp(2, &[2, 1]),
        stamp(3, &[0, 5]),
    ];
    let mut fr = FrontierAntichain::new();
    let mut expected = BTreeSet::new();
    for s in &initial {
        fr.add_inflight(s.clone())?;
        expected.insert(s.clone());
        assert_eq!(fr.frontier(), naive_frontier(&expected).as_slice());
    }

    assert_eq!(fr.min_active_in_epoch(0), Some(&stamp(0, &[0, 5])));
    assert_eq!(fr.min_active_in_epoch(1), Some(&stamp(1, &[0, 5])));
    assert_eq!(fr.min_active_in_epoch(2), Some(&stamp(2, &[0, 5])));
    assert_eq!(fr.min_active_in_epoch(9), None);

    // Complete frontier and dominated stamps in varied order, verifying exact parity every step.
    let removal_order = [
        stamp(0, &[0, 5]),
        stamp(1, &[0, 5]),
        stamp(0, &[2, 1]),
        stamp(2, &[0, 5]),
        stamp(1, &[1, 0]),
        stamp(2, &[2, 1]),
        stamp(1, &[3, 2]),
        stamp(3, &[0, 5]),
    ];
    for s in &removal_order {
        fr.complete_inflight(s)?;
        expected.remove(s);
        assert_eq!(fr.frontier(), naive_frontier(&expected).as_slice());
    }
    assert_eq!(fr.active_len(), 0);
    assert_eq!(fr.min_active_in_epoch(0), None);

    // Duplicate in-flight refcounts on both first-entry and non-first-entry stamps.
    let a = WaveStamp::root(10);
    let b = WaveStamp::root(11);
    fr.add_inflight(a.clone())?;
    fr.add_inflight(a.clone())?;
    fr.add_inflight(b.clone())?;
    fr.add_inflight(b.clone())?;
    fr.complete_inflight(&a)?;
    assert_eq!(fr.frontier(), std::slice::from_ref(&a));
    fr.complete_inflight(&b)?;
    assert_eq!(fr.active_len(), 2);
    fr.complete_inflight(&a)?;
    assert_eq!(fr.frontier(), std::slice::from_ref(&b));
    fr.complete_inflight(&b)?;
    assert_eq!(fr.active_len(), 0);
    Ok(())
}

#[test]
fn latest_signal_pins_prior_wave_and_fails_closed_on_eviction() -> TestResult {
    let mut sig = LatestSignal::<i64>::new();
    let w0 = WaveStamp::root(0);
    let w1 = WaveStamp::root(1);
    let w2 = WaveStamp::root(2);
    let w3 = WaveStamp::root(3);

    assert_eq!(sig.get_for_wave(&w0)?, None);

    sig.commit(w0.clone(), 10)?;
    assert_eq!(sig.get_for_wave(&w0)?, None);
    assert_eq!(sig.get_for_wave(&w1)?, Some((&w0, &10)));

    // Commit wave 1: wave-1 pinned readers MUST still see wave-0's value (`10`).
    sig.commit(w1.clone(), 20)?;
    assert_eq!(sig.get(), Some((&w1, &20)));
    assert_eq!(sig.get_for_wave(&w1)?, Some((&w0, &10)));
    assert_eq!(sig.get_for_wave(&w0)?, None);
    assert_eq!(sig.get_for_wave(&w2)?, Some((&w1, &20)));

    // Equal-stamp update overwrites `current` without shifting `previous`.
    sig.commit(w1.clone(), 25)?;
    assert_eq!(sig.get(), Some((&w1, &25)));
    assert_eq!(sig.get_for_wave(&w1)?, Some((&w0, &10)));
    assert_eq!(sig.get_for_wave(&w2)?, Some((&w1, &25)));

    // Commit wave 2: evicts wave 0; wave-2 sees wave 1 (`25`), wave-1 fails closed.
    sig.commit(w2.clone(), 30)?;
    assert_eq!(sig.get_for_wave(&w2)?, Some((&w1, &25)));
    assert_eq!(sig.get_for_wave(&w3)?, Some((&w2, &30)));
    assert!(matches!(
        sig.get_for_wave(&w1),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert!(matches!(
        sig.commit(w1, 99),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    Ok(())
}
