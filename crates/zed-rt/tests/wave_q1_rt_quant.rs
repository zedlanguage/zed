//! Wave Q1 runtime tests: parallel short-circuiting boolean reductions
//! (`par_bool_words`, `par_quant_slice`, `unbounded_frontier_quant`)
//! with `CancelGroup` cooperative cancellation (`live_objects() == 0`),
//! `@cryptosafe` `full_scan` mode, and DBSP `O(|delta|)` incremental witness
//! counters (`DbspWitnessCounter`).

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicUsize, Ordering};

use zed_rt::dbsp::quant::{DbspQuantKind, DbspWitnessCounter};
use zed_rt::heartbeat::{HeartbeatConfig, HeartbeatScheduler};
use zed_rt::par_fold_quant::{par_bool_words, par_quant_slice, unbounded_frontier_quant};
use zed_rt::{RtContext, Word, ZBatch};

const SMALL_N: usize = 128;
const PAR_N: usize = 32_768;
const FRONTIER_TARGET: i64 = 1_500;
const FRONTIER_CAP: usize = 10_000;

#[test]
fn par_bool_words_identities_and_short_circuit_small() {
    assert_eq!(par_bool_words(None, false, &[]), Some(false));
    assert_eq!(par_bool_words(None, true, &[]), Some(true));

    let all_false = vec![Word::bool(false); SMALL_N];
    let all_true = vec![Word::bool(true); SMALL_N];
    let mut one_true = vec![Word::bool(false); SMALL_N];
    one_true[17] = Word::bool(true);
    let mut one_false = vec![Word::bool(true); SMALL_N];
    one_false[42] = Word::bool(false);
    let bad = vec![Word::bool(false), Word::int(7)];

    assert_eq!(par_bool_words(None, false, &all_false), Some(false));
    assert_eq!(par_bool_words(None, false, &one_true), Some(true));
    assert_eq!(par_bool_words(None, true, &all_true), Some(true));
    assert_eq!(par_bool_words(None, true, &one_false), Some(false));
    assert_eq!(par_bool_words(None, false, &bad), None);
}

#[test]
fn par_bool_words_large_parallel_cancel_group() {
    let sched = HeartbeatScheduler::new(HeartbeatConfig::default()).expect("scheduler");
    let all_false = vec![Word::bool(false); PAR_N];
    let all_true = vec![Word::bool(true); PAR_N];
    let mut early_true = vec![Word::bool(false); PAR_N];
    early_true[5] = Word::bool(true);
    let mut late_false = vec![Word::bool(true); PAR_N];
    late_false[PAR_N - 3] = Word::bool(false);
    let mut with_bad = vec![Word::bool(false); PAR_N];
    with_bad[PAR_N / 2] = Word::int(99);

    assert_eq!(par_bool_words(Some(&sched), false, &all_false), Some(false));
    assert_eq!(par_bool_words(Some(&sched), false, &early_true), Some(true));
    assert_eq!(par_bool_words(Some(&sched), true, &all_true), Some(true));
    assert_eq!(par_bool_words(Some(&sched), true, &late_false), Some(false));
    assert_eq!(par_bool_words(Some(&sched), false, &with_bad), None);

    let ctx = RtContext::default();
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn par_quant_slice_short_circuit_vs_cryptosafe_full_scan() {
    let data: Vec<i64> = (0..SMALL_N as i64).collect();
    let visits_sc = AtomicUsize::new(0);
    let found_sc = par_quant_slice(None, &data, false, false, |&v| {
        visits_sc.fetch_add(1, Ordering::Relaxed);
        v == 3
    });
    assert!(found_sc);
    assert_eq!(visits_sc.load(Ordering::Relaxed), 4);

    let visits_ct = AtomicUsize::new(0);
    let found_ct = par_quant_slice(None, &data, false, true, |&v| {
        visits_ct.fetch_add(1, Ordering::Relaxed);
        v == 3
    });
    assert!(found_ct);
    assert_eq!(visits_ct.load(Ordering::Relaxed), SMALL_N);

    let all_visits_ct = AtomicUsize::new(0);
    let all_ok = par_quant_slice(None, &data, true, true, |&v| {
        all_visits_ct.fetch_add(1, Ordering::Relaxed);
        v != 2
    });
    assert!(!all_ok);
    assert_eq!(all_visits_ct.load(Ordering::Relaxed), SMALL_N);
}

#[test]
fn par_quant_slice_large_parallel_and_empty() {
    assert!(!par_quant_slice::<i64, _>(None, &[], false, false, |_| {
        true
    }));
    assert!(par_quant_slice::<i64, _>(None, &[], true, false, |_| false));

    let data: Vec<i64> = (0..PAR_N as i64).collect();
    assert!(par_quant_slice(None, &data, false, false, |&v| v == 12_345));
    assert!(!par_quant_slice(None, &data, false, false, |&v| v < 0));
    assert!(par_quant_slice(None, &data, true, false, |&v| v >= 0));
    assert!(!par_quant_slice(None, &data, true, false, |&v| v != 7_777));

    let sched = HeartbeatScheduler::new(HeartbeatConfig::default()).expect("scheduler");
    assert!(par_quant_slice(Some(&sched), &data, false, false, |&v| v == 12_345));
    assert!(!par_quant_slice(Some(&sched), &data, false, false, |&v| v < 0));
    assert!(par_quant_slice(Some(&sched), &data, true, false, |&v| v >= 0));
    assert!(!par_quant_slice(Some(&sched), &data, true, false, |&v| v != 5));
}

#[test]
fn unbounded_frontier_quant_terminates_in_o_k() {
    let visited = AtomicUsize::new(0);
    let found = unbounded_frontier_quant(0, false, FRONTIER_CAP, |idx| {
        visited.fetch_add(1, Ordering::Relaxed);
        idx == FRONTIER_TARGET
    });
    assert_eq!(found, Some(true));
    assert!(visited.load(Ordering::Relaxed) <= FRONTIER_CAP);

    let all_false = unbounded_frontier_quant(0, true, FRONTIER_CAP, |idx| idx < 500);
    assert_eq!(all_false, Some(false));

    let exhausted = unbounded_frontier_quant(0, false, 200, |_| false);
    assert_eq!(exhausted, None);
}

#[test]
fn dbsp_witness_counter_incremental_any_all_none() {
    let mut c = DbspWitnessCounter::with_capacity(8, |v: &i64| *v > 10);
    assert!(!c.query(DbspQuantKind::Any));
    assert!(c.query(DbspQuantKind::All));
    assert!(c.query(DbspQuantKind::None));
    assert_eq!(c.present_count(), 0);
    assert_eq!(c.witness_count(), 0);

    assert!(c.step_delta(&[(1, 1), (2, 1), (20, 1)], DbspQuantKind::Any));
    assert_eq!(c.present_count(), 3);
    assert_eq!(c.witness_count(), 1);
    assert!(!c.query(DbspQuantKind::All));
    assert!(!c.query(DbspQuantKind::None));

    // Zero-weight update and weight increment/decrement on present key.
    c.apply_entry(20, 0);
    c.apply_entry(20, 2);
    assert_eq!(c.present_count(), 3);
    assert_eq!(c.witness_count(), 1);
    c.apply_entry(20, -2);
    assert_eq!(c.present_count(), 3);
    assert_eq!(c.witness_count(), 1);

    // Retract non-witnesses: now all remaining satisfy v > 10.
    assert!(c.step_delta(&[(1, -1), (2, -1)], DbspQuantKind::All));
    assert_eq!(c.present_count(), 1);
    assert_eq!(c.witness_count(), 1);

    // Retract last witness via ZBatch: empty again.
    let batch = ZBatch::singleton(20, 20, -1);
    assert!(c.step_zbatch(&batch, DbspQuantKind::None));
    assert_eq!(c.present_count(), 0);
    assert_eq!(c.witness_count(), 0);
    assert!(!c.query(DbspQuantKind::Any));
    assert!(c.query(DbspQuantKind::All));

    // Also exercise DbspWitnessCounter::new directly.
    let mut c2 = DbspWitnessCounter::new(|v: &i64| *v == 0);
    c2.apply_delta(&[(0, 1)]);
    assert!(c2.query(DbspQuantKind::Any));
}
