//! Comprehensive correctness and rollback tests for 2D DBSP nested-stream
//! incremental `fix` (`NestedFixRunner`, `design/03-05 §5.3` Mechanism 6).

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};

use zed_rt::dbsp::FixTerminationWitness;
use zed_rt::{DbspError, FixConfig, NestedFixRunner, WaveStamp, ZBatch, ZEntry, ZSetError};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn entry(k: i64, w: i64) -> ZEntry<i64, ()> {
    ZEntry::new(k, (), w)
}

fn nodes_batch(nodes: &[i64], weight: i64) -> Result<ZBatch<i64, ()>, ZSetError> {
    ZBatch::from_unsorted(nodes.iter().map(|&n| entry(n, weight)))
}

/// Independent from-scratch least-fixed-point reachability oracle (`Q(s)`).
fn batch_lfp(
    seed_batch: &ZBatch<i64, ()>,
    edges: &[(i64, i64)],
) -> Result<ZBatch<i64, ()>, ZSetError> {
    let mut visited: BTreeSet<i64> = BTreeSet::new();
    let mut queue: VecDeque<i64> = VecDeque::new();
    for e in seed_batch.entries() {
        if e.weight > 0 && visited.insert(e.key) {
            queue.push_back(e.key);
        }
    }
    while let Some(u) = queue.pop_front() {
        for &(src, dst) in edges {
            if src == u && visited.insert(dst) {
                queue.push_back(dst);
            }
        }
    }
    ZBatch::from_unsorted(visited.into_iter().map(|k| entry(k, 1)))
}

fn propagate_edges(
    edges: &[(i64, i64)],
    delta: &ZBatch<i64, ()>,
) -> Result<ZBatch<i64, ()>, DbspError> {
    let mut next = Vec::new();
    for e in delta.entries() {
        for &(src, dst) in edges {
            if src == e.key {
                next.push(entry(dst, e.weight));
            }
        }
    }
    Ok(ZBatch::from_unsorted(next)?)
}

fn check_wave(
    runner: &mut NestedFixRunner<i64, ()>,
    cur_seeds: &mut ZBatch<i64, ()>,
    integrated_out: &mut ZBatch<i64, ()>,
    edges: &[(i64, i64)],
    wave: u64,
    delta_seed: ZBatch<i64, ()>,
    expected_delta: Option<ZBatch<i64, ()>>,
) -> TestResult {
    *cur_seeds = cur_seeds.add(&delta_seed)?;
    let out = runner.step_wave(WaveStamp::root(wave), &delta_seed, |_, _, d| {
        propagate_edges(edges, d)
    })?;
    *integrated_out = integrated_out.add(&out.delta_out)?;
    let oracle = batch_lfp(cur_seeds, edges)?;
    if let Some(exp) = expected_delta {
        assert_eq!(out.delta_out, exp, "wave {wave}: unexpected delta_out");
    }
    assert_eq!(
        *integrated_out, oracle,
        "wave {wave}: I(Q^Δ(D(s))) diverged from batch_lfp"
    );
    assert_eq!(
        runner.distinct_snapshot(),
        oracle,
        "wave {wave}: distinct_snapshot diverged from batch_lfp"
    );
    Ok(())
}

#[test]
fn nested_fix_2d_cyclic_retractions_match_batch_lfp_oracle() -> TestResult {
    // Graph containing:
    // - self-supporting cycle 1 -> 2 -> 3 -> 1 feeding diamond 1 -> 4, 2 -> 4, 4 -> 5,
    // - disjoint untouched cycle 10 -> 11 -> 10,
    // - deeper chain 20 -> 21 -> 22 -> 23 -> 24 -> 25 testing trace-depth growth beyond prev_depth.
    let edges: &[(i64, i64)] = &[
        (1, 2),
        (2, 3),
        (3, 1),
        (1, 4),
        (2, 4),
        (4, 5),
        (10, 11),
        (11, 10),
        (20, 21),
        (21, 22),
        (22, 23),
        (23, 24),
        (24, 25),
    ];

    let cfg = FixConfig::with_witness(24, FixTerminationWitness::ExplicitFuel { fuel: 24 })?;
    let mut runner = NestedFixRunner::<i64, ()>::new(cfg);
    assert_eq!(runner.config(), cfg);
    assert!(runner.is_empty());
    assert_eq!(runner.len(), 0);
    assert_eq!(runner.trace_depth(), 0);
    assert_eq!(runner.last_outer_stamp(), None);

    let mut cur_seeds = ZBatch::<i64, ()>::empty();
    let mut integrated_out = ZBatch::<i64, ()>::empty();

    // Wave 0: empty seed on empty runner -> 0 iterations.
    let o0 = runner.step_wave(WaveStamp::root(0), &ZBatch::empty(), |_, _, d| {
        propagate_edges(edges, d)
    })?;
    assert_eq!(o0.iterations, 0);
    assert_eq!(o0.final_stamp, WaveStamp::root(0));
    assert!(o0.is_empty());

    // Wave 1: seed both cycles `{1, 10}`.
    check_wave(
        &mut runner,
        &mut cur_seeds,
        &mut integrated_out,
        edges,
        1,
        nodes_batch(&[1, 10], 1)?,
        Some(nodes_batch(&[1, 2, 3, 4, 5, 10, 11], 1)?),
    )?;
    assert!(!runner.is_empty());
    assert_eq!(runner.len(), 7);
    assert!(runner.trace_depth() >= 4);

    // Wave 2: add redundant seed `{4: +1}` -> zero distinct delta.
    check_wave(
        &mut runner,
        &mut cur_seeds,
        &mut integrated_out,
        edges,
        2,
        nodes_batch(&[4], 1)?,
        Some(ZBatch::empty()),
    )?;

    // Wave 3: retract `{1: -1}` -> self-supporting cycle `{1, 2, 3}` MUST collapse with
    // zero ghost tuples while `{4, 5}` (backed by Wave 2) and untouched `{10, 11}` survive!
    check_wave(
        &mut runner,
        &mut cur_seeds,
        &mut integrated_out,
        edges,
        3,
        nodes_batch(&[1], -1)?,
        Some(nodes_batch(&[1, 2, 3], -1)?),
    )?;
    assert_eq!(runner.distinct_snapshot(), nodes_batch(&[4, 5, 10, 11], 1)?);

    // Wave 4: retract `{4: -1}` -> `{4, 5}` retract, untouched cycle `{10, 11}` survives!
    check_wave(
        &mut runner,
        &mut cur_seeds,
        &mut integrated_out,
        edges,
        4,
        nodes_batch(&[4], -1)?,
        Some(nodes_batch(&[4, 5], -1)?),
    )?;
    assert_eq!(runner.distinct_snapshot(), nodes_batch(&[10, 11], 1)?);

    // Wave 5: retract `{10: -1}` -> all traces return to empty (`trace_depth() == 0`)!
    check_wave(
        &mut runner,
        &mut cur_seeds,
        &mut integrated_out,
        edges,
        5,
        nodes_batch(&[10], -1)?,
        Some(nodes_batch(&[10, 11], -1)?),
    )?;
    assert!(runner.is_empty());
    assert_eq!(runner.trace_depth(), 0);

    // Wave 6: re-insert `{1: +1}` after full collapse, then Wave 7 adds deep chain `{20: +1}`
    // forcing `working_traces` extension via `Some(last)` beyond `prev_depth`.
    check_wave(
        &mut runner,
        &mut cur_seeds,
        &mut integrated_out,
        edges,
        6,
        nodes_batch(&[1], 1)?,
        Some(nodes_batch(&[1, 2, 3, 4, 5], 1)?),
    )?;
    let depth_before_chain = runner.trace_depth();
    check_wave(
        &mut runner,
        &mut cur_seeds,
        &mut integrated_out,
        edges,
        7,
        nodes_batch(&[20], 1)?,
        Some(nodes_batch(&[20, 21, 22, 23, 24, 25], 1)?),
    )?;
    assert!(runner.trace_depth() > depth_before_chain);

    // Wave 8: retract chain `{20: -1}` while cycle `{1..=5}` stays intact; Wave 9 empty wave.
    check_wave(
        &mut runner,
        &mut cur_seeds,
        &mut integrated_out,
        edges,
        8,
        nodes_batch(&[20], -1)?,
        Some(nodes_batch(&[20, 21, 22, 23, 24, 25], -1)?),
    )?;
    check_wave(
        &mut runner,
        &mut cur_seeds,
        &mut integrated_out,
        edges,
        9,
        ZBatch::empty(),
        Some(ZBatch::empty()),
    )?;
    assert_eq!(
        runner.distinct_snapshot(),
        nodes_batch(&[1, 2, 3, 4, 5], 1)?
    );
    Ok(())
}

#[test]
fn nested_fix_fuel_overflow_cancellation_and_reset_safety() -> TestResult {
    assert!(matches!(
        FixConfig::with_witness(0, FixTerminationWitness::ExplicitFuel { fuel: 0 }),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    let cfg = FixConfig::with_witness(4, FixTerminationWitness::ExplicitFuel { fuel: 4 })?;
    let mut runner = NestedFixRunner::<i64, ()>::new(cfg);

    // Wave 0: single-step seed with empty transition converges in 1 step.
    let w0 = runner.step_wave(
        WaveStamp::root(0),
        &ZBatch::singleton(10, (), 1),
        |_, _, _| Ok(ZBatch::empty()),
    )?;
    assert_eq!(w0.iterations, 1);
    assert_eq!(w0.final_stamp, WaveStamp::new(0, vec![0]));
    assert!(!w0.is_empty());
    runner.check_outer_stamp(&WaveStamp::root(1))?;

    // Non-increasing outer stamp rejected with strong exception safety.
    let snap0 = runner.state().to_batch();
    assert!(matches!(
        runner.step_wave(
            WaveStamp::root(0),
            &ZBatch::singleton(11, (), 1),
            |_, _, _| Ok(ZBatch::empty()),
        ),
        Err(DbspError::InvalidWaveOrder { .. })
    ));
    assert_eq!(runner.state().to_batch(), snap0);
    assert_eq!(runner.last_outer_stamp(), Some(&WaveStamp::root(0)));

    // FixFuelExhausted on infinite chain `n -> n + 1` leaves traces & stamp 100% unmodified!
    let depth0 = runner.trace_depth();
    let res_fuel = runner.step_wave(
        WaveStamp::root(1),
        &ZBatch::singleton(0, (), 1),
        |_, _, d| {
            let next = d.entries().iter().map(|e| entry(e.key + 1, e.weight));
            Ok(ZBatch::from_unsorted(next)?)
        },
    );
    assert_eq!(res_fuel, Err(DbspError::FixFuelExhausted { max_steps: 4 }));
    assert_eq!(runner.state().to_batch(), snap0);
    assert_eq!(runner.trace_depth(), depth0);
    assert_eq!(runner.last_outer_stamp(), Some(&WaveStamp::root(0)));

    // Recovery succeeds; step_fn error also rolls back completely.
    let rec = runner.step_wave(
        WaveStamp::root(1),
        &ZBatch::singleton(20, (), 1),
        |_, _, _| Ok(ZBatch::empty()),
    )?;
    assert_eq!(rec.delta_out, ZBatch::singleton(20, (), 1));
    let snap1 = runner.state().to_batch();
    assert!(matches!(
        runner.step_wave(
            WaveStamp::root(2),
            &ZBatch::singleton(30, (), 1),
            |_, _, _| Err(DbspError::ZSet(ZSetError::WeightOverflow)),
        ),
        Err(DbspError::ZSet(ZSetError::WeightOverflow))
    ));
    assert_eq!(runner.state().to_batch(), snap1);
    assert_eq!(runner.last_outer_stamp(), Some(&WaveStamp::root(1)));

    // Intra-wave flip-back (`+1` on iter 0, `-1` on iter 1 -> empty net delta) + early_noop!
    runner.reset();
    assert!(runner.is_empty());
    assert_eq!(runner.trace_depth(), 0);
    assert_eq!(runner.last_outer_stamp(), None);
    let cancel = runner.step_wave(
        WaveStamp::root(0),
        &ZBatch::singleton(42, (), 1),
        |stamp, _, d| {
            if stamp.coords == [0] {
                Ok(ZBatch::singleton(42, (), -d.entries()[0].weight))
            } else {
                Ok(ZBatch::empty())
            }
        },
    )?;
    assert!(cancel.is_empty());
    assert!(runner.is_empty());
    assert_eq!(runner.trace_depth(), 2);
    // Retracting 42 with a deep `prev_depth = 2` hits `early_noop` after iter 1 cancels out.
    let cancel_back = runner.step_wave(
        WaveStamp::root(1),
        &ZBatch::singleton(42, (), -1),
        |stamp, _, d| {
            if stamp.coords == [0] {
                Ok(ZBatch::singleton(42, (), -d.entries()[0].weight))
            } else {
                Ok(ZBatch::empty())
            }
        },
    )?;
    assert!(cancel_back.is_empty());
    assert_eq!(runner.trace_depth(), 0);

    // WeightOverflow inside `cum_delta.add` (iter 0 emits +1 onto MAX seed) rolls back!
    let _ = runner.step_wave(
        WaveStamp::root(2),
        &ZBatch::singleton(99, (), i64::MAX),
        |_, _, _| Ok(ZBatch::empty()),
    )?;
    let snap_max = runner.state().to_batch();
    assert!(matches!(
        runner.step_wave(
            WaveStamp::root(3),
            &ZBatch::singleton(77, (), i64::MAX),
            |_, _, _| Ok(ZBatch::singleton(77, (), 1)),
        ),
        Err(DbspError::ZSet(ZSetError::WeightOverflow))
    ));
    assert_eq!(runner.state().to_batch(), snap_max);

    // WeightOverflow inside `diff_distinct` (MAX + 1 on existing 99) rolls back!
    assert!(matches!(
        runner.step_wave(
            WaveStamp::root(3),
            &ZBatch::singleton(99, (), 1),
            |_, _, _| Ok(ZBatch::empty()),
        ),
        Err(DbspError::ZSet(ZSetError::WeightOverflow))
    ));
    assert_eq!(runner.state().to_batch(), snap_max);
    assert_eq!(runner.last_outer_stamp(), Some(&WaveStamp::root(2)));
    Ok(())
}
