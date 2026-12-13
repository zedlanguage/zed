//! `ZedPL/zedc#8`: simultaneous mutable-edge + seed deltas in `nested_fix` via exact 2D
//! bilinear differentiation, checked bit-for-bit against from-scratch batch oracles.

#![forbid(unsafe_code)]

#[path = "dbsp_issue_oracle/mod.rs"]
pub mod oracle;

use std::collections::BTreeSet;

use oracle::{
    Rng, Triples, ZMap, distinct, integrate, map_diff, reach_batch, reach_bfs, toggle, zb,
};
use zed_rt::abi_dbsp_state::NestedReachHandle;
use zed_rt::dbsp::{
    EdgeDeltaRelation, FixRelation, FixTerminationWitness, MutableReach, cross_edge_delta,
    fact_map_change_delta, propagate_payloads,
};
use zed_rt::{DbspError, FixConfig, NestedFixRunner, WaveStamp, ZArrangement, ZBatch, ZSetError};

type TestResult = Result<(), Box<dyn std::error::Error>>;

const S: i64 = 1;
const A: i64 = 2;
const B: i64 = 3;
const T: i64 = 4;

fn fuel(n: usize) -> Result<FixConfig, DbspError> {
    FixConfig::with_witness(n, FixTerminationWitness::ExplicitFuel { fuel: n })
}

type Step = (ZBatch<i64, i64>, ZBatch<i64, i64>, ZBatch<i64, i64>);

fn acceptance_steps() -> Vec<Step> {
    vec![
        (
            zb(&[(S, 0, 1)]),
            zb(&[(S, A, 1), (A, B, 1), (B, A, 1)]),
            zb(&[(S, 0, 1), (A, 0, 1), (B, 0, 1)]),
        ),
        (zb(&[]), zb(&[(S, A, -1)]), zb(&[(A, 0, -1), (B, 0, -1)])),
        (zb(&[]), zb(&[(S, A, 1)]), zb(&[(A, 0, 1), (B, 0, 1)])),
        (
            zb(&[(S, 0, -1), (T, 0, 1)]),
            zb(&[(S, A, -1), (T, B, 1)]),
            zb(&[(S, 0, -1), (T, 0, 1)]),
        ),
    ]
}

#[test]
fn issue8_acceptance_table_exact_deltas_and_batch_equivalence() -> TestResult {
    let mut reach: MutableReach<i64, i64> = MutableReach::new(&ZBatch::empty(), fuel(16)?)?;
    let (mut seeds, mut edges, mut out) = (ZMap::new(), ZMap::new(), ZMap::new());
    for (epoch, (ds, de, want)) in acceptance_steps().iter().enumerate() {
        let got = reach.step(WaveStamp::root(epoch as u64), ds, de)?;
        assert_eq!(&got.delta_out, want, "step {}", epoch + 1);
        integrate(&mut seeds, ds);
        integrate(&mut edges, de);
        integrate(&mut out, &got.delta_out);
        assert_eq!(Some(out.clone()), reach_batch(&seeds, &edges, 64));
        assert_eq!(oracle::map_to_batch(&out), reach.distinct_snapshot());
        assert_eq!(oracle::map_to_batch(&edges), reach.edges().to_batch());
    }
    // Step 4 never mentions `a` or `b` (no transient retraction).
    let last = &acceptance_steps()[3].2;
    assert!(last.entries().iter().all(|e| e.key != A && e.key != B));
    Ok(())
}

#[test]
fn issue8_acceptance_through_nested_reach_handle() -> TestResult {
    let mut h = NestedReachHandle::new(&ZBatch::empty(), 16)?;
    for (epoch, (ds, de, want)) in acceptance_steps().iter().enumerate() {
        let (delta, iters) = h.step_with_edges(epoch as u64, ds, de)?;
        assert_eq!(&delta, want);
        assert!(iters >= 1);
    }
    assert_eq!(h.edges_snapshot(), zb(&[(A, B, 1), (B, A, 1), (T, B, 1)]));
    assert_eq!(
        h.distinct_snapshot(),
        zb(&[(A, 0, 1), (B, 0, 1), (T, 0, 1)])
    );
    // Seed-only legacy step still works and an all-empty wave is a no-op.
    let (d, it) = h.step(9, &ZBatch::empty())?;
    assert!(d.is_empty() && it == 0);
    Ok(())
}

fn run_random_sets(seed: u64, nodes: i64, waves: usize, payloads: i64) -> TestResult {
    let mut rng = Rng::new(seed);
    let mut reach: MutableReach<i64, i64> = MutableReach::new(&ZBatch::empty(), fuel(512)?)?;
    let (mut sset, mut eset) = (BTreeSet::new(), BTreeSet::new());
    let mut out = ZMap::new();
    let mut prev = ZMap::new();
    for epoch in 0..waves {
        let mut ds = Vec::new();
        let mut de = Vec::new();
        for _ in 0..rng.below(3) {
            ds.push(toggle(
                &mut sset,
                (rng.below(nodes as u64), rng.below(payloads as u64)),
            ));
        }
        for _ in 0..rng.below(4) {
            let u = rng.below(nodes as u64);
            let v = if rng.below(4) == 0 {
                u
            } else {
                rng.below(nodes as u64)
            };
            de.push(toggle(&mut eset, (u, v)));
        }
        let (ds, de) = (zb(&ds), zb(&de));
        let got = reach.step(WaveStamp::root(epoch as u64), &ds, &de)?;
        let want = reach_bfs(&sset, &eset);
        assert_eq!(
            got.delta_out,
            map_diff(&want, &prev),
            "seed {seed} wave {epoch}"
        );
        integrate(&mut out, &got.delta_out);
        assert_eq!(out, want);
        prev = want;
    }
    Ok(())
}

#[test]
fn issue8_random_signed_seed_and_edge_waves_match_batch_bfs() -> TestResult {
    for seed in 1..=24u64 {
        run_random_sets(seed * 7919, 9, 60, 1)?;
    }
    for seed in 1..=8u64 {
        run_random_sets(seed * 104_729, 14, 80, 3)?;
    }
    Ok(())
}

#[test]
fn issue8_adversarial_multiweight_edges_match_zset_oracle() -> TestResult {
    // Duplicate edge weights (2), retraction of absent edges (-1), diamonds, and cycles.
    let waves: Vec<(Triples, Triples)> = vec![
        (
            vec![(1, 0, 1)],
            vec![(1, 2, 1), (1, 3, 1), (2, 4, 1), (3, 4, 1), (4, 1, 1)],
        ),
        (vec![], vec![(2, 4, 1), (5, 6, -1)]),
        (vec![(5, 0, 1)], vec![(1, 3, -1), (3, 4, -1)]),
        (vec![(1, 0, -1)], vec![(5, 6, 1), (6, 2, 1)]),
        (vec![(1, 0, 2)], vec![(2, 4, -2), (4, 1, -1)]),
        (vec![(5, 0, -1), (1, 0, -2)], vec![(1, 2, -1), (6, 2, -1)]),
    ];
    let mut reach: MutableReach<i64, i64> = MutableReach::new(&ZBatch::empty(), fuel(64)?)?;
    let (mut seeds, mut edges, mut out) = (ZMap::new(), ZMap::new(), ZMap::new());
    let mut prev = ZMap::new();
    for (epoch, (s, e)) in waves.iter().enumerate() {
        let (ds, de) = (zb(s), zb(e));
        integrate(&mut seeds, &ds);
        integrate(&mut edges, &de);
        let want = reach_batch(&seeds, &edges, 64).ok_or("oracle diverged")?;
        let got = reach.step(WaveStamp::root(epoch as u64), &ds, &de)?;
        assert_eq!(got.delta_out, map_diff(&want, &prev), "wave {epoch}");
        integrate(&mut out, &got.delta_out);
        assert_eq!(out, want);
        prev = want;
    }
    Ok(())
}

fn snapshot(r: &MutableReach<i64, i64>) -> (ZBatch<i64, i64>, ZBatch<i64, i64>, usize, bool) {
    (
        r.edges().to_batch(),
        r.runner().state().to_batch(),
        r.runner().trace_depth(),
        r.runner().last_outer_stamp().is_some(),
    )
}

#[test]
fn issue8_atomic_rollback_on_fuel_exhaustion_overflow_and_stamp_errors() -> TestResult {
    let mut reach: MutableReach<i64, i64> = MutableReach::new(&ZBatch::empty(), fuel(4)?)?;
    let _ = reach.step(WaveStamp::root(0), &zb(&[(1, 0, 1)]), &zb(&[(1, 2, 1)]))?;
    let before = snapshot(&reach);
    // A 6-hop chain needs more than 4 inner iterations: fuel exhaustion rolls back edges too.
    let chain = zb(&[(2, 3, 1), (3, 4, 1), (4, 5, 1), (5, 6, 1), (6, 7, 1)]);
    let err = reach.step(WaveStamp::root(1), &ZBatch::empty(), &chain);
    assert_eq!(
        err.err(),
        Some(DbspError::FixFuelExhausted { max_steps: 4 })
    );
    assert_eq!(snapshot(&reach), before);
    // Weight overflow in the cross term (edge weight i64::MAX times payload fan-out).
    let ovf = zb(&[(1, 9, i64::MAX), (2, 9, i64::MAX)]);
    let err = reach.step(WaveStamp::root(1), &ZBatch::empty(), &ovf);
    assert!(matches!(
        err,
        Err(DbspError::ZSet(ZSetError::WeightOverflow))
    ));
    assert_eq!(snapshot(&reach), before);
    // Non-increasing outer stamp.
    let err = reach.step(WaveStamp::root(0), &zb(&[(9, 0, 1)]), &ZBatch::empty());
    assert!(matches!(err, Err(DbspError::InvalidWaveOrder { .. })));
    assert_eq!(snapshot(&reach), before);
    // Prepare then drop is a rollback; prepare then commit publishes exactly once.
    let prepared = reach.prepare(WaveStamp::root(1), &zb(&[(7, 0, 1)]), &zb(&[(2, 7, 1)]))?;
    assert_eq!(prepared.outcome().delta_out, zb(&[(7, 0, 1)]));
    drop(prepared);
    assert_eq!(snapshot(&reach), before);
    let prepared = reach.prepare(WaveStamp::root(1), &ZBatch::empty(), &zb(&[(2, 7, 1)]))?;
    let outcome = reach.commit(prepared);
    assert_eq!(outcome.delta_out, zb(&[(7, 0, 1)]));
    Ok(())
}

#[test]
fn issue8_oscillating_negative_self_loop_fails_closed_like_oracle() -> TestResult {
    let mut reach: MutableReach<i64, i64> = MutableReach::new(&ZBatch::empty(), fuel(32)?)?;
    let (ds, de) = (zb(&[(1, 0, 1)]), zb(&[(1, 1, -1)]));
    let mut seeds = ZMap::new();
    let mut edges = ZMap::new();
    integrate(&mut seeds, &ds);
    integrate(&mut edges, &de);
    assert_eq!(reach_batch(&seeds, &edges, 32), None);
    let err = reach.step(WaveStamp::root(0), &ds, &de);
    assert_eq!(
        err.err(),
        Some(DbspError::FixFuelExhausted { max_steps: 32 })
    );
    assert!(reach.distinct_snapshot().is_empty() && reach.edges().is_empty());
    Ok(())
}

#[test]
fn issue8_payload_witness_identity_survives_cycles() -> TestResult {
    // Two witnesses (payload 10, 20) seeded at different heads share a cycle.
    let mut reach: MutableReach<i64, i64> = MutableReach::new(&ZBatch::empty(), fuel(32)?)?;
    let e = zb(&[(1, 2, 1), (2, 3, 1), (3, 2, 1), (4, 3, 1)]);
    let got = reach.step(WaveStamp::root(0), &zb(&[(1, 10, 1), (4, 20, 1)]), &e)?;
    let want = zb(&[
        (1, 10, 1),
        (2, 10, 1),
        (2, 20, 1),
        (3, 10, 1),
        (3, 20, 1),
        (4, 20, 1),
    ]);
    assert_eq!(got.delta_out, want);
    // Removing head 4's edge retracts only witness 20 inside the cycle.
    let got = reach.step(WaveStamp::root(1), &ZBatch::empty(), &zb(&[(4, 3, -1)]))?;
    assert_eq!(got.delta_out, zb(&[(2, 20, -1), (3, 20, -1)]));
    Ok(())
}

#[test]
fn issue8_relation_helpers_and_linear_runner_regression() -> TestResult {
    let edges = ZArrangement::from_batch(&zb(&[(1, 2, 1), (1, 3, 2)]))?;
    let d = zb(&[(1, 7, 1)]);
    assert_eq!(propagate_payloads(&edges, &d)?, zb(&[(2, 7, 1), (3, 7, 2)]));
    assert!(propagate_payloads(&edges, &ZBatch::<i64, i64>::empty())?.is_empty());
    assert!(propagate_payloads(&ZArrangement::new(), &d)?.is_empty());
    let trace = ZArrangement::from_batch(&zb(&[(1, 5, 1), (1, 6, -1), (2, 8, 1)]))?;
    let cross = cross_edge_delta(&trace, &zb(&[(1, 4, -1), (3, 4, 1)]))?;
    assert_eq!(cross, zb(&[(4, 5, -1)]));
    let de = zb(&[(1, 9, 1)]);
    let mut rel = EdgeDeltaRelation::<i64, i64>::new(&edges, &de);
    assert!(rel.relation_changed());
    let st = WaveStamp::root(0);
    assert_eq!(rel.step_old(&st, &trace, &d)?, zb(&[(2, 7, 1), (3, 7, 2)]));
    assert_eq!(rel.step_cross(&st, &trace)?, zb(&[(9, 5, 1)]));
    // Legacy closure API stays linear and exact.
    let mut runner: NestedFixRunner<i64, i64> = NestedFixRunner::new_verified(fuel(8)?)?;
    let out = runner.step_wave(WaveStamp::root(0), &zb(&[(1, 0, 1)]), |_, _, delta| {
        propagate_payloads(&edges, delta)
    })?;
    assert_eq!(out.delta_out, zb(&[(1, 0, 1), (2, 0, 1), (3, 0, 1)]));
    assert_eq!(runner.distinct_snapshot(), out.delta_out);
    Ok(())
}

#[test]
fn rezono_fact_map_change_decomposition_matches_recompute() -> TestResult {
    // e1* A1 - e0* A0 == e1*(ΔA) + (Δe)* A0 for a key relabelling fact map.
    let a0b = zb(&[(1, 10, 1), (2, 20, 1), (3, 30, 2)]);
    let da = zb(&[(2, 20, -1), (4, 40, 1)]);
    let e0b = zb(&[(1, 100, 1), (2, 200, 1), (3, 300, 1)]);
    let de = zb(&[(3, 300, -1), (3, 301, 1), (4, 400, 1)]);
    let a1b = a0b.add(&da)?;
    let e1b = e0b.add(&de)?;
    let relabel = |a: &ZBatch<i64, i64>, e: &ZBatch<i64, i64>| -> ZMap {
        let mut m = ZMap::new();
        for x in a.entries() {
            for y in e.entries().iter().filter(|y| y.key == x.key) {
                *m.entry((y.val, x.val)).or_insert(0) += x.weight * y.weight;
            }
        }
        m.retain(|_, w| *w != 0);
        m
    };
    let want = map_diff(&relabel(&a1b, &e1b), &relabel(&a0b, &e0b));
    let a0 = ZArrangement::from_batch(&a0b)?;
    let e1 = ZArrangement::from_batch(&e1b)?;
    assert_eq!(fact_map_change_delta(&a0, &da, &e1, &de)?, want);
    assert_eq!(distinct(&relabel(&a1b, &e1b)).len(), 3);
    Ok(())
}
