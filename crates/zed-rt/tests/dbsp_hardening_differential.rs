//! Differential parity and hardening tests for Rezono DBSP reactive
//! incrementalization (`TODO.md §1.3`):
//! - 3-way & 4-way `AltNeu` joins with simultaneous inserts, updates, and
//!   retractions (`weight == 0` GC/eviction) matching an independent batch oracle,
//! - Arrangement CSE sharing across duplicate `Filter`/`Map`/`Add`/`Join`/
//!   `Distinct`/`Delay` subexpressions verifying single shared arrangement and
//!   bit-identical outputs,
//! - Watermark advancement and late-arrival hardening (`weight == 0` late
//!   retraction suppression, `FirstArrivalDedupWindow::advance_watermark`, and
//!   `SlidingWindowState::advance_watermark`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_rt::abi_dbsp_ops::{FILTER_KEY_GE, MAP_ADD_VAL};
use zed_rt::abi_dbsp_state::SlidingWindowState;
use zed_rt::dbsp::{
    DbspError, DbspPlanBuilder, FirstArrivalDedupWindow, JoinColumn, JoinProjection, LatePolicy,
    PlanOp, TumblingWindow,
};
use zed_rt::{ZBatch, ZEntry};

type TestResult = Result<(), Box<dyn Error>>;
type Batch = ZBatch<i64, i64>;

fn zb(items: &[(i64, i64, i64)]) -> Result<Batch, DbspError> {
    let entries: Vec<_> = items
        .iter()
        .map(|&(k, v, w)| ZEntry::new(k, v, w))
        .collect();
    Ok(ZBatch::from_unsorted(entries)?)
}

fn batch_apply(state: &mut BTreeMap<(i64, i64), i64>, delta: &Batch) {
    for e in delta.entries() {
        let next = state.get(&(e.key, e.val)).copied().unwrap_or(0) + e.weight;
        if next == 0 {
            let _ = state.remove(&(e.key, e.val));
        } else {
            let _ = state.insert((e.key, e.val), next);
        }
    }
}

fn batch_join(
    left: &BTreeMap<(i64, i64), i64>,
    right: &BTreeMap<(i64, i64), i64>,
    proj: JoinProjection,
) -> BTreeMap<(i64, i64), i64> {
    let mut out = BTreeMap::new();
    for (&(lk, lv), &lw) in left {
        for (&(rk, rv), &rw) in right {
            if lk == rk {
                let k = match proj.key {
                    JoinColumn::Key => lk,
                    JoinColumn::Left => lv,
                    JoinColumn::Right => rv,
                    JoinColumn::Const(c) => c,
                };
                let v = match proj.val {
                    JoinColumn::Key => lk,
                    JoinColumn::Left => lv,
                    JoinColumn::Right => rv,
                    JoinColumn::Const(c) => c,
                };
                let next = out.get(&(k, v)).copied().unwrap_or(0) + lw * rw;
                if next == 0 {
                    let _ = out.remove(&(k, v));
                } else {
                    let _ = out.insert((k, v), next);
                }
            }
        }
    }
    out
}

fn map_to_batch(m: &BTreeMap<(i64, i64), i64>) -> Result<Batch, DbspError> {
    let entries: Vec<ZEntry<i64, i64>> = m
        .iter()
        .filter(|&(_, &w)| w != 0)
        .map(|(&(k, v), &w)| ZEntry::new(k, v, w))
        .collect();
    Ok(ZBatch::from_canonical_checked(entries)?)
}

#[test]
fn multiway_3way_and_4way_altneu_join_differential_parity() -> TestResult {
    let proj_ab = JoinProjection {
        key: JoinColumn::Key,
        val: JoinColumn::Left,
    };
    let proj_abc = JoinProjection {
        key: JoinColumn::Key,
        val: JoinColumn::Right,
    };
    let proj_abcd = JoinProjection {
        key: JoinColumn::Left,
        val: JoinColumn::Right,
    };

    let mut b = DbspPlanBuilder::new();
    let a = b.input("A")?;
    let bl = b.input("B")?;
    let c = b.input("C")?;
    let d = b.input("D")?;
    let j_ab = b.push(PlanOp::Join {
        left: a,
        right: bl,
        proj: proj_ab,
    })?;
    let j_abc = b.push(PlanOp::Join {
        left: j_ab,
        right: c,
        proj: proj_abc,
    })?;
    let j_abcd = b.push(PlanOp::Join {
        left: j_abc,
        right: d,
        proj: proj_abcd,
    })?;
    let out3 = b.output("join3", j_abc)?;
    let out4 = b.output("join4", j_abcd)?;
    let plan = b.build()?;
    // Arrangements: A, B, j_ab, C, j_abc, D = 6 shared arrangements.
    assert_eq!(plan.arrangement_count(), 6);

    let mut h = plan.instantiate()?;
    let (mut sa, mut sb, mut sc, mut sd) = (
        BTreeMap::new(),
        BTreeMap::new(),
        BTreeMap::new(),
        BTreeMap::new(),
    );

    // 24 waves: simultaneous inserts, multi-weight updates, and retractions across all 4 inputs.
    for w in 0..24i64 {
        let k0 = w % 5;
        let k1 = (w + 2) % 5;
        let sign = if w % 3 == 2 { -1 } else { 1 };
        let da = zb(&[(k0, w % 4, sign), (k1, (w + 1) % 4, 1)])?;
        let db = zb(&[(k0, (w + 3) % 4, 1), (k1, w % 4, -sign)])?;
        let dc = zb(&[(k0, w % 3 + 10, 1), (k1, (w + 1) % 3 + 10, sign)])?;
        let dd = zb(&[(k0, w % 3 + 20, sign), (k1, 20, 1)])?;

        let _ = h.step(&[da.clone(), db.clone(), dc.clone(), dd.clone()])?;
        batch_apply(&mut sa, &da);
        batch_apply(&mut sb, &db);
        batch_apply(&mut sc, &dc);
        batch_apply(&mut sd, &dd);

        let exp_ab = batch_join(&sa, &sb, proj_ab);
        let exp_abc = batch_join(&exp_ab, &sc, proj_abc);
        let exp_abcd = batch_join(&exp_abc, &sd, proj_abcd);

        assert_eq!(
            h.output_snapshot(out3).ok_or("missing join3")?,
            map_to_batch(&exp_abc)?,
            "3-way join mismatch at wave {w}"
        );
        assert_eq!(
            h.output_snapshot(out4).ok_or("missing join4")?,
            map_to_batch(&exp_abcd)?,
            "4-way join mismatch at wave {w}"
        );
    }

    // Full retraction of all 4 relations: weight==0 GC must leave empty outputs.
    let neg = |m: &BTreeMap<(i64, i64), i64>| -> Result<Batch, DbspError> {
        let items: Vec<(i64, i64, i64)> = m.iter().map(|(&(k, v), &w)| (k, v, -w)).collect();
        zb(&items)
    };
    let _ = h.step(&[neg(&sa)?, neg(&sb)?, neg(&sc)?, neg(&sd)?])?;
    assert!(h.output_snapshot(out3).ok_or("missing join3")?.is_empty());
    assert!(h.output_snapshot(out4).ok_or("missing join4")?.is_empty());
    Ok(())
}

#[test]
fn arrangement_cse_sharing_deduplicates_state_and_matches_batch() -> TestResult {
    let proj = JoinProjection {
        key: JoinColumn::Key,
        val: JoinColumn::Right,
    };
    let mut b = DbspPlanBuilder::new();
    let a = b.input("A")?;
    let bl = b.input("B")?;
    let c = b.input("C")?;

    // Duplicate Filter, Map, commutative Add, Join, Distinct, Delay, WaveWindow.
    let f1 = b.push(PlanOp::Filter {
        src: a,
        tag: FILTER_KEY_GE,
        param: 0,
    })?;
    let f2 = b.push(PlanOp::Filter {
        src: a,
        tag: FILTER_KEY_GE,
        param: 0,
    })?;
    let m1 = b.push(PlanOp::Map {
        src: f1,
        tag: MAP_ADD_VAL,
        param: 5,
    })?;
    let m2 = b.push(PlanOp::Map {
        src: f2,
        tag: MAP_ADD_VAL,
        param: 5,
    })?;
    let s1 = b.push(PlanOp::Add { lhs: a, rhs: bl })?;
    let s2 = b.push(PlanOp::Add { lhs: bl, rhs: a })?;
    let n1 = b.push(PlanOp::Negate { src: s1 })?;
    let n2 = b.push(PlanOp::Negate { src: s2 })?;
    let j1 = b.push(PlanOp::Join {
        left: m1,
        right: bl,
        proj,
    })?;
    let j2 = b.push(PlanOp::Join {
        left: m2,
        right: bl,
        proj,
    })?;
    let j3 = b.push(PlanOp::Join {
        left: m2,
        right: c,
        proj,
    })?;
    let d1 = b.push(PlanOp::Distinct { src: j1 })?;
    let d2 = b.push(PlanOp::Distinct { src: j2 })?;
    let r1 = b.push(PlanOp::Delay { src: n1, depth: 2 })?;
    let r2 = b.push(PlanOp::Delay { src: n2, depth: 2 })?;
    let w1 = b.push(PlanOp::WaveWindow { src: s1, width: 2 })?;
    let w2 = b.push(PlanOp::WaveWindow { src: s2, width: 2 })?;

    let pj1 = b.output("j1", j1)?;
    let pj2 = b.output("j2", j2)?;
    let pj3 = b.output("j3", j3)?;
    let pd1 = b.output("d1", d1)?;
    let pd2 = b.output("d2", d2)?;
    let pr1 = b.output("r1", r1)?;
    let pr2 = b.output("r2", r2)?;
    let pw1 = b.output("w1", w1)?;
    let pw2 = b.output("w2", w2)?;

    let plan = b.build()?;
    assert_eq!(plan.canonical_node(f2), Some(f1));
    assert_eq!(plan.canonical_node(m2), Some(m1));
    assert_eq!(plan.canonical_node(s2), Some(s1));
    assert_eq!(plan.canonical_node(n2), Some(n1));
    assert_eq!(plan.canonical_node(j2), Some(j1));
    assert_eq!(plan.canonical_node(d2), Some(d1));
    assert_eq!(plan.canonical_node(r2), Some(r1));
    assert_eq!(plan.canonical_node(w2), Some(w1));
    assert!(plan.is_arranged(m1));
    assert!(!plan.is_arranged(m2));
    // Only 3 shared arrangements: m1, B, C (m2 shares m1!).
    assert_eq!(plan.arrangement_count(), 3);

    let mut h = plan.instantiate()?;
    for t in 0..16i64 {
        let sign = if t % 4 == 3 { -1 } else { 1 };
        let da = zb(&[(t % 4, t, sign), (-1, t, 1)])?;
        let db = zb(&[(t % 4, t + 10, 1)])?;
        let dc = zb(&[(t % 4, t + 100, sign)])?;
        let outs = h.step(&[da, db, dc])?;
        assert_eq!(outs.get(pj1), outs.get(pj2));
        assert_eq!(outs.get(pd1), outs.get(pd2));
        assert_eq!(outs.get(pr1), outs.get(pr2));
        assert_eq!(outs.get(pw1), outs.get(pw2));
        assert!(outs.get(pj3).is_some());
        assert_eq!(outs.iter().count(), 9);
    }
    assert_eq!(h.output_snapshot(pj1), h.output_snapshot(pj2));
    assert_eq!(h.output_snapshot(pd1), h.output_snapshot(pd2));
    assert_eq!(h.output_snapshot(pr1), h.output_snapshot(pr2));
    assert_eq!(h.output_snapshot(pw1), h.output_snapshot(pw2));
    Ok(())
}

#[test]
fn watermark_retraction_zero_weight_and_external_advance_hardening() -> TestResult {
    // 1. TumblingWindow: weight == 0 late event under LatePolicy::Retract emits NO empty retraction.
    let mut tw = TumblingWindow::<i64, i64>::new(10, 0, LatePolicy::Retract)?;
    let _ = tw.push(5, 1, 100, 1)?;
    let closed = tw.advance_watermark(10);
    assert_eq!(closed.len(), 1);
    assert_eq!(tw.active_windows(), 0);

    let zero_late = tw.push(3, 1, 100, 0)?;
    assert!(
        zero_late.retractions.is_empty(),
        "zero-weight late event must not emit empty retraction"
    );
    let real_late = tw.push(3, 1, 100, -1)?;
    assert_eq!(real_late.retractions.len(), 1);
    assert_eq!(real_late.retractions[0].0, 0);
    assert_eq!(real_late.retractions[0].1, ZBatch::singleton(1, 100, -1));

    // 2. FirstArrivalDedupWindow::advance_watermark monotonic closure & late rejection.
    let mut dw = FirstArrivalDedupWindow::<i64, i64>::new(10, 5, LatePolicy::Reject)?;
    let _ = dw.push(2, 7, 10)?;
    let _ = dw.push(4, 7, 99)?; // duplicate key ignored (first arrival wins)
    let _ = dw.push(12, 8, 20)?;
    assert_eq!(dw.active_windows(), 2);
    // Watermark currently 12 - 5 = 7; advancing to 7 or 5 is a no-op.
    assert!(dw.advance_watermark(5).is_empty());
    assert!(dw.advance_watermark(7).is_empty());
    // Advancing to 10 closes [0, 10) immediately while [10, 20) stays open.
    let c1 = dw.advance_watermark(10);
    assert_eq!(c1.len(), 1);
    assert_eq!(c1[0].start, 0);
    assert_eq!(c1[0].entries, ZBatch::singleton(7, 10, 1));
    assert_eq!(dw.active_windows(), 1);
    assert!(dw.push(6, 9, 30).is_err());

    // 3. SlidingWindowState::advance_watermark monotonic closure.
    let mut sw = SlidingWindowState::new(10, 5)?;
    let _ = sw.push(6, 1, 42, 1)?; // covers [0, 10) and [5, 15)
    assert_eq!(sw.active_windows(), 2);
    assert!(sw.advance_watermark(4).is_empty());
    let sc1 = sw.advance_watermark(10);
    assert_eq!(sc1.len(), 1);
    assert_eq!(sc1[0].start, 0);
    assert_eq!(sw.active_windows(), 1);
    let sc2 = sw.advance_watermark(15);
    assert_eq!(sc2.len(), 1);
    assert_eq!(sc2[0].start, 5);
    assert_eq!(sw.active_windows(), 0);
    Ok(())
}

#[test]
fn plan_builder_validation_and_cse_nested_reach_edges() -> TestResult {
    let mut b2 = DbspPlanBuilder::new();
    let edges = b2.input("E")?;
    let seeds = b2.input("S")?;
    let r1 = b2.push(PlanOp::NestedReach {
        edges,
        seeds,
        max_steps: 8,
    })?;
    let r2 = b2.push(PlanOp::NestedReach {
        edges,
        seeds,
        max_steps: 8,
    })?;
    let max_d = zed_rt::MAX_DELAY_DEPTH;
    assert!(
        b2.push(PlanOp::Delay {
            src: edges,
            depth: max_d
        })
        .is_ok()
    );
    assert!(
        b2.push(PlanOp::Delay {
            src: edges,
            depth: max_d + 1
        })
        .is_err()
    );
    assert!(
        b2.push(PlanOp::WaveWindow {
            src: edges,
            width: max_d + 1,
        })
        .is_err()
    );
    let o1 = b2.output("r1", r1)?;
    let o2 = b2.output("r2", r2)?;
    let plan = b2.build()?;
    assert_eq!(plan.canonical_node(r2), Some(r1));
    let mut h = plan.instantiate()?;
    let outs = h.step(&[zb(&[(1, 2, 1)])?, zb(&[(1, 0, 1)])?])?;
    assert_eq!(outs.get(o1), outs.get(o2));
    Ok(())
}
