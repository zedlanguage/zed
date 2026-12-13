//! `ZedPL/zedc#7` (+ `zed.rezono.org`): long-lived multi-output DBSP plan handles with
//! epoch staging and atomic two-phase prepare / commit / rollback, checked against a
//! from-scratch batch interpreter after every call.

#![forbid(unsafe_code)]

#[path = "dbsp_issue_oracle/mod.rs"]
pub mod oracle;

use std::collections::BTreeSet;

use oracle::{Rng, ZMap, integrate, map_diff, map_to_batch, reach_batch, toggle, zb};
use zed_rt::abi_dbsp_ops::{
    FILTER_KEY_LT, FILTER_POS_WEIGHT, FILTER_VAL_MOD_ZERO, MAP_KEY_MOD, MAP_MUL_VAL,
    eval_zset_filter, eval_zset_map,
};
use zed_rt::dbsp::{
    CompiledDbspPlan, DbspPlanBuilder, DbspPlanHandle, JoinColumn, JoinProjection, PlanNode,
    PlanOp, StepControl,
};
use zed_rt::{DbspError, ZBatch, ZSetError};

type TestResult = Result<(), Box<dyn std::error::Error>>;
type Batch = ZBatch<i64, i64>;

const C: i64 = 7;
const ALPHA: i64 = 100;
const BETA: i64 = 200;

/// Rezono witness/answer plan: `W = (L ⋈ R) -> (c, k)`, `A = distinct(π_c W)`.
fn rezono_plan() -> Result<(CompiledDbspPlan, PlanNode), DbspError> {
    let mut b = DbspPlanBuilder::new();
    let l = b.input("L")?;
    let r = b.input("R")?;
    let proj = JoinProjection {
        key: JoinColumn::Const(C),
        val: JoinColumn::Key,
    };
    let w = b.push(PlanOp::Join {
        left: l,
        right: r,
        proj,
    })?;
    let p = b.push(PlanOp::Map {
        src: w,
        tag: MAP_MUL_VAL,
        param: 0,
    })?;
    let a = b.push(PlanOp::Distinct { src: p })?;
    let _ = b.output("witness", w)?;
    let _ = b.output("answer", a)?;
    Ok((b.build()?, w))
}

fn rezono_calls() -> Vec<[Batch; 2]> {
    vec![
        [zb(&[(ALPHA, 0, 1)]), zb(&[(ALPHA, 0, 1)])],
        [
            zb(&[(ALPHA, 0, -1), (BETA, 0, 1)]),
            zb(&[(ALPHA, 0, -1), (BETA, 0, 1)]),
        ],
        [zb(&[]), zb(&[(BETA, 0, -1)])],
    ]
}

fn rezono_expected() -> Vec<[Batch; 2]> {
    vec![
        [zb(&[(C, ALPHA, 1)]), zb(&[(C, 0, 1)])],
        [zb(&[(C, ALPHA, -1), (C, BETA, 1)]), zb(&[])],
        [zb(&[(C, BETA, -1)]), zb(&[(C, 0, -1)])],
    ]
}

/// Batch evaluation of the Rezono plan on an input prefix.
fn rezono_batch(l: &ZMap, r: &ZMap) -> (ZMap, ZMap) {
    let mut w = ZMap::new();
    for (&(k, _), &wl) in l {
        for (_, &wr) in r.range((k, i64::MIN)..=(k, i64::MAX)) {
            *w.entry((C, k)).or_insert(0) += wl * wr;
        }
    }
    w.retain(|_, x| *x != 0);
    let total: i64 = w.values().sum();
    let a = if total > 0 {
        ZMap::from([((C, 0), 1)])
    } else {
        ZMap::new()
    };
    (w, a)
}

fn outputs_of(h: &DbspPlanHandle) -> Vec<Batch> {
    h.outputs().iter().cloned().collect()
}

#[test]
fn issue7_rezono_acceptance_calls_exact_deltas_and_prefix_integration() -> TestResult {
    let (plan, _) = rezono_plan()?;
    let mut h = plan.instantiate()?;
    let (wp, ap) = (
        plan.output_port("witness").ok_or("w")?,
        plan.output_port("answer").ok_or("a")?,
    );
    let (mut l, mut r, mut wi, mut ai) = (ZMap::new(), ZMap::new(), ZMap::new(), ZMap::new());
    for (call, (inputs, want)) in rezono_calls().iter().zip(rezono_expected()).enumerate() {
        let out = h.step(inputs)?;
        assert_eq!(out.len(), 2);
        assert_eq!(out.get(wp), Some(&want[0]), "call {} witness", call + 1);
        assert_eq!(out.get(ap), Some(&want[1]), "call {} answer", call + 1);
        integrate(&mut l, &inputs[0]);
        integrate(&mut r, &inputs[1]);
        integrate(&mut wi, &want[0]);
        integrate(&mut ai, &want[1]);
        let (bw, ba) = rezono_batch(&l, &r);
        assert_eq!((wi.clone(), ai.clone()), (bw, ba));
        assert_eq!(h.output_snapshot(wp), Some(map_to_batch(&wi)));
        assert_eq!(h.output_snapshot(ap), Some(map_to_batch(&ai)));
    }
    assert_eq!(h.epoch(), 3);
    Ok(())
}

#[test]
fn issue7_injected_failure_after_join_staging_rolls_back_bit_identically() -> TestResult {
    let (plan, join) = rezono_plan()?;
    let mut h = plan.instantiate()?;
    let calls = rezono_calls();
    let _ = h.step(&calls[0])?;
    let before = h.snapshot_state();
    // (a) Abort hook fires right after the join stages call 2 (before the answer commits).
    h.stage(&calls[1])?;
    let err = h.prepare_with(&mut |n| {
        if n == join {
            StepControl::Abort
        } else {
            StepControl::Continue
        }
    });
    assert_eq!(
        err.err(),
        Some(DbspError::StepAborted { node: join.index() })
    );
    assert!(!h.is_prepared() && !h.has_pending());
    assert_eq!(h.snapshot_state(), before);
    // (b) Fully prepared, then aborted before commit.
    h.stage(&calls[1])?;
    let staged: Vec<Batch> = h.prepare()?.iter().cloned().collect();
    assert_eq!(staged, rezono_expected()[1].to_vec());
    h.rollback();
    assert_eq!(h.snapshot_state(), before);
    // Retry reproduces the uninterrupted run exactly.
    let _ = h.step(&calls[1])?;
    assert_eq!(outputs_of(&h), rezono_expected()[1].to_vec());
    let _ = h.step(&calls[2])?;
    assert_eq!(outputs_of(&h), rezono_expected()[2].to_vec());
    Ok(())
}

#[test]
fn issue7_mid_wave_operator_failure_publishes_nothing() -> TestResult {
    let mut b = DbspPlanBuilder::new();
    let x = b.input("x")?;
    let d = b.push(PlanOp::Distinct { src: x })?;
    let boom = b.push(PlanOp::Map {
        src: x,
        tag: MAP_MUL_VAL,
        param: i64::MAX,
    })?;
    let _ = b.output("d", d)?;
    let _ = b.output("boom", boom)?;
    let mut h = b.build()?.instantiate()?;
    let _ = h.step(&[zb(&[(1, 1, 1)])])?;
    let before = h.snapshot_state();
    let err = h.step(&[zb(&[(2, 0, 1), (3, 2, 1)])]);
    assert!(matches!(
        err,
        Err(DbspError::ZSet(ZSetError::WeightOverflow))
    ));
    assert_eq!(h.snapshot_state(), before);
    assert!(h.outputs().iter().all(ZBatch::is_empty));
    let ok = h.step(&[zb(&[(2, 0, 1)])])?;
    assert_eq!(
        ok.iter().cloned().collect::<Vec<_>>(),
        vec![zb(&[(2, 0, 1)]), zb(&[(2, 0, 1)])]
    );
    Ok(())
}

#[test]
fn issue7_epoch_staging_equals_single_consolidated_step() -> TestResult {
    let plan = random_plan()?;
    let (mut staged, mut single) = (plan.instantiate()?, plan.instantiate()?);
    let b1 = [
        zb(&[(1, 0, 1), (2, 0, 1)]),
        zb(&[(1, 0, 1)]),
        zb(&[(1, 2, 1)]),
    ];
    let b2 = [
        zb(&[(2, 0, -1), (3, 1, 1)]),
        zb(&[(3, 0, 1)]),
        zb(&[(2, 3, 1)]),
    ];
    let sum: Vec<Batch> = b1
        .iter()
        .zip(&b2)
        .map(|(a, b)| a.add(b))
        .collect::<Result<_, _>>()?;
    staged.stage(&b1)?;
    staged.stage(&b2)?;
    staged.stage_port(plan.input_port("E").ok_or("E")?, &zb(&[]))?;
    assert!(staged.has_pending());
    let _ = staged.prepare()?;
    let a: Vec<Batch> = staged.commit()?.iter().cloned().collect();
    let b: Vec<Batch> = single.step(&sum)?.iter().cloned().collect();
    assert_eq!(a, b);
    assert_eq!(staged.snapshot_state(), single.snapshot_state());
    Ok(())
}

#[test]
fn issue7_phase_and_port_misuse_fail_closed_without_mutation() -> TestResult {
    let (plan, _) = rezono_plan()?;
    let mut h = plan.instantiate()?;
    assert!(matches!(h.commit(), Err(DbspError::PlanPhase { .. })));
    assert!(matches!(
        h.stage(&[zb(&[])]),
        Err(DbspError::InvalidPlan { .. })
    ));
    let l = plan.input_port("L").ok_or("L")?;
    h.stage_port(l, &zb(&[(1, 0, i64::MAX)]))?;
    assert!(h.stage_port(l, &zb(&[(1, 0, 1)])).is_err());
    assert!(h.stage(&[zb(&[(1, 0, 1)]), zb(&[])]).is_err());
    let _ = h.prepare()?;
    assert!(h.is_prepared());
    assert!(matches!(h.prepare(), Err(DbspError::PlanPhase { .. })));
    assert!(matches!(
        h.stage(&rezono_calls()[0]),
        Err(DbspError::PlanPhase { .. })
    ));
    assert!(matches!(
        h.stage_port(l, &zb(&[])),
        Err(DbspError::PlanPhase { .. })
    ));
    let _ = h.commit()?;
    let big = random_plan()?;
    let far_in = big.input_port("E").ok_or("E")?;
    let far_out = big.output_port("reach").ok_or("reach")?;
    assert!(matches!(
        h.stage_port(far_in, &zb(&[])),
        Err(DbspError::InvalidPlan { .. })
    ));
    assert!(h.output_snapshot(far_out).is_none());
    assert!(h.outputs().get(far_out).is_none());
    assert!(!h.outputs().is_empty());
    assert_eq!(plan.input_node(l).map(PlanNode::index), Some(0));
    assert!(plan.input_node(far_in).is_none() && plan.output_node(far_out).is_none());
    assert!(DbspPlanBuilder::new().build().is_err());
    assert_eq!(h.plan(), &plan);
    Ok(())
}

/// Plan exercising every operator kind, recursion inside a join, and duplicate taps.
fn random_plan() -> Result<CompiledDbspPlan, DbspError> {
    let mut b = DbspPlanBuilder::new();
    let l = b.input("L")?;
    let r = b.input("R")?;
    let e = b.input("E")?;
    let key_c = JoinProjection {
        key: JoinColumn::Const(C),
        val: JoinColumn::Key,
    };
    let w = b.push(PlanOp::Join {
        left: l,
        right: r,
        proj: key_c,
    })?;
    let p = b.push(PlanOp::Map {
        src: w,
        tag: MAP_MUL_VAL,
        param: 0,
    })?;
    let a = b.push(PlanOp::Distinct { src: p })?;
    let f = b.push(PlanOp::Filter {
        src: l,
        tag: FILTER_KEY_LT,
        param: 4,
    })?;
    let s = b.push(PlanOp::Add { lhs: f, rhs: r })?;
    let n = b.push(PlanOp::Negate { src: s })?;
    let dl = b.push(PlanOp::Delay { src: s, depth: 2 })?;
    let win = b.push(PlanOp::WaveWindow { src: l, width: 3 })?;
    let reach = b.push(PlanOp::NestedReach {
        edges: e,
        seeds: l,
        max_steps: 64,
    })?;
    let kv = JoinProjection {
        key: JoinColumn::Key,
        val: JoinColumn::Right,
    };
    let rj = b.push(PlanOp::Join {
        left: reach,
        right: r,
        proj: kv,
    })?;
    let rd = b.push(PlanOp::Distinct { src: rj })?;
    let km = b.push(PlanOp::Map {
        src: l,
        tag: MAP_KEY_MOD,
        param: 2,
    })?;
    let kd = b.push(PlanOp::Distinct { src: km })?;
    let self_j = b.push(PlanOp::Join {
        left: r,
        right: r,
        proj: JoinProjection {
            key: JoinColumn::Left,
            val: JoinColumn::Right,
        },
    })?;
    let taps = [w, a, n, dl, win, reach, rd, kd, self_j, w];
    for (name, node) in OUTPUT_NAMES.iter().zip(taps) {
        let _ = b.output(name, node)?;
    }
    b.build()
}

fn project(col: JoinColumn, k: i64, l: i64, r: i64) -> i64 {
    match col {
        JoinColumn::Key => k,
        JoinColumn::Left => l,
        JoinColumn::Right => r,
        JoinColumn::Const(c) => c,
    }
}

fn snap_join(l: &ZMap, r: &ZMap, proj: JoinProjection) -> ZMap {
    let mut out = ZMap::new();
    for (&(k, lv), &wl) in l {
        for (&(_, rv), &wr) in r.range((k, i64::MIN)..=(k, i64::MAX)) {
            let kv = (project(proj.key, k, lv, rv), project(proj.val, k, lv, rv));
            *out.entry(kv).or_insert(0) += wl * wr;
        }
    }
    out.retain(|_, w| *w != 0);
    out
}

fn to_map(b: &Batch) -> ZMap {
    let mut m = ZMap::new();
    integrate(&mut m, b);
    m
}

type Res<T> = Result<T, Box<dyn std::error::Error>>;

/// From-scratch snapshot semantics of every node at epoch `t` given input histories.
fn batch_eval(plan: &CompiledDbspPlan, inputs: &[Vec<ZMap>], t: usize) -> Res<Vec<ZMap>> {
    let mut hist: Vec<Vec<ZMap>> = vec![Vec::new(); plan.node_count()];
    for time in 0..=t {
        for (i, op) in plan.ops().iter().enumerate() {
            let at = |n: PlanNode, h: &Vec<Vec<ZMap>>| h[n.index()][time].clone();
            let back = |n: PlanNode, k: usize, h: &Vec<Vec<ZMap>>| {
                time.checked_sub(k)
                    .map_or_else(ZMap::new, |tt| h[n.index()][tt].clone())
            };
            let snap = match *op {
                PlanOp::Input { port } => inputs[port.index()][time].clone(),
                PlanOp::Map { src, tag, param } => {
                    to_map(&eval_zset_map(&map_to_batch(&at(src, &hist)), tag, param)?)
                }
                PlanOp::Filter { src, tag, param } => to_map(&eval_zset_filter(
                    &map_to_batch(&at(src, &hist)),
                    tag,
                    param,
                )?),
                PlanOp::Add { lhs, rhs } => {
                    to_map(&map_to_batch(&at(lhs, &hist)).add(&map_to_batch(&at(rhs, &hist)))?)
                }
                PlanOp::Negate { src } => to_map(&map_to_batch(&at(src, &hist)).negate()?),
                PlanOp::Join { left, right, proj } => {
                    snap_join(&at(left, &hist), &at(right, &hist), proj)
                }
                PlanOp::Distinct { src } => oracle::distinct(&at(src, &hist)),
                PlanOp::Delay { src, depth } => back(src, depth, &hist),
                PlanOp::WaveWindow { src, width } => {
                    to_map(&map_diff(&at(src, &hist), &back(src, width, &hist)))
                }
                PlanOp::NestedReach {
                    edges,
                    seeds,
                    max_steps,
                } => reach_batch(&at(seeds, &hist), &at(edges, &hist), max_steps)
                    .ok_or("reach oracle diverged")?,
            };
            hist[i].push(snap);
        }
    }
    Ok(hist
        .into_iter()
        .map(|mut h| h.pop().unwrap_or_default())
        .collect())
}

fn random_inputs(rng: &mut Rng, sets: &mut [BTreeSet<(i64, i64)>; 3]) -> [Batch; 3] {
    let mut out: [Vec<(i64, i64, i64)>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    for (port, set) in sets.iter_mut().enumerate() {
        for _ in 0..rng.below(3) {
            let k = rng.below(6);
            let v = if port == 2 {
                rng.below(6)
            } else {
                rng.below(2)
            };
            out[port].push(toggle(set, (k, v)));
        }
    }
    [zb(&out[0]), zb(&out[1]), zb(&out[2])]
}

#[test]
fn issue7_random_multi_output_plan_matches_batch_interpreter() -> TestResult {
    let plan = random_plan()?;
    for seed in 1..=12u64 {
        let mut rng = Rng::new(seed * 65_537);
        let mut h = plan.instantiate()?;
        let mut sets: [BTreeSet<(i64, i64)>; 3] = Default::default();
        let mut hist: Vec<Vec<ZMap>> = vec![Vec::new(); 3];
        let mut snaps: Vec<ZMap> = vec![ZMap::new(); plan.node_count()];
        for t in 0..40usize {
            let inputs = random_inputs(&mut rng, &mut sets);
            for (port, set) in sets.iter().enumerate() {
                hist[port].push(set.iter().map(|&kv| (kv, 1)).collect());
            }
            if rng.below(5) == 0 {
                let before = h.snapshot_state();
                h.stage(&inputs)?;
                let abort_at = rng.below(plan.node_count() as u64) as usize;
                let res = h.prepare_with(&mut |n| {
                    if n.index() == abort_at {
                        StepControl::Abort
                    } else {
                        StepControl::Continue
                    }
                });
                assert!(res.is_err());
                assert_eq!(h.snapshot_state(), before);
            }
            let got: Vec<Batch> = h.step(&inputs)?.iter().cloned().collect();
            let now = batch_eval(&plan, &hist, t)?;
            let want: Vec<Batch> = plan_outputs(&plan)?
                .iter()
                .map(|n| map_diff(&now[n.index()], &snaps[n.index()]))
                .collect();
            assert_eq!(got, want, "seed {seed} epoch {t}");
            snaps = now;
        }
    }
    Ok(())
}

fn plan_outputs(plan: &CompiledDbspPlan) -> Res<Vec<PlanNode>> {
    let mut out = Vec::new();
    for name in OUTPUT_NAMES {
        let port = plan.output_port(name).ok_or("missing output port")?;
        out.push(plan.output_node(port).ok_or("missing output node")?);
    }
    Ok(out)
}

const OUTPUT_NAMES: [&str; 10] = [
    "witness",
    "answer",
    "neg",
    "delay",
    "window",
    "reach",
    "reach_join",
    "keymod",
    "self_join",
    "witness_dup",
];

/// Returns a node id that does not exist in a single-input builder.
fn foreign_node(len: usize) -> Result<PlanNode, DbspError> {
    let mut b = DbspPlanBuilder::new();
    let mut last = b.input("x")?;
    for _ in 0..len {
        last = b.push(PlanOp::Negate { src: last })?;
    }
    Ok(last)
}

#[test]
fn issue7_builder_and_spec_validation_fail_closed() -> TestResult {
    let mut b = DbspPlanBuilder::new();
    let x = b.input("x")?;
    assert!(b.input("x").is_err());
    let missing = foreign_node(5)?;
    let bad = [
        PlanOp::Negate { src: missing },
        PlanOp::Map {
            src: x,
            tag: 99,
            param: 0,
        },
        PlanOp::Map {
            src: x,
            tag: MAP_KEY_MOD,
            param: 0,
        },
        PlanOp::Filter {
            src: x,
            tag: FILTER_POS_WEIGHT,
            param: 0,
        },
        PlanOp::Filter {
            src: x,
            tag: FILTER_VAL_MOD_ZERO,
            param: -1,
        },
        PlanOp::Delay { src: x, depth: 0 },
        PlanOp::WaveWindow { src: x, width: 0 },
        PlanOp::NestedReach {
            edges: x,
            seeds: x,
            max_steps: 0,
        },
        PlanOp::NestedReach {
            edges: missing,
            seeds: x,
            max_steps: 1,
        },
        PlanOp::NestedReach {
            edges: x,
            seeds: missing,
            max_steps: 1,
        },
        PlanOp::Add {
            lhs: x,
            rhs: missing,
        },
        PlanOp::Join {
            left: missing,
            right: x,
            proj: JoinProjection {
                key: JoinColumn::Key,
                val: JoinColumn::Key,
            },
        },
        PlanOp::Input {
            port: random_plan()?.input_port("E").ok_or("E")?,
        },
    ];
    for op in bad {
        assert!(
            matches!(b.push(op), Err(DbspError::InvalidPlan { .. })),
            "{op:?}"
        );
    }
    assert!(b.output("o", missing).is_err());
    let _ = b.output("o", x)?;
    assert!(b.output("o", x).is_err());
    let plan = b.build()?;
    assert_eq!(
        (plan.node_count(), plan.input_count(), plan.output_count()),
        (1, 1, 1)
    );
    assert!(plan.input_port("nope").is_none() && plan.output_port("nope").is_none());
    assert!(!plan.is_arranged(x) && !plan.is_arranged(missing));
    let bad_specs: [&[i64]; 8] = [
        &[],
        &[0, 0, 0],
        &[42, 0, 0, 0, 0, 0, 0],
        &[0, 0, 0, 0, 0, 0, 0, 4, -1, 0, 0, 0, 0, 0],
        &[0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
        &[0, 0, 0, 0, 0, 0, 0, 7, 0, -1, 0, 0, 0, 0],
        &[0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 9, 0, 0, 0],
        &[0, 0, 0, 0, 0, 0, 0, 10, 3, 0, 0, 0, 0, 0],
    ];
    for spec in bad_specs {
        assert!(zed_rt::dbsp::decode_plan_spec(spec).is_err(), "{spec:?}");
    }
    Ok(())
}
