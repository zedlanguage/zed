//! Unit tests for batch-lifting and scan-checkpointing executors and helpers.

use zed_num::Int;
use zed_zir::ml_kernel::{BatchLiftPlan, LiftDecision};
use zed_zir::{
    ConstVal, IdSpan, Node, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind, ValueDef,
    ValueOrigin, ZirModule,
};

use super::{
    BatchLiftConfig, batched_contract_lifted, batched_contract_reference, ceil_log2,
    enclosing_theta, lift_nest, plan_batch_lifts, plan_scan_checkpoints, scan_vjp_checkpointed,
    scan_vjp_full_tape, static_trip_count, strides, uses_both,
};
use crate::ad_opt::{RevolveAction, plan_revolve};
use crate::ml_view::MlView;

fn lift(decision: LiftDecision) -> BatchLiftPlan {
    BatchLiftPlan {
        outer: NodeId(0),
        inner: NodeId(1),
        batch_stride: 1,
        inner_stride: 0,
        decision,
        lanes: 8,
    }
}

#[test]
fn lifted_contraction_is_bit_identical() {
    let (nb, d) = (5usize, 7usize);
    let x: Vec<f64> = (0..nb * d).map(|i| (i as f64 * 0.37).cos()).collect();
    let w: Vec<f64> = (0..d).map(|j| (j as f64 * 1.1).sin()).collect();
    let f = |v: f64| v * v;
    let r = batched_contract_reference(&x, &w, nb, &f);
    for decision in [LiftDecision::LiftInward, LiftDecision::KeepContiguous] {
        let l = batched_contract_lifted(&lift(decision), &x, &w, nb, &f);
        let bits = |v: &[f64]| v.iter().map(|z| z.to_bits()).collect::<Vec<_>>();
        assert_eq!(bits(&r), bits(&l));
    }
}

#[test]
fn checkpointed_vjp_matches_full_tape() {
    let xs: Vec<f64> = (0..37).map(|t| (t as f64 * 0.21).sin()).collect();
    let full = scan_vjp_full_tape(0.93, 0.4, 1.5, 0.2, &xs);
    for slots in [1usize, 2, 3, 6] {
        let plan = plan_revolve(xs.len(), slots).expect("revolve plan");
        let ck = scan_vjp_checkpointed(&plan, 0.93, 0.4, 1.5, 0.2, &xs).expect("consistent plan");
        assert_eq!(
            (full.0.to_bits(), full.1.to_bits()),
            (ck.0.to_bits(), ck.1.to_bits())
        );
    }
    let plan = plan_revolve(xs.len(), 3).expect("revolve plan");
    assert!(scan_vjp_checkpointed(&plan, 0.9, 0.4, 1.0, 0.2, &xs[1..]).is_none());
    let mut broken = plan.clone();
    broken
        .actions
        .insert(0, RevolveAction::Advance { from: 5, to: 6 });
    assert!(scan_vjp_checkpointed(&broken, 0.9, 0.4, 1.0, 0.2, &xs).is_none());
    let mut bad_turn = plan;
    bad_turn
        .actions
        .insert(0, RevolveAction::YouTurn { step: 9 });
    assert!(scan_vjp_checkpointed(&bad_turn, 0.9, 0.4, 1.0, 0.2, &xs).is_none());
}

#[test]
fn log2_and_empty_modules() {
    assert_eq!(
        [1, 2, 3, 4, 5, 64, 65, 1024].map(ceil_log2),
        [1, 1, 2, 2, 3, 6, 7, 10]
    );
    let cfg = BatchLiftConfig::default();
    assert_eq!((cfg.lanes, cfg.default_steps), (8, 1024));
    let m = ZirModule::new();
    assert!(plan_batch_lifts(&m, &cfg).is_ok_and(|r| r.plans.is_empty()));
    assert!(plan_scan_checkpoints(&m, &cfg, &[]).is_ok_and(|r| r.plans.is_empty()));
}

#[test]
fn stride_and_trip_count_edges_are_total() {
    let mut m = ZirModule::new();
    let empty_sp = IdSpan { start: 0, len: 0 };
    let bad_sp = IdSpan { start: 99, len: 1 };
    let r0 = m.regions.push(Region {
        kind: RegionKind::ThetaBody,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let n_ret = m.nodes.push(Node {
        region: r0,
        kind: NodeKind::Return,
        inputs: empty_sp,
        outputs: bad_sp,
    });
    let n_empty_out = m.nodes.push(Node {
        region: r0,
        kind: NodeKind::Return,
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let c_neg = m.consts.push(ConstVal::Int(Int::from(-1)));
    let n_neg = m.nodes.push(Node {
        region: r0,
        kind: NodeKind::Const(c_neg),
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let v_neg = m.values.push(ValueDef {
        region: r0,
        origin: ValueOrigin::NodeOutput {
            node: n_neg,
            index: 0,
        },
        name: None,
    });
    let shl_in = u32::try_from(m.value_pool.len()).unwrap_or(0);
    m.value_pool.extend_from_slice(&[v_neg, v_neg]);
    let n_shl = m.nodes.push(Node {
        region: r0,
        kind: NodeKind::Prim(PrimOp::Shl),
        inputs: IdSpan {
            start: shl_in,
            len: 2,
        },
        outputs: empty_sp,
    });
    let v_shl = m.values.push(ValueDef {
        region: r0,
        origin: ValueOrigin::NodeOutput {
            node: n_shl,
            index: 0,
        },
        name: None,
    });
    // Chain 35 unary Neg nodes so `uses_both` hits its 32-step budget cap.
    let mut cur = v_neg;
    for _ in 0..35 {
        let start = u32::try_from(m.value_pool.len()).unwrap_or(0);
        m.value_pool.push(cur);
        let nd = m.nodes.push(Node {
            region: r0,
            kind: NodeKind::Prim(PrimOp::Neg),
            inputs: IdSpan { start, len: 1 },
            outputs: empty_sp,
        });
        cur = m.values.push(ValueDef {
            region: r0,
            origin: ValueOrigin::NodeOutput { node: nd, index: 0 },
            name: None,
        });
    }
    let n_th_empty = m.nodes.push(Node {
        region: r0,
        kind: NodeKind::Theta { body: r0 },
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let n_th_oob = m.nodes.push(Node {
        region: r0,
        kind: NodeKind::Theta { body: RegionId(99) },
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let r_non_lt = m.regions.push(Region {
        kind: RegionKind::ThetaBody,
        params: Vec::new(),
        nodes: vec![n_ret, n_empty_out],
        results: vec![v_neg],
    });
    let n_th_non_lt = m.nodes.push(Node {
        region: r0,
        kind: NodeKind::Theta { body: r_non_lt },
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let view = MlView::new(&m);
    assert_eq!(enclosing_theta(&view, NodeId(99)), None);
    assert_eq!(strides(&view, v_shl, r0, r_non_lt, 0), None);
    assert!(!uses_both(&view, cur, r_non_lt, r0));
    assert!(
        lift_nest(
            &view,
            n_th_empty,
            r0,
            n_th_non_lt,
            r_non_lt,
            &BatchLiftConfig::default()
        )
        .is_none()
    );
    assert_eq!(static_trip_count(&view, NodeId(99)), None);
    assert_eq!(static_trip_count(&view, n_ret), None);
    assert_eq!(static_trip_count(&view, n_th_oob), None);
    assert_eq!(static_trip_count(&view, n_th_empty), None);
    assert_eq!(static_trip_count(&view, n_th_non_lt), None);
}
