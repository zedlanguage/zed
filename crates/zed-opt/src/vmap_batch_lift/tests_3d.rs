//! Unit tests for 3D batch lifting, `ElseHandle`-wrapped reads, `PrimOp::Sub`
//! strides, dominant-read voting, L1-tiled contractions, and tiled 3D matmul.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::ml_kernel::{BatchLiftPlan, LiftDecision};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionKind, ZirType,
};

use super::{
    BATCH_TILE_LANES, BatchLiftConfig, batched_contract_lifted, batched_contract_reference,
    batched_matmul_tiled_into, plan_batch_lifts, strides,
};
use crate::ml_view::MlView;

fn naive_batched_matmul(
    a: &[f64],
    b: &[f64],
    batch: usize,
    m: usize,
    k: usize,
    n: usize,
) -> Vec<f64> {
    let mut out = vec![0.0; batch * m * n];
    for bi in 0..batch {
        for i in 0..m {
            for j in 0..n {
                let mut acc = 0.0;
                for p in 0..k {
                    acc += a[bi * m * k + i * k + p] * b[bi * k * n + p * n + j];
                }
                out[bi * m * n + i * n + j] = acc;
            }
        }
    }
    out
}

#[test]
fn l1_tiled_contraction_and_3d_matmul_are_bit_identical() {
    let batch = BATCH_TILE_LANES * 3 + 11;
    let d = 19usize;
    let x: Vec<f64> = (0..batch * d)
        .map(|i| ((i as f64) * 0.13 - 3.5).sin())
        .collect();
    let w: Vec<f64> = (0..d).map(|j| ((j as f64) * 0.71).cos()).collect();
    let f = |v: f64| v * v + 0.25 * v;
    let reference = batched_contract_reference(&x, &w, batch, &f);
    let plan = BatchLiftPlan {
        outer: NodeId(0),
        inner: NodeId(1),
        batch_stride: 1,
        inner_stride: i64::try_from(batch).unwrap_or(1),
        decision: LiftDecision::LiftInward,
        lanes: 8,
    };
    let lifted = batched_contract_lifted(&plan, &x, &w, batch, &f);
    let bits = |s: &[f64]| s.iter().map(|v| v.to_bits()).collect::<Vec<_>>();
    assert_eq!(bits(&reference), bits(&lifted));

    // 3D batched matmul with non-tile-multiple dimensions.
    let (mb, m, k, n) = (3usize, 37usize, 19usize, 41usize);
    let a: Vec<f64> = (0..mb * m * k)
        .map(|i| ((i as f64) * 0.07 - 1.2).sin())
        .collect();
    let b: Vec<f64> = (0..mb * k * n)
        .map(|i| ((i as f64) * 0.11 + 0.5).cos())
        .collect();
    let expected = naive_batched_matmul(&a, &b, mb, m, k, n);
    let mut actual = vec![-99.0; mb * m * n];
    batched_matmul_tiled_into(&a, &b, &mut actual, mb, m, k, n);
    assert_eq!(bits(&expected), bits(&actual));

    // Edge cases: zero dims and truncated output/rhs buffers stay total and safe.
    let mut empty = Vec::new();
    batched_matmul_tiled_into(&a, &b, &mut empty, 0, m, k, n);
    let mut short = vec![1.0; 5];
    batched_matmul_tiled_into(&a[..4], &b[..4], &mut short, 2, 2, 2, 2);
    assert_eq!(short.len(), 5);
}

#[test]
fn else_handle_and_3d_batch_nest_and_sub_strides() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (_, rid, fps) = b
        .begin_function(
            it.intern("nest_3d_else"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            true,
            sp,
        )
        .expect("fn");
    let (_, c0) = b
        .emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .expect("c0");
    let (_, c1) = b
        .emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("c1");
    let (_, c8) = b
        .emit_const(rid, ConstVal::Int(Int::from(8)), int_f.clone(), sp)
        .expect("c8");
    let (_, cf) = b
        .emit_const(rid, ConstVal::Bool(false), bool_f, sp)
        .expect("cf");

    // Outer batch loop (b_iv) -> middle row loop (r_iv) -> inner dot loop (k_iv).
    let (ob, ops) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
        .expect("ob");
    let (mb, mps) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
        .expect("mb");
    let (ib, ips) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
        .expect("ib");

    // Index: ((k_iv * 8) + b_iv) - c0 => batch_stride = 1, inner_stride = 8 (LiftInward).
    let (_, k8) = b
        .emit_prim(ib, PrimOp::Mul, &[ips[0], c8], int_f.clone(), sp)
        .expect("k8");
    let (_, k8b) = b
        .emit_prim(ib, PrimOp::Add, &[k8, ops[0]], int_f.clone(), sp)
        .expect("k8b");
    let (_, idx_sub) = b
        .emit_prim(ib, PrimOp::Sub, &[k8b, c0], int_f.clone(), sp)
        .expect("sub");

    // Wrap ArrayGet inside an ElseHandle body (`arr[idx] else #outOfBounds -> 0`).
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, got) = b
        .emit_prim(eb, PrimOp::ArrayGet, &[fps[0], idx_sub], int_f.clone(), sp)
        .expect("ag");
    b.set_region_results(eb, &[got]).expect("ebr");
    let (eh, _) = b
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(int_f.clone())])
        .expect("eh");
    let (_, ez) = b
        .emit_const(eh, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .expect("ez");
    b.set_region_results(eh, &[ez]).expect("ehr");
    let arm = ElseArm {
        atom: it.intern("outOfBounds"),
        handler: eh,
    };
    let _ = b
        .emit_else_handle(ib, eb, &[arm], None, &[], std::slice::from_ref(&int_f), sp)
        .expect("ehnode");

    let (_, k_next) = b
        .emit_prim(ib, PrimOp::Add, &[ips[0], c1], int_f.clone(), sp)
        .expect("kn");
    b.set_region_results(ib, &[cf, k_next]).expect("ibr");
    let (in_nid, _) = b
        .emit_theta(mb, ib, &[c0], std::slice::from_ref(&int_f), sp)
        .expect("it");

    let (_, m_next) = b
        .emit_prim(mb, PrimOp::Add, &[mps[0], c1], int_f.clone(), sp)
        .expect("mn");
    b.set_region_results(mb, &[cf, m_next]).expect("mbr");
    let _ = b
        .emit_theta(ob, mb, &[c0], std::slice::from_ref(&int_f), sp)
        .expect("mt");

    let (_, o_next) = b
        .emit_prim(ob, PrimOp::Add, &[ops[0], c1], int_f.clone(), sp)
        .expect("on");
    b.set_region_results(ob, &[cf, o_next]).expect("obr");
    let (out_nid, _) = b.emit_theta(rid, ob, &[c0], &[int_f], sp).expect("ot");
    b.set_region_results(rid, &[c0]).expect("rr");

    let m = b.finish();
    let view = MlView::new(&m);
    assert_eq!(strides(&view, idx_sub, ob, ib, 0), Some((1, 8)));

    let rep = plan_batch_lifts(&m, &BatchLiftConfig::default()).expect("plan");
    assert_eq!(rep.plans.len(), 1);
    assert_eq!(rep.plans[0].outer, out_nid);
    assert_eq!(rep.plans[0].inner, in_nid);
    assert_eq!(rep.plans[0].decision, LiftDecision::LiftInward);
    assert_eq!(rep.plans[0].batch_stride, 1);
    assert_eq!(rep.plans[0].inner_stride, 8);
}
