//! Unit tests for the leveled reduction-fusion executors.

use zed_intern::SymId;
use zed_span::Span;
use zed_zir::ml_kernel::{ReduceChainKind, ReduceFusionPlan, ReduceSchedule};
use zed_zir::{
    ApplyTarget, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind, Region, RegionId, RegionKind,
    ValueDef, ValueId, ValueOrigin, ZirModule,
};

use super::{
    AttnOperands, EpilogueOperands, ReduceFuseConfig, attention_fused, attention_reference,
    body_of, builder_of, classify, epilogue_norm_fused, epilogue_norm_reference, indexed_buffers,
    is_max_select, levels, plan_reduce_fusion, streaming_stats_fused, streaming_stats_reference,
    uses_exp, welford_stats_fused,
};
use crate::ml_view::MlView;

fn plan(schedule: ReduceSchedule) -> ReduceFusionPlan {
    ReduceFusionPlan {
        buffer: ValueId(0),
        producer: Some(NodeId(1)),
        consumers: vec![NodeId(2), NodeId(3), NodeId(4)],
        levels: vec![0, 1, 1],
        kind: ReduceChainKind::SoftmaxWeighted,
        schedule,
        passes_before: 4,
        passes_after: 2,
        buffer_eliminated: schedule != ReduceSchedule::LeveledBuffered,
        tile: 64,
        nest_depth: 1,
    }
}

fn seq(n: usize, k: f64) -> Vec<f64> {
    (0..n).map(|i| ((i as f64) * k).sin()).collect()
}

fn bits(v: &[f64]) -> Vec<u64> {
    v.iter().map(|f| f.to_bits()).collect()
}

#[test]
fn attention_schedules_match_reference() {
    let (n, d) = (9usize, 3usize);
    let (q, k, v) = (seq(n * d, 0.7), seq(n * d, 1.3), seq(n * d, 0.4));
    let op = AttnOperands {
        q: &q,
        k: &k,
        v: &v,
        nq: n,
        n,
        d,
    };
    let exp = f64::exp;
    let r = attention_reference(&op, &exp);
    assert_eq!(r.len(), n * d);
    let remat = attention_fused(&plan(ReduceSchedule::LeveledRemat), &op, &exp);
    let buffered = attention_fused(&plan(ReduceSchedule::LeveledBuffered), &op, &exp);
    assert_eq!(bits(&r), bits(&remat));
    assert_eq!(bits(&r), bits(&buffered));
    let online = attention_fused(&plan(ReduceSchedule::OnlineRescale), &op, &exp);
    for (a, b) in online.iter().zip(&r) {
        assert!((a - b).abs() <= 1e-12, "online rescale drift {a} vs {b}");
    }
    let empty = AttnOperands { nq: 0, n: 0, ..op };
    assert!(attention_fused(&plan(ReduceSchedule::LeveledRemat), &empty, &exp).is_empty());
}

#[test]
fn epilogue_fused_matches_reference() {
    let (rows, cols) = (7usize, 4usize);
    let (w, b, x) = (seq(rows * cols, 0.9), seq(rows, 2.1), seq(cols, 0.3));
    let op = EpilogueOperands {
        w: &w,
        b: &b,
        x: &x,
        rows,
        cols,
        eps: 1e-5,
    };
    let act = |z: f64| z / (1.0 + (-1.702 * z).exp());
    assert_eq!(
        bits(&epilogue_norm_reference(&op, &act)),
        bits(&epilogue_norm_fused(&op, &act))
    );
    let short = EpilogueOperands { b: &[], ..op };
    assert_eq!(
        bits(&epilogue_norm_reference(&short, &act)),
        bits(&epilogue_norm_fused(&short, &act))
    );
}

#[test]
fn empty_module_and_config() {
    let cfg = ReduceFuseConfig::default();
    assert_eq!((cfg.tile, cfg.allow_online_rescale), (64, false));
    let rep = plan_reduce_fusion(&ZirModule::new(), None, &cfg);
    assert!(rep.is_ok_and(|r| r.plans.is_empty()));
}

#[test]
fn helper_edge_cases_are_total() {
    let mut m = ZirModule::new();
    let empty_sp = IdSpan { start: 0, len: 0 };
    let bad_sp = IdSpan { start: 99, len: 1 };
    let r0 = m.regions.push(Region {
        kind: RegionKind::Function,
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
    let n_gamma = m.nodes.push(Node {
        region: r0,
        kind: NodeKind::Gamma { branches: empty_sp },
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let n_app_oob = m.nodes.push(Node {
        region: r0,
        kind: NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(99)),
        },
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let f_empty = m.funcs.push(FuncDef {
        name: SymId(0),
        body: r0,
        exported: false,
        span: Span::synthetic(),
    });
    let n_app_empty = m.nodes.push(Node {
        region: r0,
        kind: NodeKind::Apply {
            target: ApplyTarget::Direct(f_empty),
        },
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let n_theta_oob = m.nodes.push(Node {
        region: r0,
        kind: NodeKind::Theta { body: RegionId(99) },
        inputs: empty_sp,
        outputs: empty_sp,
    });
    let v_param = m.values.push(ValueDef {
        region: r0,
        origin: ValueOrigin::RegionParam {
            region: r0,
            index: 0,
        },
        name: None,
    });
    let v_oob = m.values.push(ValueDef {
        region: r0,
        origin: ValueOrigin::NodeOutput {
            node: NodeId(99),
            index: 0,
        },
        name: None,
    });
    let v_gamma = m.values.push(ValueDef {
        region: r0,
        origin: ValueOrigin::NodeOutput {
            node: n_gamma,
            index: 0,
        },
        name: None,
    });
    let v_ret = m.values.push(ValueDef {
        region: r0,
        origin: ValueOrigin::NodeOutput {
            node: n_ret,
            index: 0,
        },
        name: None,
    });
    let v_app_oob = m.values.push(ValueDef {
        region: r0,
        origin: ValueOrigin::NodeOutput {
            node: n_app_oob,
            index: 0,
        },
        name: None,
    });
    let v_app_empty = m.values.push(ValueDef {
        region: r0,
        origin: ValueOrigin::NodeOutput {
            node: n_app_empty,
            index: 0,
        },
        name: None,
    });
    let v_th_oob = m.values.push(ValueDef {
        region: r0,
        origin: ValueOrigin::NodeOutput {
            node: n_theta_oob,
            index: 0,
        },
        name: None,
    });
    if let Some(reg) = m.regions.get_mut(r0) {
        reg.nodes.push(n_ret);
    }
    let view = MlView::new(&m);
    assert!(indexed_buffers(&view, r0).is_empty());
    assert_eq!(body_of(&view, n_ret), None);
    assert_eq!(body_of(&view, NodeId(99)), None);
    assert_eq!(levels(&view, &[n_ret]), vec![0]);
    assert!(!is_max_select(&view, v_param, v_param));
    assert!(!is_max_select(&view, v_param, v_oob));
    assert!(!is_max_select(&view, v_param, v_gamma));
    assert_eq!(
        classify(&view, &[n_ret, n_gamma], &[0, 1]),
        ReduceChainKind::EpilogueNorm
    );
    assert_eq!(builder_of(&view, v_ret), None);
    assert_eq!(builder_of(&view, v_app_oob), None);
    assert_eq!(builder_of(&view, v_app_empty), None);
    assert_eq!(builder_of(&view, v_th_oob), None);
    assert!(!uses_exp(&view, None, &[n_ret], &[1]));
}

#[test]
fn builder_of_and_ml_view_cover_direct_apply_const_acc_and_forwarded_gamma() {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType};

    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (f_mk, r_mk, ps_mk) = b
        .begin_function(
            it.intern("mk_arr"),
            &[ParamSpec::new(arr_f.clone())],
            true,
            sp,
        )
        .expect("fn");
    let (tb, tps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
        )
        .expect("tb");
    let (_, c0) = b
        .emit_const(tb, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .expect("c0");
    let (_, c1) = b
        .emit_const(tb, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("c1");
    let (_, cf) = b
        .emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)
        .expect("cf");
    let (_, pushed) = b
        .emit_prim(tb, PrimOp::ArrayPush, &[tps[0], tps[1]], arr_f.clone(), sp)
        .expect("push");
    let (_, inc) = b
        .emit_prim(tb, PrimOp::Add, &[tps[1], c1], int_f.clone(), sp)
        .expect("inc");
    // tps[2] resets to const `c0` -> hits `self.is_const(next)` skip in `accumulators`!
    b.set_region_results(tb, &[cf, pushed, inc, c0])
        .expect("tbr");
    let (_, z0) = b
        .emit_const(r_mk, ConstVal::Int(Int::from(0)), int_f.clone(), sp)
        .expect("z0");
    let (th_nid, th_outs) = b
        .emit_theta(
            r_mk,
            tb,
            &[ps_mk[0], z0, z0],
            &[arr_f.clone(), int_f.clone(), int_f.clone()],
            sp,
        )
        .expect("th");
    // Wrap th_outs[0] in a Gamma forwarding it as a RegionParam (covers loop_of Gamma forwarding!)
    let (_, ct) = b
        .emit_const(r_mk, ConstVal::Bool(true), bool_f.clone(), sp)
        .expect("ct");
    let (g0, g0p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f.clone())])
        .expect("g0");
    b.set_region_results(g0, &[g0p[0]]).expect("g0r");
    let (g1, g1p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f.clone())])
        .expect("g1");
    b.set_region_results(g1, &[g1p[0]]).expect("g1r");
    let (_, g_outs) = b
        .emit_gamma(
            r_mk,
            ct,
            &[th_outs[0]],
            &[g0, g1],
            std::slice::from_ref(&arr_f),
            sp,
        )
        .expect("gam");
    b.set_region_results(r_mk, &[g_outs[0]]).expect("mkr");

    let (_, r_call, ps_call) = b
        .begin_function(
            it.intern("caller"),
            &[ParamSpec::new(arr_f.clone())],
            true,
            sp,
        )
        .expect("caller");
    let (_, call_outs) = b
        .emit_apply(
            r_call,
            zed_zir::ApplyTarget::Direct(f_mk),
            &[ps_call[0]],
            &[arr_f],
            sp,
        )
        .expect("apply");
    b.set_region_results(r_call, &[call_outs[0]]).expect("cr");
    let m = b.finish();
    let view = MlView::new(&m);
    assert_eq!(view.loop_of(g_outs[0]), Some(th_nid));
    assert_eq!(builder_of(&view, call_outs[0]), Some(th_nid));
    assert_eq!(view.accumulators(tb).len(), 1);
    assert!(view.loops_feeding(g_outs[0], 0).is_empty());

    // Cover uses_exp closure with Some(&interner) hitting both non-exp and "exp" callees.
    let mut b_exp = ModuleBuilder::new();
    let (f_exp, r_exp, p_exp) = b_exp
        .begin_function(
            it.intern("exp"),
            &[ParamSpec::new(int_f.clone())],
            false,
            sp,
        )
        .expect("fexp");
    b_exp.set_region_results(r_exp, &[p_exp[0]]).expect("rexp");
    let (f_oth, r_oth, p_oth) = b_exp
        .begin_function(
            it.intern("other"),
            &[ParamSpec::new(int_f.clone())],
            false,
            sp,
        )
        .expect("foth");
    b_exp.set_region_results(r_oth, &[p_oth[0]]).expect("roth");
    let (_, r_m, p_m) = b_exp
        .begin_function(
            it.intern("m_exp"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )
        .expect("rm");
    let (tb_e, tp_e) = b_exp
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
        .expect("tbe");
    let (_, cf_e) = b_exp
        .emit_const(tb_e, ConstVal::Bool(false), bool_f.clone(), sp)
        .expect("cfe");
    let (_, eo1) = b_exp
        .emit_apply(
            tb_e,
            zed_zir::ApplyTarget::Direct(f_oth),
            &[tp_e[0]],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("eo1");
    let (_, eo2) = b_exp
        .emit_apply(
            tb_e,
            zed_zir::ApplyTarget::Direct(f_exp),
            &[eo1[0]],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("eo2");
    b_exp
        .set_region_results(tb_e, &[cf_e, eo2[0]])
        .expect("tber");
    let (th_e, _) = b_exp
        .emit_theta(r_m, tb_e, &[p_m[0]], std::slice::from_ref(&int_f), sp)
        .expect("the");
    b_exp.set_region_results(r_m, &[p_m[0]]).expect("rmr");
    let m_exp = b_exp.finish();
    let v_exp = MlView::new(&m_exp);
    assert!(uses_exp(&v_exp, Some(&it), &[th_e], &[1]));
    assert!(!uses_exp(&v_exp, Some(&it), &[th_e], &[0]));
    assert!(body_of(&v_exp, NodeId(99_999)).is_none());
    assert_eq!(levels(&v_exp, &[NodeId(99_999)]), vec![0]);
    assert_eq!(
        classify(&v_exp, &[NodeId(99_999)], &[1]),
        ReduceChainKind::EpilogueNorm
    );
    assert!(!uses_exp(&v_exp, None, &[], &[]));
    assert!(!is_max_select(&v_exp, ValueId(0), ValueId(99_999)));
    assert!(!is_max_select(&v_exp, ValueId(0), eo2[0]));
    assert!(v_exp.loops_feeding(eo2[0], 0).is_empty());
    assert!(v_exp.loop_of(eo2[0]).is_none());
    assert!(v_exp.loop_of(ValueId(99_999)).is_none());
}

#[test]
fn streaming_stats_and_welford_single_pass_parity() {
    let cases: &[&[f64]] = &[
        &[],
        &[4.25],
        &[-0.0, 0.0, -3.5, 7.25, 1.5, -9.0, 2.75],
        &[10.0, 10.0, 10.0, 10.0],
    ];
    for &xs in cases {
        let r = streaming_stats_reference(xs);
        let f = streaming_stats_fused(xs);
        assert_eq!(r.sum.to_bits(), f.sum.to_bits());
        assert_eq!(r.min.to_bits(), f.min.to_bits());
        assert_eq!(r.max.to_bits(), f.max.to_bits());
        assert_eq!(r.count, f.count);
        let w = welford_stats_fused(xs);
        assert_eq!(w.count, xs.len() as u64);
        if xs.is_empty() {
            assert_eq!((w.mean, w.m2, w.variance), (0.0, 0.0, 0.0));
        } else {
            let ref_mean = r.sum / (xs.len() as f64);
            let ref_var = xs
                .iter()
                .fold(0.0, |a, &x| a + (x - ref_mean) * (x - ref_mean))
                / (xs.len() as f64);
            assert!((w.mean - ref_mean).abs() <= 1e-12);
            assert!((w.variance - ref_var).abs() <= 1e-12);
        }
    }
}
