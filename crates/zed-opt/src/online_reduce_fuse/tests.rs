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
    is_max_select, levels, plan_reduce_fusion,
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
}
