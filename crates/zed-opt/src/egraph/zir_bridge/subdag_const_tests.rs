//! Unit tests for constant-folded shift/divisor RHS propagation in `zir_bridge`.

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::egraph_verify::{VerifyPolicy, verify_egraph_cert};
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType};

use super::super::lower::eval_const_int_prim;
use super::super::{
    ZirConvergeConfig, converge_zir_func, lower_pure_subdag_to_egraph,
    splice_extracted_subdags_into_module,
};
use super::*;
use crate::egraph::core::EGraph;
use crate::egraph::extract::{DefaultCostModel, ExtractConfig, extract_acyclic};
use crate::egraph::rules::standard_algebraic_rules;
use crate::egraph::scheduler::{BackoffScheduler, SchedulerConfig};

#[test]
fn eval_const_int_prim_and_rotl32_subdag_fold_verify_proved() {
    let mut ci = FastHashMap::default();
    ci.insert(ValueId(0), Int::from(-7i64));
    ci.insert(ValueId(1), Int::from(16i64));
    ci.insert(ValueId(2), Int::from(32i64));
    assert_eq!(
        eval_const_int_prim(PrimOp::Neg, &[ValueId(0)], &ci),
        Some(Int::from(7i64))
    );
    assert_eq!(
        eval_const_int_prim(PrimOp::Abs, &[ValueId(0)], &ci),
        Some(Int::from(7i64))
    );
    assert_eq!(
        eval_const_int_prim(PrimOp::Add, &[ValueId(1), ValueId(2)], &ci),
        Some(Int::from(48i64))
    );
    assert_eq!(
        eval_const_int_prim(PrimOp::Sub, &[ValueId(2), ValueId(1)], &ci),
        Some(Int::from(16i64))
    );
    assert_eq!(
        eval_const_int_prim(PrimOp::Mul, &[ValueId(1), ValueId(2)], &ci),
        Some(Int::from(512i64))
    );
    assert_eq!(
        eval_const_int_prim(PrimOp::BitXor, &[ValueId(1), ValueId(2)], &ci),
        None
    );

    let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
    let (sp, i_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let (fid, r, ps) = b
        .begin_function(
            interner.intern("rotl32_16"),
            &[ParamSpec::new(i_f.clone())],
            true,
            sp,
        )
        .unwrap();
    let v = ps[0];
    let (_, c10) = b
        .emit_const(r, ConstVal::Int(Int::from(10i64)), i_f.clone(), sp)
        .unwrap();
    let (_, c6) = b
        .emit_const(r, ConstVal::Int(Int::from(6i64)), i_f.clone(), sp)
        .unwrap();
    let (_, c32) = b
        .emit_const(r, ConstVal::Int(Int::from(32i64)), i_f.clone(), sp)
        .unwrap();
    let (_, c16) = b
        .emit_const(r, ConstVal::Int(Int::from(16i64)), i_f.clone(), sp)
        .unwrap();
    let (_, cm) = b
        .emit_const(
            r,
            ConstVal::Int(Int::from(0xFFFF_FFFF_i64)),
            i_f.clone(),
            sp,
        )
        .unwrap();
    let (_, s_add) = b
        .emit_prim(r, PrimOp::Add, &[c10, c6], i_f.clone(), sp)
        .unwrap();
    let (_, s_sub) = b
        .emit_prim(r, PrimOp::Sub, &[c32, c16], i_f.clone(), sp)
        .unwrap();
    let (_, shl_v) = b
        .emit_prim(r, PrimOp::Shl, &[v, s_add], i_f.clone(), sp)
        .unwrap();
    let (_, lo) = b
        .emit_prim(r, PrimOp::BitAnd, &[shl_v, cm], i_f.clone(), sp)
        .unwrap();
    let (_, m1) = b
        .emit_prim(r, PrimOp::BitAnd, &[v, cm], i_f.clone(), sp)
        .unwrap();
    let (_, m2) = b
        .emit_prim(r, PrimOp::BitAnd, &[m1, cm], i_f.clone(), sp)
        .unwrap();
    let (_, hi) = b
        .emit_prim(r, PrimOp::Shr, &[m2, s_sub], i_f.clone(), sp)
        .unwrap();
    let (_, res) = b.emit_prim(r, PrimOp::BitOr, &[lo, hi], i_f, sp).unwrap();
    b.set_region_results(r, &[res]).unwrap();
    b.set_entry(fid);
    let mut module = b.finish();
    module.cryptosafe_funcs.push(fid);

    let cfg = ZirConvergeConfig {
        secret_params: vec![0],
        ..ZirConvergeConfig::default()
    };
    let conv = converge_zir_func(&module, fid, &cfg, &interner).expect("converge rotl32");
    assert!(conv.saturation.total_merges >= 3);
    let vrep = verify_egraph_cert(&conv.cert, &VerifyPolicy::strict_default()).expect("verify");
    assert_eq!(vrep.grade, zed_verify::Grade::Proved);

    let subdags = extract_pure_subdags_in_region(&module, r, SubdagConfig::default());
    assert_eq!(subdags.len(), 1);
    let sd = &subdags[0];
    let mut eg = EGraph::new();
    let root = lower_pure_subdag_to_egraph(&module, sd, &mut eg, true).unwrap();
    let _ = eg.rebuild().unwrap();
    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default()).unwrap();
    let _ = sched.saturate(&mut eg, &rules).unwrap();
    let ext = extract_acyclic(
        &eg,
        root,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )
    .unwrap();
    let spliced = splice_extracted_subdags_into_module(
        &module,
        &[SubdagReplacement {
            region: sd.region,
            root_node: sd.root_node,
            root_value: sd.root_value,
            root_type: sd.root_type.clone(),
            var_values: sd.var_values.clone(),
            var_types: sd.var_types.clone(),
            extracted: &ext,
            span: sp,
        }],
        &interner,
    )
    .expect("splice");
    assert_eq!(spliced.cryptosafe_funcs, vec![fid]);
}

#[test]
fn emit_facts_interval_propagation_and_preserve_root_domain() {
    use super::super::emit_facts::{const_edge_fact, preserve_root_domain, prim_edge_fact};
    use zed_zir::{DomainSummary, IntInterval};

    let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let iv = |lo: i64, hi: i64| {
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            IntInterval::closed(Int::from(lo), Int::from(hi)),
        ))
    };
    let (fid, r, ps) = b
        .begin_function(
            interner.intern("ef_cov"),
            &[
                ParamSpec::new(iv(0, 255)),
                ParamSpec::new(iv(0, 15)),
                ParamSpec::new(iv(0, 0)),
                ParamSpec::new(iv(0, i64::MAX)),
                ParamSpec::new(iv(-5, 5)),
                ParamSpec::new(iv(1, 2)),
                ParamSpec::new(iv(0, 63)),
                ParamSpec::new(iv(i64::MIN, i64::MIN)),
                ParamSpec::new(i_f.clone()),
                ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(
                    DomainSummary::from_interval(IntInterval::at_least(Int::from(0i64))),
                )),
            ],
            true,
            sp,
        )
        .unwrap();
    let (_, c0) = b
        .emit_const(r, ConstVal::Int(Int::from(7i64)), i_f.clone(), sp)
        .unwrap();
    b.set_region_results(r, &[c0]).unwrap();
    b.set_entry(fid);
    let mut m = b.finish();

    let has = |op, a: &[ValueId]| prim_edge_fact(&m, op, a, ZirType::Int).domain.is_some();
    assert!(
        const_edge_fact(&ConstVal::Int(Int::from(9i64)), ZirType::Int)
            .domain
            .is_some()
    );
    assert!(
        const_edge_fact(&ConstVal::Bool(true), ZirType::Bool)
            .domain
            .is_none()
    );
    assert!(
        prim_edge_fact(&m, PrimOp::Eq, &[ps[0], ps[1]], ZirType::Bool)
            .domain
            .is_none()
    );
    // BitAnd: both bounded, one bounded, neither bounded
    assert!(has(PrimOp::BitAnd, &[ps[0], ps[1]]));
    assert!(has(PrimOp::BitAnd, &[ps[0], ps[8]]));
    assert!(!has(PrimOp::BitAnd, &[ps[8], ps[8]]));
    // BitOr / BitXor: zero, normal, 63-bit i64::MAX, unbounded / half-bounded
    assert!(has(PrimOp::BitOr, &[ps[2], ps[2]]));
    assert!(has(PrimOp::BitOr, &[ps[0], ps[1]]));
    assert!(has(PrimOp::BitXor, &[ps[3], ps[1]]));
    assert!(!has(PrimOp::BitOr, &[ps[0], ps[8]]));
    assert!(!has(PrimOp::BitOr, &[ps[0], ps[9]]));
    // Shl: valid, negative/oob shift, overflow, unbounded
    assert!(has(PrimOp::Shl, &[ps[0], ps[5]]));
    assert!(!has(PrimOp::Shl, &[ps[4], ps[5]]));
    assert!(!has(PrimOp::Shl, &[ps[0], ps[6]]));
    assert!(!has(PrimOp::Shl, &[ps[3], ps[5]]));
    assert!(!has(PrimOp::Shl, &[ps[8], ps[5]]));
    // Shr: valid, negative/oob shift, unbounded
    assert!(has(PrimOp::Shr, &[ps[0], ps[5]]));
    assert!(!has(PrimOp::Shr, &[ps[4], ps[5]]));
    assert!(!has(PrimOp::Shr, &[ps[0], ps[6]]));
    assert!(!has(PrimOp::Shr, &[ps[8], ps[5]]));
    // Add / Sub / Neg / Mul: valid, overflow, unbounded
    assert!(has(PrimOp::Add, &[ps[0], ps[1]]));
    assert!(!has(PrimOp::Add, &[ps[3], ps[5]]));
    assert!(!has(PrimOp::Add, &[ps[8], ps[1]]));
    assert!(has(PrimOp::Sub, &[ps[0], ps[1]]));
    assert!(!has(PrimOp::Sub, &[ps[7], ps[5]]));
    assert!(!has(PrimOp::Sub, &[ps[8], ps[1]]));
    assert!(has(PrimOp::Neg, &[ps[4]]));
    assert!(!has(PrimOp::Neg, &[ps[7]]));
    assert!(!has(PrimOp::Neg, &[ps[8]]));
    assert!(!has(PrimOp::Mul, &[ps[0], ps[1]]));
    // preserve_root_domain: same vid, missing vid, valid copy
    preserve_root_domain(&mut m, ps[0], ps[0]);
    preserve_root_domain(&mut m, ValueId(9999), ps[8]);
    preserve_root_domain(&mut m, ps[0], ps[8]);
    assert_eq!(
        m.edge_fact(ps[8]).and_then(|f| f.domain.as_ref()),
        m.edge_fact(ps[0]).and_then(|f| f.domain.as_ref())
    );
    let _ = b_f;
}

#[test]
fn subdag_splice_dce_preserves_nested_gamma_theta_else_handle_live_values() {
    use zed_zir::{ElseArm, RegionKind};

    let (mut interner, mut b) = (Interner::new(), ModuleBuilder::new());
    let (sp, i_f, b_f) = (
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let tag = interner.intern("err");
    let (fid, r, ps) = b
        .begin_function(
            interner.intern("nested_dce"),
            &[ParamSpec::new(i_f.clone()), ParamSpec::new(b_f.clone())],
            true,
            sp,
        )
        .unwrap();
    let (x, flag) = (ps[0], ps[1]);
    let (_, cm) = b
        .emit_const(r, ConstVal::Int(Int::from(255i64)), i_f.clone(), sp)
        .unwrap();
    let (_, m1) = b
        .emit_prim(r, PrimOp::BitAnd, &[x, cm], i_f.clone(), sp)
        .unwrap();
    let (_, m2) = b
        .emit_prim(r, PrimOp::BitAnd, &[m1, cm], i_f.clone(), sp)
        .unwrap();
    // Gamma referencing m2
    let (g0, g0p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])
        .unwrap();
    b.set_region_results(g0, &[g0p[0]]).unwrap();
    let (g1, g1p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f.clone())])
        .unwrap();
    let (_, c1) = b
        .emit_const(g1, ConstVal::Int(Int::from(1i64)), i_f.clone(), sp)
        .unwrap();
    let (_, g1a) = b
        .emit_prim(g1, PrimOp::Add, &[g1p[0], c1], i_f.clone(), sp)
        .unwrap();
    b.set_region_results(g1, &[g1a]).unwrap();
    let (_, g_out) = b
        .emit_gamma(r, flag, &[m2], &[g0, g1], std::slice::from_ref(&i_f), sp)
        .unwrap();
    // Theta referencing g_out[0]
    let (tb, tp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(i_f.clone())])
        .unwrap();
    let (_, bf) = b
        .emit_const(tb, ConstVal::Bool(false), b_f.clone(), sp)
        .unwrap();
    b.set_region_results(tb, &[bf, tp[0]]).unwrap();
    let (_, t_out) = b
        .emit_theta(r, tb, &[g_out[0]], std::slice::from_ref(&i_f), sp)
        .unwrap();
    // ElseHandle with arm + default_arm referencing t_out[0]
    let (eb, ep) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(i_f.clone())])
        .unwrap();
    b.set_region_results(eb, &[ep[0]]).unwrap();
    let u_f = EdgeFact::typed(ZirType::Unknown);
    let (eh, ehp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(u_f.clone()), ParamSpec::new(i_f.clone())],
        )
        .unwrap();
    b.set_region_results(eh, &[ehp[1]]).unwrap();
    let (ed, edp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(u_f), ParamSpec::new(i_f.clone())],
        )
        .unwrap();
    b.set_region_results(ed, &[edp[1]]).unwrap();
    let (_, eh_out) = b
        .emit_else_handle(
            r,
            eb,
            &[ElseArm {
                atom: tag,
                handler: eh,
            }],
            Some(ed),
            &[t_out[0]],
            std::slice::from_ref(&i_f),
            sp,
        )
        .unwrap();
    b.set_region_results(r, &[eh_out[0]]).unwrap();
    b.set_entry(fid);
    let module = b.finish();

    let subdags = extract_pure_subdags_in_region(&module, r, SubdagConfig::default());
    assert_eq!(subdags.len(), 1);
    let sd = &subdags[0];
    let mut eg = EGraph::new();
    let root = lower_pure_subdag_to_egraph(&module, sd, &mut eg, false).unwrap();
    let _ = eg.rebuild().unwrap();
    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default()).unwrap();
    let _ = sched.saturate(&mut eg, &rules).unwrap();
    let ext = extract_acyclic(
        &eg,
        root,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )
    .unwrap();
    let spliced = splice_extracted_subdags_into_module(
        &module,
        &[SubdagReplacement {
            region: sd.region,
            root_node: sd.root_node,
            root_value: sd.root_value,
            root_type: sd.root_type.clone(),
            var_values: sd.var_values.clone(),
            var_types: sd.var_types.clone(),
            extracted: &ext,
            span: sp,
        }],
        &interner,
    )
    .expect("splice nested dce");
    assert!(zed_zir::validate_module(&spliced).is_ok());
    let mut veg = EGraph::new();
    let vr = veg.add(crate::egraph::ENode::Var(0)).unwrap();
    let var_ext = extract_acyclic(
        &veg,
        vr,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )
    .unwrap();
    let var_spliced = splice_extracted_subdags_into_module(
        &module,
        &[SubdagReplacement {
            region: sd.region,
            root_node: sd.root_node,
            root_value: sd.root_value,
            root_type: sd.root_type.clone(),
            var_values: sd.var_values.clone(),
            var_types: sd.var_types.clone(),
            extracted: &var_ext,
            span: sp,
        }],
        &interner,
    )
    .expect("var splice");
    assert!(zed_zir::validate_module(&var_spliced).is_ok());
    let noop = splice_extracted_subdags_into_module(&module, &[], &interner).expect("noop");
    assert_eq!(noop.nodes.len(), module.nodes.len());
    // Exercise missing-node guard and shared-operand same-op use counting in subdag_lower.
    let mut bad_sd = sd.clone();
    bad_sd.node_ids = vec![zed_zir::NodeId(9999)];
    assert!(lower_pure_subdag_to_egraph(&module, &bad_sd, &mut EGraph::new(), false).is_err());
    let gamma_nid = module
        .regions
        .get(r)
        .unwrap()
        .nodes
        .iter()
        .copied()
        .find(|&n| {
            matches!(
                module.nodes.get(n).map(|x| &x.kind),
                Some(zed_zir::NodeKind::Gamma { .. })
            )
        })
        .unwrap();
    let mut bad_kind = sd.clone();
    bad_kind.node_ids = vec![gamma_nid];
    assert!(lower_pure_subdag_to_egraph(&module, &bad_kind, &mut EGraph::new(), false).is_err());
    let mut bad_root = sd.clone();
    bad_root.root_value = ValueId(9999);
    assert!(lower_pure_subdag_to_egraph(&module, &bad_root, &mut EGraph::new(), false).is_err());
    let (mut bi, mut bb) = (Interner::new(), ModuleBuilder::new());
    let (bfid, br, bps) = bb
        .begin_function(
            bi.intern("dup_add"),
            &[ParamSpec::new(i_f.clone())],
            true,
            sp,
        )
        .unwrap();
    let (_, d1) = bb
        .emit_prim(br, PrimOp::Add, &[bps[0], bps[0]], i_f.clone(), sp)
        .unwrap();
    let (_, d2) = bb
        .emit_prim(br, PrimOp::Add, &[bps[0], d1], i_f, sp)
        .unwrap();
    bb.set_region_results(br, &[d2]).unwrap();
    bb.set_entry(bfid);
    let dm = bb.finish();
    let dsds = extract_pure_subdags_in_region(
        &dm,
        br,
        SubdagConfig {
            min_prim_ops: 2,
            ..SubdagConfig::default()
        },
    );
    assert!(lower_pure_subdag_to_egraph(&dm, &dsds[0], &mut EGraph::new(), false).is_ok());
}
