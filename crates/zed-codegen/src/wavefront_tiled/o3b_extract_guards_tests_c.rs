//! Targeted region-coverage guards for `wavefront_tiled.rs`, `extract.rs`, and `extract_body.rs`.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    ConstId, ConstVal, DdgEdgeRank, EdgeFact, ElseArm, IdSpan, ModuleBuilder, ModuleRcPlan, NodeId,
    NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ThetaKeyOnlySplit, ThetaLoopKind,
    ThetaLoopPlan, ThetaStepCountSpec, ThetaWavefrontSpec, ValueDdgRank, ValueId, ValueOrigin,
    VersionRank, ZirType,
};

use crate::analyze_module_opts;
use crate::wavefront_tiled::detect_certified_wavefront_2d_thetas;
use crate::wavefront_tiled::extract::{
    const_bool, const_int, extract_wavefront_2d_families, has_no_conflicting_wavefront_plan,
    is_array_of_int, is_var_minus_one, is_var_plus_one, match_inner_j_loop, prim_node,
    unwrap_inner_theta_and_pre,
};
use crate::wavefront_tiled::extract_body::BodyLowerCtx;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(1), BytePos(2))
}

#[test]
fn wavefront_tiled_inner_body_hyperplane_rank_and_extract_predicates() {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("wf_pred"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp(),
        )
        .expect("fn");
    let (_, c1) = b
        .emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("c1");
    let (_, cm1) = b
        .emit_const(root, ConstVal::Int(Int::from(-1)), int_f.clone(), sp())
        .expect("cm1");
    let (_, cb) = b
        .emit_const(
            root,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )
        .expect("cb");
    let (_, add_m1_l) = b
        .emit_prim(root, PrimOp::Add, &[ps[0], cm1], int_f.clone(), sp())
        .expect("am1l");
    let (_, add_m1_r) = b
        .emit_prim(root, PrimOp::Add, &[cm1, ps[0]], int_f.clone(), sp())
        .expect("am1r");
    let (_, add_p1_r) = b
        .emit_prim(root, PrimOp::Add, &[c1, ps[0]], int_f.clone(), sp())
        .expect("ap1r");
    let (_, mul_v) = b
        .emit_prim(root, PrimOp::Mul, &[ps[0], c1], int_f.clone(), sp())
        .expect("mul");
    let (_, neg_v) = b
        .emit_prim(root, PrimOp::Neg, &[ps[0]], int_f.clone(), sp())
        .expect("neg");
    let (ib, ips) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
        .expect("ib");
    let (_, icf) = b
        .emit_const(
            ib,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )
        .expect("icf");
    b.set_region_results(ib, &[icf, ips[0]]).expect("ir");
    let (ob, ops) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
        .expect("ob");
    let (_, inner_outs) = b
        .emit_theta(ob, ib, &[ops[0]], std::slice::from_ref(&int_f), sp())
        .expect("it");
    let (_, ocf) = b
        .emit_const(
            ob,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )
        .expect("ocf");
    b.set_region_results(ob, &[ocf, inner_outs[0]]).expect("or");
    let (outer_nid, o_outs) = b
        .emit_theta(root, ob, &[ps[0]], std::slice::from_ref(&int_f), sp())
        .expect("ot");
    b.set_region_results(root, &[o_outs[0]]).expect("rr");
    let mut m = b.finish();

    // Cover `find_hyperplane_rank_for_theta` body-node scan (wavefront_tiled.rs:294-302).
    m.ddg_ranks.push(ValueDdgRank {
        value: inner_outs[0],
        version_rank: VersionRank::new(0, 1),
        edge_rank: DdgEdgeRank::Tier3Hyperplane { schedule_id: 7 },
        source: None,
    });
    let det = detect_certified_wavefront_2d_thetas(&m);
    assert_eq!(det.len(), 1);
    assert_eq!(det[0].schedule_id, 7);

    // Cover `is_var_minus_one`, `is_var_plus_one`, `is_array_of_int`, `const_int`/`const_bool`,
    // `prim_node`, and `has_no_conflicting_wavefront_plan` branches (including OOB node/const IDs).
    assert!(is_var_minus_one(&m, add_m1_l, ps[0]));
    assert!(is_var_minus_one(&m, add_m1_r, ps[0]));
    assert!(!is_var_minus_one(&m, mul_v, ps[0]));
    assert!(!is_var_minus_one(&m, neg_v, ps[0]));
    assert!(!is_var_minus_one(&m, ps[0], ps[0]));
    assert!(is_var_plus_one(&m, add_p1_r, ps[0]));
    assert!(!is_var_plus_one(&m, neg_v, ps[0]));
    assert!(!is_array_of_int(&m, ValueId(999)));
    assert_eq!(const_int(&m, ValueId(999)), None);
    assert_eq!(const_int(&m, cb), None);
    assert_eq!(const_bool(&m, ValueId(999)), None);
    assert_eq!(const_bool(&m, c1), None);
    assert!(prim_node(&m, ValueId(999)).is_none());
    assert!(has_no_conflicting_wavefront_plan(&m, NodeId(999)));
    let base_plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::RuntimeTested { min_steps: 0 },
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        sp(),
        &interner,
    );
    m.theta_plans.push(base_plan.with_wavefront(
        ThetaWavefrontSpec {
            normal: vec![2, 1],
            dependence_vectors: vec![vec![1, 0]],
        },
        &interner,
    ));
    assert!(!has_no_conflicting_wavefront_plan(&m, outer_nid));

    // OOB node & const IDs on `ValueOrigin::NodeOutput` hit `?` guards in extract.rs:70,73,83,96,198.
    let mut m_oob = m.clone();
    m_oob.values.get_mut(c1).unwrap().origin = ValueOrigin::NodeOutput {
        node: NodeId(999),
        index: 0,
    };
    assert_eq!(const_int(&m_oob, c1), None);
    assert_eq!(const_bool(&m_oob, c1), None);
    assert!(prim_node(&m_oob, c1).is_none());
    assert!(unwrap_inner_theta_and_pre(&m_oob, c1).is_none());
    let mut m_badc = m;
    if let ValueOrigin::NodeOutput { node, .. } = m_badc.values.get(c1).unwrap().origin {
        m_badc.nodes.get_mut(node).unwrap().kind = NodeKind::Const(ConstId(999));
    }
    assert_eq!(const_int(&m_badc, c1), None);
    assert_eq!(const_bool(&m_badc, c1), None);
}

#[test]
fn extract_body_else_handle_prim_and_gamma_guard_paths() {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            interner.intern("eb_guards"),
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone())],
            true,
            sp(),
        )
        .expect("fn");
    let (_, c1) = b
        .emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("c1");
    let (_, im1) = b
        .emit_prim(root, PrimOp::Sub, &[ps[0], c1], int_f.clone(), sp())
        .expect("im1");
    let (_, cb) = b
        .emit_const(
            root,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp(),
        )
        .expect("cb");
    let (body_r, bp) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec::new(arr_f), ParamSpec::new(int_f.clone())],
        )
        .expect("eb");
    let (_, aget) = b
        .emit_prim(
            body_r,
            PrimOp::ArrayGet,
            &[bp[0], bp[1]],
            int_f.clone(),
            sp(),
        )
        .expect("ag");
    b.set_region_results(body_r, &[aget]).expect("ebr");
    let (h_ok, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("hok");
    let (_, hz) = b
        .emit_const(h_ok, ConstVal::Int(Int::from(0)), int_f.clone(), sp())
        .expect("hz");
    b.set_region_results(h_ok, &[hz]).expect("hokr");
    let (h_nonconst, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("hnc");
    b.set_region_results(h_nonconst, &[ps[0]]).expect("hncr");
    let arm_ok = [ElseArm {
        atom: SymId(1),
        handler: h_ok,
    }];
    let (_, eh_arm_v) = b
        .emit_else_handle(
            root,
            body_r,
            &arm_ok,
            None,
            &[ps[1], im1],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("eh1");
    let (_, eh_both_v) = b
        .emit_else_handle(
            root,
            body_r,
            &arm_ok,
            Some(h_ok),
            &[ps[1], im1],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("eh2");
    let (_, eh_none_v) = b
        .emit_else_handle(
            root,
            body_r,
            &[],
            None,
            &[ps[1], im1],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("eh3");
    let (_, eh_nc_v) = b
        .emit_else_handle(
            root,
            body_r,
            &[],
            Some(h_nonconst),
            &[ps[1], im1],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("eh4");
    let (neg_nid, neg_v) = b
        .emit_prim(root, PrimOp::Neg, &[ps[0]], int_f.clone(), sp())
        .expect("neg");
    let (add_nid, add_v) = b
        .emit_prim(root, PrimOp::Add, &[ps[0], c1], int_f.clone(), sp())
        .expect("add");
    let (g_empty, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ge");
    let (g_one, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    b.set_region_results(g_one, &[c1]).expect("g1r");
    let (_, g_bad_v) = b
        .emit_gamma(
            root,
            cb,
            &[ps[0]],
            &[g_empty, g_empty],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gb");
    let (_, g_bad_t) = b
        .emit_gamma(
            root,
            cb,
            &[ps[0]],
            &[g_one, g_empty],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gbt");
    let (g_bad_p_nid, g_bad_p) = b
        .emit_gamma(
            root,
            cb,
            &[ps[0]],
            &[g_one, g_one],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gbp");
    b.set_region_results(root, &[eh_arm_v[0]]).expect("rr");
    let mut m = b.finish();
    {
        let opt = analyze_module_opts(&m, &ModuleRcPlan::default(), false);
        let mut obody_regs = FastHashSet::default();
        obody_regs.insert(root);
        obody_regs.insert(body_r);
        let mut extras = Vec::new();
        let mut ctx = BodyLowerCtx {
            zir: &m,
            opt: &opt,
            obody_regs: &obody_regs,
            aliases: &FastHashMap::default(),
            i_val: ps[0],
            j_val: None,
            prev_row: None,
            cur_row: None,
            base_params: 1,
            a_seq: None,
            b_seq: None,
            extra_vals: &mut extras,
            insts: Vec::new(),
            memo: FastHashMap::default(),
            unboxed_all: true,
            has_non_additive_dp_op: false,
            dp_tainted: Vec::new(),
        };
        let env = FastHashMap::default();
        assert!(ctx.lower_val(eh_both_v[0], &env).is_none());
        assert!(ctx.lower_val(eh_none_v[0], &env).is_none());
        assert!(ctx.lower_val(eh_nc_v[0], &env).is_none());
        assert!(ctx.lower_val(g_bad_v[0], &env).is_none());
        assert!(ctx.lower_val(g_bad_t[0], &env).is_none());
        assert!(ctx.lower_val(g_bad_p[0], &env).is_none());
        assert!(ctx.lower_val(ValueId(999), &env).is_none());
        assert!(ctx.lower_val(eh_arm_v[0], &env).is_none());
        // Now put `root` in a separate inner region so `eh_arm_v` is inside `obody_regs` while `ps[1]` is outer-invariant.
        assert!(unwrap_inner_theta_and_pre(&m, ValueId(999)).is_none());
        assert!(match_inner_j_loop(&m, ValueId(999)).is_none());
    }
    m.nodes.get_mut(neg_nid).unwrap().inputs = IdSpan::EMPTY;
    m.nodes.get_mut(add_nid).unwrap().inputs = IdSpan::EMPTY;
    m.nodes.get_mut(g_bad_p_nid).unwrap().kind = NodeKind::Gamma {
        branches: IdSpan::new(999, 2),
    };
    assert!(unwrap_inner_theta_and_pre(&m, g_bad_p[0]).is_none());
    let mut m_r999 = m.clone();
    m_r999.region_pool.push(RegionId(999));
    let rs = (m_r999.region_pool.len() - 1) as u32;
    m_r999.nodes.get_mut(g_bad_p_nid).unwrap().kind = NodeKind::Gamma {
        branches: IdSpan::new(rs, 1),
    };
    let opt2 = analyze_module_opts(&m, &ModuleRcPlan::default(), false);
    let mut obody_regs = FastHashSet::default();
    obody_regs.insert(root);
    let mut extras = Vec::new();
    let mut ctx2 = BodyLowerCtx {
        zir: &m,
        opt: &opt2,
        obody_regs: &obody_regs,
        aliases: &FastHashMap::default(),
        i_val: ps[0],
        j_val: None,
        prev_row: None,
        cur_row: None,
        base_params: 1,
        a_seq: None,
        b_seq: None,
        extra_vals: &mut extras,
        insts: Vec::new(),
        memo: FastHashMap::default(),
        unboxed_all: true,
        has_non_additive_dp_op: false,
        dp_tainted: Vec::new(),
    };
    let env = FastHashMap::default();
    assert!(ctx2.lower_val(neg_v, &env).is_none());
    assert!(ctx2.lower_val(add_v, &env).is_none());
    assert!(ctx2.lower_val(g_bad_p[0], &env).is_none());
    assert!(extract_wavefront_2d_families(&m_r999, &opt2).is_empty());
}

fn wf_plan(s: Span, wf: Option<(Vec<i64>, Vec<Vec<i64>>)>, intr: &Interner) -> ThetaLoopPlan {
    let base = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::RuntimeTested { min_steps: 0 },
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        s,
        intr,
    );
    match wf {
        Some((normal, dependence_vectors)) => base.with_wavefront(
            ThetaWavefrontSpec {
                normal,
                dependence_vectors,
            },
            intr,
        ),
        None => base,
    }
}

#[test]
fn wavefront_tiled_find_rank_and_theta_plan_guards() {
    let mut intr = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (_, root, ps) = b
        .begin_function(
            intr.intern("wf_plan"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp(),
        )
        .expect("fn");
    let (ib, ips) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
        .expect("ib");
    let (_, cf1) = b
        .emit_const(ib, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("cf1");
    b.set_region_results(ib, &[cf1, ips[0]]).expect("ir");
    let (ob, ops) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
        .expect("ob");
    let (_, io) = b
        .emit_theta(ob, ib, &[ops[0]], std::slice::from_ref(&int_f), sp())
        .expect("it");
    let (_, cf2) = b
        .emit_const(ob, ConstVal::Bool(false), bool_f, sp())
        .expect("cf2");
    b.set_region_results(ob, &[cf2, io[0]]).expect("or");
    let (outer_nid, oo) = b
        .emit_theta(root, ob, &[ps[0]], std::slice::from_ref(&int_f), sp())
        .expect("ot");
    b.set_region_results(root, &[oo[0]]).expect("rr");
    let mut m = b.finish();

    let empty_hyp = FastHashMap::default();
    assert!(
        super::find_hyperplane_rank_for_theta(&m, outer_nid, RegionId(999), &empty_hyp).is_none()
    );
    assert!(super::find_hyperplane_rank_for_theta(&m, outer_nid, ob, &empty_hyp).is_none());
    assert!(super::find_theta_plan_wavefront(&m, NodeId(999)).is_none());

    let other_sp = Span::new(FileId(9), BytePos(0), BytePos(1));
    m.theta_plans.push(wf_plan(other_sp, None, &intr));
    m.theta_plans.push(wf_plan(sp(), None, &intr));
    m.theta_plans
        .push(wf_plan(sp(), Some((vec![2, 1], vec![vec![1, 0]])), &intr));
    m.theta_plans
        .push(wf_plan(sp(), Some((vec![1, 1], vec![])), &intr));
    m.theta_plans
        .push(wf_plan(sp(), Some((vec![1, 1], vec![vec![2, 0]])), &intr));
    assert!(detect_certified_wavefront_2d_thetas(&m).is_empty());

    let deps = vec![vec![1, 0], vec![0, 1], vec![1, 1]];
    m.theta_plans
        .push(wf_plan(sp(), Some((vec![1, 1], deps)), &intr));
    let det = detect_certified_wavefront_2d_thetas(&m);
    assert_eq!(det.len(), 1);
    assert_eq!(det[0].theta_plan_index, Some(5));
    m.nodes.get_mut(outer_nid).unwrap().outputs = IdSpan::EMPTY;
    assert!(super::find_theta_plan_wavefront(&m, outer_nid).is_none());
}
