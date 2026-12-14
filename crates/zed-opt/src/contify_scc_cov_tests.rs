//! Targeted unit tests closing >= 95% R/F/L coverage across `contify_scc_{slots,clone,lower}.rs`
//! and `wave_o8_util.rs`.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::{CanonF32, Int};
use zed_span::Span;
use zed_verify::ContifySccKind;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval,
    ModuleBuilder, NodeId, ParBoolOp, ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ValueId,
    ZirType,
};

use crate::contify_scc_analyze::{FuncTailInfo, SccPlan};
use crate::contify_scc_clone::{
    clone_node_normal, clone_region_normal, direct_child_regions, emit_sentinel, sanitize_fact,
};
use crate::contify_scc_lower::{inline_straight_line_body, lower_contify_sccs};
use crate::contify_scc_slots::{
    build_shared_slots, clean_slot_fact, detect_deterministic_chain, unify_result_facts,
};
use crate::wave_o8_util::compute_region_preorder_and_crypto;

fn sp() -> Span {
    Span::synthetic()
}

fn info(has_gamma: bool, has_base: bool, tail: Vec<FuncId>) -> FuncTailInfo {
    FuncTailInfo {
        has_tail_gamma: has_gamma,
        has_base_return: has_base,
        tail_callees: tail,
        all_direct_callees: Vec::new(),
        has_unsupported_node: false,
        node_count: 1,
    }
}

#[test]
fn contify_scc_slots_covers_chain_guards_finite_set_and_interval_hull() {
    let (f0, f1, f2) = (FuncId(0), FuncId(1), FuncId(2));
    let members = [f0, f1, f2];
    let mset: FastHashSet<FuncId> = members.iter().copied().collect();

    let no_base = vec![
        info(true, false, vec![f1]),
        info(false, false, vec![f2]),
        info(false, false, vec![f0]),
    ];
    assert!(detect_deterministic_chain(&no_base, &members, &mset).is_none());

    let two_links = vec![
        info(true, true, vec![f0, f1, f2]),
        info(false, false, vec![f2]),
        info(false, false, vec![f0]),
    ];
    assert!(detect_deterministic_chain(&two_links, &members, &mset).is_none());

    let subcycle = vec![
        info(true, true, vec![f0, f1, f1]),
        info(false, false, vec![f2]),
        info(false, false, vec![f1]),
    ];
    assert!(detect_deterministic_chain(&subcycle, &members, &mset).is_none());

    let all_links = vec![info(false, false, vec![f1]), info(false, false, vec![f0])];
    let m2 = [f0, f1];
    let mset2: FastHashSet<FuncId> = m2.iter().copied().collect();
    assert!(detect_deterministic_chain(&all_links, &m2, &mset2).is_none());

    let self_only = vec![info(true, true, vec![f0]), info(false, false, vec![f0])];
    assert!(detect_deterministic_chain(&self_only, &m2, &mset2).is_none());

    assert_eq!(clean_slot_fact(None).ty, ZirType::Unknown);
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let dom_fs = DomainSummary {
        finite_set: Some(vec![Int::from(2), Int::from(5)]),
        ..DomainSummary::default()
    };
    let dom_iv = DomainSummary::from_interval(IntInterval::closed(Int::from(10), Int::from(20)));
    let f_fs = EdgeFact::typed(ZirType::Int).with_domain(dom_fs);
    let f_iv = EdgeFact::typed(ZirType::Int).with_domain(dom_iv);
    let f_empty_dom = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::default());
    let (fa, ra, pas) = b
        .begin_function(
            it.intern("fa"),
            &[ParamSpec::new(f_fs), ParamSpec::new(f_empty_dom)],
            true,
            sp(),
        )
        .expect("fa");
    b.set_region_results(ra, &[pas[0]]).expect("res");
    let (fb, rb, _pbs) = b
        .begin_function(it.intern("fb"), &[ParamSpec::new(f_iv)], true, sp())
        .expect("fb");
    let (_, arr_v) = b
        .emit_prim(
            rb,
            PrimOp::ArrayMake,
            &[],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            sp(),
        )
        .expect("arr");
    b.set_region_results(rb, &[arr_v]).expect("res");
    let zir = b.finish();
    let (slots, _) = build_shared_slots(&zir, &[fa, fb]).expect("slots");
    let iv = slots[0]
        .domain
        .as_ref()
        .and_then(|d| d.interval.as_ref())
        .expect("hull");
    assert_eq!(iv.lo.as_ref().and_then(Int::to_i64), Some(2));
    assert_eq!(iv.hi.as_ref().and_then(Int::to_i64), Some(20));
    assert!(unify_result_facts(&zir, &[fa, fb], 1).is_none());
    let empty_mod = ModuleBuilder::new().finish();
    assert!(unify_result_facts(&empty_mod, &[FuncId(99)], 1).is_none());
    assert!(build_shared_slots(&empty_mod, &[FuncId(99)]).is_none());
}

#[test]
fn contify_scc_clone_and_lower_cover_all_node_kinds_sentinels_and_errors() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let atom_s = it.intern("err");

    let (fid, rid, ps) = b
        .begin_function(
            it.intern("src"),
            &[
                ParamSpec {
                    name: Some(it.intern("x")),
                    fact: int_f.clone(),
                },
                ParamSpec::new(bool_f.clone()),
            ],
            true,
            sp(),
        )
        .expect("fn");
    let (n_lp, v_lp) = b.emit_load_param(rid, 0, int_f.clone(), sp()).expect("lp");
    let (n_pr, v_pr) = b
        .emit_prim(rid, PrimOp::Add, &[v_lp, v_lp], int_f.clone(), sp())
        .expect("pr");
    let (n_ap, _) = b
        .emit_apply(
            rid,
            ApplyTarget::Direct(fid),
            &[v_pr, ps[1]],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("ap");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    let (_, c0) = b
        .emit_const(g0, ConstVal::Int(Int::from(0)), int_f.clone(), sp())
        .expect("c0");
    b.set_region_results(g0, &[c0]).expect("r0");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    let (_, c1) = b
        .emit_const(g1, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("c1");
    b.set_region_results(g1, &[c1]).expect("r1");
    let (n_gm, _) = b
        .emit_gamma(
            rid,
            ps[1],
            &[],
            &[g0, g1],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gm");
    let (tb, tps) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
        .expect("tb");
    let (_, cf) = b
        .emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("cf");
    b.set_region_results(tb, &[cf, tps[0]]).expect("tres");
    let (n_th, _) = b
        .emit_theta(rid, tb, &[v_lp], std::slice::from_ref(&int_f), sp())
        .expect("th");
    let (lb, lps) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])
        .expect("lb");
    b.set_region_results(lb, &[lps[0]]).expect("lres");
    let (n_lam, _) = b
        .emit_lambda(rid, lb, 1, 1, &[], EdgeFact::unknown(), sp())
        .expect("lam");
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, ev) = b
        .emit_const(eb, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("ev");
    b.set_region_results(eb, &[ev]).expect("eres");
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("eh");
    let (_, ehv) = b
        .emit_const(eh, ConstVal::Int(Int::from(2)), int_f.clone(), sp())
        .expect("ehv");
    b.set_region_results(eh, &[ehv]).expect("ehres");
    let (ed, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("ed");
    let (_, edv) = b
        .emit_const(ed, ConstVal::Int(Int::from(3)), int_f.clone(), sp())
        .expect("edv");
    b.set_region_results(ed, &[edv]).expect("edres");
    let (n_eh, _) = b
        .emit_else_handle(
            rid,
            eb,
            &[ElseArm {
                atom: atom_s,
                handler: eh,
            }],
            Some(ed),
            &[],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("eh");
    let (n_pc, _) = b
        .emit_port_call(
            rid,
            it.intern("io"),
            PortOp::Read,
            &[],
            std::slice::from_ref(&unit_f),
            sp(),
        )
        .expect("pc");
    let (pb0, _) = b
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("pb0");
    let (_, pbv) = b
        .emit_const(pb0, ConstVal::Bool(true), bool_f.clone(), sp())
        .expect("pbv");
    b.set_region_results(pb0, &[pbv]).expect("pbres");
    let (pb1, _) = b
        .create_region(RegionKind::ParBoolBranch, &[])
        .expect("pb1");
    let (_, pbv1) = b
        .emit_const(pb1, ConstVal::Bool(false), bool_f.clone(), sp())
        .expect("pbv1");
    b.set_region_results(pb1, &[pbv1]).expect("pbres1");
    let (n_pb, _) = b
        .emit_par_bool(
            rid,
            ParBoolOp::And,
            true,
            &[],
            &[pb0, pb1],
            bool_f.clone(),
            sp(),
        )
        .expect("pb");
    let n_ret = b.emit_return(rid, &[v_lp], sp()).expect("ret");
    b.set_region_results(rid, &[v_lp]).expect("fres");
    let src_mod = b.finish();

    let (preorder, _) = compute_region_preorder_and_crypto(&src_mod);
    assert!(preorder.contains(&pb0));

    for nid in [n_th, n_lam, n_eh, n_pb, n_ret] {
        let kind = src_mod.nodes.get(nid).expect("node").kind;
        let _ = direct_child_regions(&src_mod, kind);
    }

    let mut reg_alias = EdgeFact::typed(ZirType::Int);
    reg_alias.alias = AliasClass::Region(RegionId(0));
    assert_eq!(sanitize_fact(Some(&reg_alias)).alias, AliasClass::Unknown);

    let mut dst = ModuleBuilder::new();
    let (_, dr, dps) = dst
        .begin_function(
            it.intern("dst"),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            true,
            sp(),
        )
        .expect("dst");
    let mut vmap = DenseMap::with_capacity(src_mod.values.len());
    vmap.insert(ps[0], dps[0]);
    vmap.insert(ps[1], dps[1]);
    for nid in [n_lp, n_pr, n_ap, n_gm, n_th, n_lam, n_eh, n_pc, n_pb, n_ret] {
        clone_node_normal(&src_mod, &mut dst, dr, nid, &mut vmap).expect("clone");
        assert!(clone_node_normal(&src_mod, &mut dst, RegionId(999), nid, &mut vmap).is_err());
    }
    for fact in [
        EdgeFact::typed(ZirType::Unit),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::F32),
        EdgeFact::typed(ZirType::F64),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Str),
    ] {
        let _ = emit_sentinel(&mut dst, dr, &fact, sp()).expect("sentinel");
    }
    assert!(emit_sentinel(&mut dst, RegionId(999), &int_f, sp()).is_err());
    let _ = CanonF32::new(0.0);
    let stub_outs =
        inline_straight_line_body(&src_mod, &mut dst, fid, dr, &[dps[0], dps[1]]).expect("stub");
    assert!(stub_outs.is_empty());

    // Error paths for clone_region_normal, clone_node_normal, inline_straight_line_body, lower_contify_sccs.
    let empty_mod = ModuleBuilder::new().finish();
    assert!(clone_region_normal(&empty_mod, &mut dst, RegionId(99), dr, &mut vmap).is_err());
    assert!(clone_node_normal(&empty_mod, &mut dst, dr, NodeId(99), &mut vmap).is_err());
    assert!(inline_straight_line_body(&empty_mod, &mut dst, FuncId(99), dr, &[]).is_err());
    assert!(
        inline_straight_line_body(&src_mod, &mut dst, fid, RegionId(999), &[ValueId(0)]).is_err()
    );
    let bad_plan = SccPlan {
        entry_func: FuncId(99),
        members: vec![FuncId(99)],
        kind: ContifySccKind::DeterministicChain,
        shared_slots: vec![int_f.clone()],
        param_slots: vec![vec![0]],
        result_facts: vec![int_f.clone()],
    };
    assert!(lower_contify_sccs(&src_mod, &[bad_plan]).is_err());
    let mut bad_body = src_mod.clone();
    bad_body.funcs.get_mut(fid).expect("f").body = RegionId(999);
    assert!(lower_contify_sccs(&bad_body, &[]).is_err());
    let mut bad_node = src_mod;
    bad_node
        .regions
        .get_mut(rid)
        .expect("r")
        .nodes
        .push(NodeId(9999));
    assert!(clone_region_normal(&bad_node, &mut dst, rid, dr, &mut vmap).is_err());
    assert!(lower_contify_sccs(&bad_node, &[]).is_err());
}

#[test]
fn contify_scc_clone_and_lower_multistate_and_error_paths() {
    use crate::contify_scc_clone::{emit_state_const, state_tag_fact, widened_exit_facts};
    let mut it = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let small_int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(1), Int::from(10)),
    ));

    // Cover member_count > 2 in state_tag_fact and emit_state_const, plus UnboxedScalar in
    // widened_exit_facts and emit_sentinel.
    let tag3 = state_tag_fact(3);
    assert_eq!(tag3.ty, ZirType::Int);
    let widened = widened_exit_facts(&[small_int_f.clone(), int_f.clone()]);
    assert_eq!(widened.len(), 2);

    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b
        .begin_function(
            it.intern("c0"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp(),
        )
        .expect("f0");
    let (_, v_lp) = b.emit_load_param(r0, 0, int_f.clone(), sp()).expect("lp");
    let _ = emit_state_const(&mut b, r0, 3, 2, sp()).expect("sc3");
    assert!(emit_state_const(&mut b, RegionId(999), 3, 0, sp()).is_err());
    let _ = emit_sentinel(&mut b, r0, &small_int_f, sp()).expect("sent_small");
    let (_, c_out) = b
        .emit_apply(
            r0,
            ApplyTarget::Direct(f0),
            &[v_lp],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("app");
    b.set_region_results(r0, &[c_out[0]]).expect("res0");

    let (f1, r1, p1) = b
        .begin_function(
            it.intern("c1"),
            &[ParamSpec::new(int_f.clone())],
            false,
            sp(),
        )
        .expect("f1");
    b.set_region_results(r1, &[p1[0]]).expect("res1");
    let m = b.finish();

    // StateMachine with bad entry_func -> hits declare_funcs_and_fused error.
    let bad_sm_entry = SccPlan {
        entry_func: FuncId(99),
        members: vec![FuncId(99), f1],
        kind: ContifySccKind::StateMachine,
        shared_slots: vec![int_f.clone()],
        param_slots: vec![vec![0], vec![0]],
        result_facts: vec![int_f.clone()],
    };
    assert!(lower_contify_sccs(&m, &[bad_sm_entry]).is_err());

    // StateMachine with valid entry_func but missing second member -> hits lower_state_machine_scc error.
    let bad_sm_mem = SccPlan {
        entry_func: f0,
        members: vec![f0, FuncId(99)],
        kind: ContifySccKind::StateMachine,
        shared_slots: vec![int_f.clone()],
        param_slots: vec![vec![0], vec![0]],
        result_facts: vec![int_f.clone()],
    };
    assert!(lower_contify_sccs(&m, &[bad_sm_mem]).is_err());

    // DeterministicChain with valid f0 and missing f1 -> hits lower_chain_scc member loop error.
    let bad_chain_m1 = SccPlan {
        entry_func: f0,
        members: vec![f0, FuncId(99)],
        kind: ContifySccKind::DeterministicChain,
        shared_slots: vec![int_f.clone()],
        param_slots: vec![vec![0], vec![0]],
        result_facts: vec![int_f.clone()],
    };
    assert!(lower_contify_sccs(&m, &[bad_chain_m1]).is_err());

    // inline_straight_line_body error paths: bad region & bad node.
    let mut dst = ModuleBuilder::new();
    let (_, dr, dp) = dst
        .begin_function(it.intern("d"), &[ParamSpec::new(int_f.clone())], true, sp())
        .expect("d");
    let _ = inline_straight_line_body(&m, &mut dst, f0, dr, &[dp[0]]).expect("ok_inline");
    let mut m_bad_reg = m.clone();
    m_bad_reg.funcs.get_mut(f0).expect("f0").body = RegionId(999);
    assert!(inline_straight_line_body(&m_bad_reg, &mut dst, f0, dr, &[dp[0]]).is_err());
    let mut m_bad_node = m.clone();
    m_bad_node
        .regions
        .get_mut(r0)
        .expect("r0")
        .nodes
        .push(NodeId(9999));
    assert!(inline_straight_line_body(&m_bad_node, &mut dst, f0, dr, &[dp[0]]).is_err());
    // Hits lower_region_tail? in lower_chain_scc (line 189).
    let chain_f0_bad = SccPlan {
        entry_func: f0,
        members: vec![f0],
        kind: ContifySccKind::DeterministicChain,
        shared_slots: vec![int_f.clone()],
        param_slots: vec![vec![0]],
        result_facts: vec![int_f.clone()],
    };
    assert!(lower_contify_sccs(&m_bad_node, &[chain_f0_bad]).is_err());
    // Hits inline_straight_line_body? in lower_chain_scc (line 200).
    let mut m_f1_bad = m;
    m_f1_bad
        .regions
        .get_mut(r1)
        .expect("r1")
        .nodes
        .push(NodeId(9999));
    let chain_f1_bad = SccPlan {
        entry_func: f0,
        members: vec![f0, f1],
        kind: ContifySccKind::DeterministicChain,
        shared_slots: vec![int_f.clone()],
        param_slots: vec![vec![0], vec![0]],
        result_facts: vec![int_f.clone()],
    };
    assert!(lower_contify_sccs(&m_f1_bad, &[chain_f1_bad]).is_err());
    // Hits LoadParam miss branch (line 241) in inline_straight_line_body.
    let mut b_lp = ModuleBuilder::new();
    let (flp, rlp, _) = b_lp
        .begin_function(it.intern("lp_miss"), &[], false, sp())
        .expect("flp");
    let (_, _) = b_lp
        .emit_load_param(rlp, 9, int_f.clone(), sp())
        .expect("lp9");
    let ml = b_lp.finish();
    let _ = inline_straight_line_body(&ml, &mut dst, flp, dr, &[]).expect("lp_miss_ok");
    let _ = p0;
}
