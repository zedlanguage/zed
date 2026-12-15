//! Surgical branch-closure unit tests for [`super::hoist_emit`],
//! [`super::lower`], and [`super::hoist_range`] ownership (`Wave O24`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, IdSpan, NodeId, NodeKind, PortOp, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType, validate_module,
};

use super::analyze::analyze_module_funcs;
use super::clone::{collect_subtree_regions, compute_subtree_uses, push_value_slice};
use super::hoist::{
    ArrayPushProducer, CountedStreamConsumer, GuardedOuter, RegionSlicePlan,
    hoist_stream_producers_in_tree, match_array_push_producer,
};
use super::hoist_consumer::match_counted_stream_consumer;
use super::hoist_emit::rewrite_producer_with_consumers;
use super::hoist_range::collect_exclusive_consumers;
use super::lower::{
    build_inlined_candidate, count_collection_producers, inline_target_calls_in_region,
    try_commit_hoisted_cluster,
};
use super::simplify::set_node_input_at;
use super::sites::FusionCluster;
use super::tests::{
    TestRes, add_fold_consumer_fn, add_map_or_filter_fn, c_int, call1, f_arr, f_bool, f_int, pspec,
    sp,
};
use super::tests_cov_a::emit_local_sum_loop;
use super::tests_cov_c::add_rich_nested_consumer;
use super::{CrossFnFuseConfig, CrossFnFuseStats, fuse_cross_function_collections};

#[test]
fn hoist_emit_filter_tree_and_guarded_failure_paths() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, rb, rps) = b.begin_function(
        SymId(620),
        &[pspec(1, f_int()), pspec(2, f_bool())],
        true,
        sp(),
    )?;
    let (c0, c1) = (c_int(&mut b, rb, 0)?, c_int(&mut b, rb, 1)?);
    let (_, empty) = b.emit_prim(rb, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (_, gt_n) = b.emit_prim(rb, PrimOp::Lt, &[c0, rps[0]], f_bool(), sp())?;
    let (pz, pzp) = b.create_region(RegionKind::GammaBranch, &[pspec(3, f_arr())])?;
    b.set_region_results(pz, &[pzp[0]])?;
    let (pr, prp) = b.create_region(RegionKind::GammaBranch, &[pspec(3, f_arr())])?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(4, f_int()), pspec(5, f_arr())],
    )?;
    let (fb0, fp0) = b.create_region(RegionKind::GammaBranch, &[pspec(6, f_arr())])?;
    b.set_region_results(fb0, &[fp0[0]])?;
    let (fb1, fp1) = b.create_region(RegionKind::GammaBranch, &[pspec(6, f_arr())])?;
    let (push_n, pushed) = b.emit_prim(fb1, PrimOp::ArrayPush, &[fp1[0], ptp[0]], f_arr(), sp())?;
    b.set_region_results(fb1, &[pushed])?;
    let (fg_n, fg_o) = b.emit_gamma(ptb, rps[1], &[ptp[1]], &[fb0, fb1], &[f_arr()], sp())?;
    let (_, ni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(ptb, PrimOp::Lt, &[ni, rps[0]], f_bool(), sp())?;
    b.set_region_results(ptb, &[cont, ni, fg_o[0]])?;
    let (_, pto) = b.emit_theta(pr, ptb, &[c0, prp[0]], &[f_int(), f_arr()], sp())?;
    b.set_region_results(pr, &[pto[1]])?;
    let (pg_n, pgo) = b.emit_gamma(rb, gt_n, &[empty], &[pz, pr], &[f_arr()], sp())?;
    let lp = emit_local_sum_loop(&mut b, rb, pgo[0], false)?;
    b.set_region_results(rb, &[lp.res])?;
    let mut m = b.finish();
    validate_module(&m)?;

    assert_filter_emit_failures(&m, (rb, fb0, fb1), (pg_n, fg_n, push_n, lp.loop_nid), c0)?;
    let st = hoist_stream_producers_in_tree(&mut m, rb, true, true, &[true]);
    assert_eq!(st.intermediates_eliminated, 1);
    Ok(())
}

fn assert_filter_emit_failures(
    m: &ZirModule,
    (rb, fb0, fb1): (RegionId, RegionId, RegionId),
    (pg_n, fg_n, push_n, cg_n): (NodeId, NodeId, NodeId, NodeId),
    c0: ValueId,
) -> TestRes {
    let uses = compute_subtree_uses(m, &collect_subtree_regions(m, rb));
    let mk_p = |m_ref: &ZirModule| match_array_push_producer(m_ref, &uses, rb, pg_n, &[true]);
    let mid = mk_p(m).ok_or("prod")?.mid_val;
    let cons = match_counted_stream_consumer(m, &uses, rb, mid, cg_n, &[true]).ok_or("cons")?;
    let cs = std::slice::from_ref(&cons);

    let mut p_bad_run = mk_p(m).ok_or("prod")?;
    if let Some(GuardedOuter { br_run, .. }) = &mut p_bad_run.guarded {
        *br_run = RegionId(999);
    }
    assert!(!rewrite_producer_with_consumers(
        &mut m.clone(),
        rb,
        p_bad_run,
        cs
    ));

    let mut m2 = m.clone();
    set_node_input_at(&mut m2, fg_n, 1, c0);
    let mut m3 = m.clone();
    m3.regions.get_mut(fb0).ok_or("fb0")?.params.clear();
    let mut m4 = m.clone();
    m4.regions.get_mut(fb1).ok_or("fb1")?.results[0] = c0;
    let mut m5 = m.clone();
    if let Some(pn) = m5.nodes.get_mut(push_n) {
        pn.inputs = IdSpan::new(pn.inputs.start, 1);
    }
    for mut bad_m in [m2, m3, m4, m5] {
        assert!(!rewrite_producer_with_consumers(
            &mut bad_m,
            rb,
            mk_p(m).ok_or("p")?,
            cs
        ));
    }

    let bad_cons = CountedStreamConsumer {
        outer_node: cg_n,
        pre_len_node: cons.pre_len_node,
        pre_cmp_node: cons.pre_cmp_node,
        cons_body: RegionId(999),
        j_param: c0,
        uses_idx: false,
        elem_vals: Vec::new(),
        invariant_param_map: Vec::new(),
        acc_slots: Vec::new(),
        slice_plan: RegionSlicePlan {
            live_nodes: FastHashSet::default(),
            gammas: FastHashMap::default(),
            used_param_indices: Vec::new(),
        },
        captured_outer_vals: Vec::new(),
        may_fail: false,
    };
    assert!(!rewrite_producer_with_consumers(
        &mut m.clone(),
        rb,
        mk_p(m).ok_or("p6")?,
        &[bad_cons]
    ));
    Ok(())
}

#[test]
fn lower_inliner_builder_ops_and_commit_guards() -> TestRes {
    let f_map = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let f_set = EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)));
    let f_unit = EdgeFact::typed(ZirType::Unit);
    let mut b = ModuleBuilder::new();
    let (port_fn, port_b, _) = b.begin_function(SymId(630), &[], false, sp())?;
    let (_, uv) = b.emit_const(port_b, ConstVal::Unit, f_unit, sp())?;
    let st_f = EdgeFact::typed(ZirType::State(SymId(5)));
    let _ = b.emit_port_call(port_b, SymId(5), PortOp::Sync, &[uv], &[st_f], sp())?;
    b.set_region_results(port_b, &[uv])?;

    let (lp_fn, lp_b, _) = b.begin_function(SymId(631), &[pspec(1, f_int())], false, sp())?;
    let (_, lpv) = b.emit_load_param(lp_b, 0, f_int(), sp())?;
    b.set_region_results(lp_b, &[lpv])?;

    let (main_fn, mb, mps) = b.begin_function(SymId(632), &[pspec(1, f_int())], true, sp())?;
    let c0 = c_int(&mut b, mb, 0)?;
    let (call_lp_n, lp_res) =
        b.emit_apply(mb, ApplyTarget::Direct(lp_fn), &[mps[0]], &[f_int()], sp())?;
    let (_, em_map) = b.emit_prim(mb, PrimOp::MapMake, &[], f_map.clone(), sp())?;
    let (otb, otp) = b.create_region(RegionKind::ThetaBody, &[pspec(2, f_map.clone())])?;
    let (_, ocf) = b.emit_const(otb, ConstVal::Bool(false), f_bool(), sp())?;
    let (itb, itp) = b.create_region(RegionKind::ThetaBody, &[pspec(3, f_map.clone())])?;
    let (_, icf) = b.emit_const(itb, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, ms) = b.emit_prim(itb, PrimOp::MapSet, &[itp[0], c0, c0], f_map.clone(), sp())?;
    b.set_region_results(itb, &[icf, ms])?;
    let (_, ito) = b.emit_theta(otb, itb, &[otp[0]], std::slice::from_ref(&f_map), sp())?;
    b.set_region_results(otb, &[ocf, ito[0]])?;
    let _ = b.emit_theta(mb, otb, &[em_map], &[f_map], sp())?;

    let (_, em_set) = b.emit_prim(mb, PrimOp::SetMake, &[], f_set.clone(), sp())?;
    let (stb, stp) = b.create_region(RegionKind::ThetaBody, &[pspec(4, f_set.clone())])?;
    let (_, scf) = b.emit_const(stb, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, si) = b.emit_prim(stb, PrimOp::SetInsert, &[stp[0], c0], f_set.clone(), sp())?;
    b.set_region_results(stb, &[scf, si])?;
    let _ = b.emit_theta(mb, stb, &[em_set], &[f_set], sp())?;
    b.set_region_results(mb, &[lp_res[0]])?;
    let m = b.finish();
    validate_module(&m)?;

    assert_lower_guards(&m, (main_fn, port_fn), mb, call_lp_n)?;
    assert_mixed_rollback_and_commit()
}

fn assert_lower_guards(
    m: &ZirModule,
    (main_fn, port_fn): (FuncId, FuncId),
    mb: RegionId,
    call_lp_n: NodeId,
) -> TestRes {
    assert_eq!(count_collection_producers(m, RegionId(999)), 0);
    assert_eq!(count_collection_producers(m, mb), 2);
    assert_eq!(
        build_inlined_candidate(&mut m.clone(), mb, &[]).map(|p| p.1),
        Some(2)
    );

    let cfg = CrossFnFuseConfig::release();
    let mut fa = analyze_module_funcs(m, &cfg);
    let mut st = CrossFnFuseStats::default();
    let bad_cl = FusionCluster {
        region: mb,
        call_nodes: vec![NodeId(999)],
        estimated_growth: 1,
        has_horizontal: false,
    };
    assert!(build_inlined_candidate(&mut m.clone(), mb, std::slice::from_ref(&bad_cl)).is_none());
    for fid in [FuncId(999), main_fn] {
        assert!(!try_commit_hoisted_cluster(
            &mut m.clone(),
            fid,
            &bad_cl,
            &mut fa,
            &cfg,
            &mut st,
        ));
    }

    let targets: FastHashSet<NodeId> = [call_lp_n].into_iter().collect();
    let mut sub = FastHashMap::default();
    assert!(
        inline_target_calls_in_region(&mut m.clone(), RegionId(999), &targets, &mut sub).is_none()
    );
    for bad_fid in [FuncId(999), port_fn] {
        let mut mc = m.clone();
        mc.nodes.get_mut(call_lp_n).ok_or("call")?.kind = NodeKind::Apply {
            target: ApplyTarget::Direct(bad_fid),
        };
        if bad_fid == port_fn
            && let Some(cn) = mc.nodes.get_mut(call_lp_n)
        {
            cn.inputs = IdSpan::EMPTY;
        }
        assert!(inline_target_calls_in_region(&mut mc, mb, &targets, &mut sub).is_none());
    }
    Ok(())
}

fn assert_mixed_rollback_and_commit() -> TestRes {
    let mut b2 = ModuleBuilder::new();
    let prod = add_map_or_filter_fn(&mut b2, 635, 2, false)?;
    let bad_c = add_fold_consumer_fn(&mut b2, 636, false, false, 2)?;
    let ok_c = add_fold_consumer_fn(&mut b2, 637, false, false, 1)?;
    let (_, cb, cps) = b2.begin_function(SymId(638), &[pspec(1, f_arr())], true, sp())?;
    let a1 = call1(&mut b2, cb, prod, cps[0], f_arr())?;
    let r1 = call1(&mut b2, cb, bad_c, a1, f_int())?;
    let a2 = call1(&mut b2, cb, prod, cps[0], f_arr())?;
    let r2 = call1(&mut b2, cb, ok_c, a2, f_int())?;
    let (_, tot) = b2.emit_prim(cb, PrimOp::Add, &[r1, r2], f_int(), sp())?;
    b2.set_region_results(cb, &[tot])?;
    let out = fuse_cross_function_collections(
        &b2.finish(),
        &Interner::new(),
        &CrossFnFuseConfig::release(),
    )?;
    assert_eq!(
        (out.stats.cross_fn_collections_fused, out.stats.rollbacks),
        (1, 1)
    );
    Ok(())
}

#[test]
fn hoist_range_diamond_deps_and_sibling_ownership_guards() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, ob, ops) = b.begin_function(
        SymId(710),
        &[pspec(1, f_int()), pspec(2, f_bool())],
        true,
        sp(),
    )?;
    let (c0, c1) = (c_int(&mut b, ob, 0)?, c_int(&mut b, ob, 1)?);
    let (_, gt_n) = b.emit_prim(ob, PrimOp::Lt, &[c0, ops[0]], f_bool(), sp())?;
    let (init_n, empty) = b.emit_prim(ob, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (pz, pzp) = b.create_region(RegionKind::GammaBranch, &[pspec(3, f_arr())])?;
    b.set_region_results(pz, &[pzp[0], c0])?;
    let (pr, prp) = b.create_region(RegionKind::GammaBranch, &[pspec(3, f_arr())])?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(4, f_int()), pspec(5, f_arr())],
    )?;
    let (_, pushed) = b.emit_prim(ptb, PrimOp::ArrayPush, &[ptp[1], ptp[0]], f_arr(), sp())?;
    let (_, pni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], c1], f_int(), sp())?;
    let (_, pcont) = b.emit_prim(ptb, PrimOp::Lt, &[pni, ops[0]], f_bool(), sp())?;
    b.set_region_results(ptb, &[pcont, pni, pushed])?;
    let (pt_n, pt_o) = b.emit_theta(pr, ptb, &[c0, prp[0]], &[f_int(), f_arr()], sp())?;
    b.set_region_results(pr, &[pt_o[1], c1])?;
    let (gn, go) = b.emit_gamma(ob, gt_n, &[empty], &[pz, pr], &[f_arr(), f_int()], sp())?;
    let (mid, side) = (go[0], go[1]);

    let (_, ok_d1) = b.emit_prim(ob, PrimOp::Add, &[ops[0], c1], f_int(), sp())?;
    let (_, ok_d2) = b.emit_prim(ob, PrimOp::Add, &[ok_d1, ok_d1], f_int(), sp())?;
    let (_, bad_d1) = b.emit_prim(ob, PrimOp::Add, &[side, c1], f_int(), sp())?;
    let (_, bad_d2) = b.emit_prim(ob, PrimOp::Add, &[bad_d1, bad_d1], f_int(), sp())?;

    let (sb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (sib_len_n, sib_lv) = b.emit_prim(sb0, PrimOp::ArrayLen, &[empty], f_int(), sp())?;
    let (sib_add_n, sib_av) = b.emit_prim(sb0, PrimOp::Add, &[sib_lv, c0], f_int(), sp())?;
    let (sib_not_n, _) = b.emit_prim(sb0, PrimOp::Not, &[ops[1]], f_bool(), sp())?;
    b.set_region_results(sb0, &[sib_av])?;
    let (sb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(sb1, &[c0])?;
    let _ = b.emit_gamma(ob, ops[1], &[], &[sb0, sb1], &[f_int()], sp())?;

    let (cg_n, _, _, c_res) = add_rich_nested_consumer(&mut b, ob, mid, ok_d2, ops[0], (c0, c0))?;
    let (_, ret) = b.emit_prim(ob, PrimOp::Add, &[c_res, bad_d2], f_int(), sp())?;
    b.set_region_results(ob, &[ret])?;
    let m = b.finish();
    validate_module(&m)?;

    assert_diamond_and_ownership_mutations(
        &m,
        (ob, pz, pr, ptb),
        (gn, init_n, pt_n, cg_n),
        (sib_len_n, sib_add_n, sib_not_n),
        (mid, bad_d2),
    )
}

fn assert_diamond_and_ownership_mutations(
    m: &ZirModule,
    (ob, pz, pr, ptb): (RegionId, RegionId, RegionId, RegionId),
    (gn, init_n, pt_n, cg_n): (NodeId, NodeId, NodeId, NodeId),
    (sib_len_n, sib_add_n, sib_not_n): (NodeId, NodeId, NodeId),
    (mid, bad_d2): (ValueId, ValueId),
) -> TestRes {
    let mut regs = collect_subtree_regions(m, ob);
    regs.push(RegionId(999));
    let uses = compute_subtree_uses(m, &regs);
    let mk_p = |rid: RegionId| ArrayPushProducer {
        region: rid,
        outer_node: gn,
        init_arr_node: init_n,
        guarded: Some(GuardedOuter {
            gamma_nid: gn,
            gamma_out_slot: 0,
            br_zero: pz,
            br_run: pr,
            fwd_arr_idx: Some(0),
        }),
        prod_theta: pt_n,
        prod_body: ptb,
        theta_arr_slot: 1,
        mid_val: mid,
        is_source_free_or_range: true,
    };
    let c0 =
        &collect_exclusive_consumers(m, &regs, &uses, &mk_p(ob), true, &[true]).ok_or("ok")?[0];
    let len_v = *m
        .node_outputs(c0.pre_len_node)
        .and_then(|o| o.first())
        .ok_or("lv")?;
    let cmp_v = *m
        .node_outputs(c0.pre_cmp_node)
        .and_then(|o| o.first())
        .ok_or("cv")?;

    assert!(
        collect_exclusive_consumers(m, &regs, &uses, &mk_p(RegionId(999)), true, &[true]).is_none()
    );
    let mut m_noc = m.clone();
    m_noc
        .regions
        .get_mut(ob)
        .ok_or("ob")?
        .nodes
        .retain(|&n| n != cg_n);
    assert!(collect_exclusive_consumers(&m_noc, &regs, &uses, &mk_p(ob), true, &[true]).is_none());

    let mut m_inv_dep = m.clone();
    set_node_input_at(&mut m_inv_dep, cg_n, 3, bad_d2);
    assert!(
        collect_exclusive_consumers(&m_inv_dep, &regs, &uses, &mk_p(ob), true, &[true]).is_none()
    );

    let mut m_cmp_slot = m.clone();
    let mut extra_ins = m_cmp_slot.node_inputs(cg_n).ok_or("ins")?.to_vec();
    extra_ins.push(cmp_v);
    let extra_span = push_value_slice(&mut m_cmp_slot, &extra_ins);
    if let Some(cn) = m_cmp_slot.nodes.get_mut(cg_n) {
        cn.inputs = extra_span;
    }
    assert!(
        collect_exclusive_consumers(&m_cmp_slot, &regs, &uses, &mk_p(ob), true, &[true]).is_none()
    );

    for rv in [mid, cmp_v] {
        let mut mr = m.clone();
        mr.regions.get_mut(ob).ok_or("ob")?.results = vec![rv];
        assert!(collect_exclusive_consumers(&mr, &regs, &uses, &mk_p(ob), true, &[true]).is_none());
    }
    for (sn, kv) in [(sib_len_n, mid), (sib_add_n, len_v), (sib_not_n, cmp_v)] {
        let mut ms = m.clone();
        set_node_input_at(&mut ms, sn, 0, kv);
        assert!(collect_exclusive_consumers(&ms, &regs, &uses, &mk_p(ob), true, &[true]).is_none());
    }
    Ok(())
}

#[test]
fn subtree_may_fail_covers_theta_lambda_default_arm_and_dangling_ids() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, rb, rps) = b.begin_function(SymId(950), &[pspec(1, f_int())], true, sp())?;
    let (lb, lps) = b.create_region(RegionKind::Lambda, &[pspec(2, f_int())])?;
    b.set_region_results(lb, &[lps[0]])?;
    let _ = b.emit_lambda(rb, lb, 1, 1, &[], EdgeFact::unknown(), sp())?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let c1 = c_int(&mut b, eb, 1)?;
    b.set_region_results(eb, &[c1])?;
    let (def, _) = b.create_region(RegionKind::ElseHandler, &[pspec(3, EdgeFact::unknown())])?;
    let (_, div) = b.emit_prim(def, PrimOp::Div, &[rps[0], rps[0]], f_int(), sp())?;
    b.set_region_results(def, &[div])?;
    let (_, eout) = b.emit_else_handle(rb, eb, &[], Some(def), &[], &[f_int()], sp())?;
    b.set_region_results(rb, &[eout[0]])?;
    let mut m = b.finish();
    assert!(!super::hoist_parfold::subtree_may_fail(
        &m,
        RegionId(999),
        None,
        None
    ));
    assert!(super::hoist_parfold::subtree_may_fail(&m, rb, None, None));
    if let Some(reg) = m.regions.get_mut(lb) {
        reg.nodes.push(NodeId(999));
    }
    assert!(super::hoist_parfold::subtree_may_fail(&m, lb, None, None));
    Ok(())
}
