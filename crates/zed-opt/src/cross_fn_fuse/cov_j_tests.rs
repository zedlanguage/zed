//! Surgical region-branch closure unit tests for [`super::hoist_slice`],
//! [`super::hoist_emit`], and [`super::lower`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, IdSpan, NodeId, NodeKind, PortOp, PrimOp, RegionId, RegionKind,
    ValueId, ValueOrigin, ZirModule, validate_module,
};

use super::clone::{collect_subtree_regions, compute_subtree_uses};
use super::hoist::{
    ArrayPushProducer, GuardedOuter, ProjectedGammaPlan, RegionSlicePlan, match_array_push_producer,
};
use super::hoist_consumer::match_counted_stream_consumer;
use super::hoist_emit::rewrite_producer_with_consumers;
use super::hoist_slice::{SliceCtx, build_region_slice_plan, clone_projected_gamma};
use super::lower::{
    build_inlined_candidate, count_collection_producers, inline_target_calls_in_region,
    map_body_clone_ids,
};
use super::sites::FusionCluster;
use super::tests::{
    TestRes, add_fold_consumer_fn, add_map_or_filter_fn, c_int, call1, f_arr, f_bool, f_int, pspec,
    sp,
};
use super::tests_cov_a::emit_local_sum_loop;
use super::tests_cov_c::add_rich_nested_consumer;
use super::{CrossFnFuseConfig, fuse_cross_function_collections};

fn empty_region_plan() -> RegionSlicePlan {
    RegionSlicePlan {
        live_nodes: FastHashSet::default(),
        gammas: FastHashMap::default(),
        used_param_indices: Vec::new(),
    }
}

#[test]
fn hoist_slice_outer_dedup_gamma_spans_and_branch_failures() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, rb, rps) = b.begin_function(
        SymId(800),
        &[pspec(1, f_arr()), pspec(2, f_int()), pspec(3, f_int())],
        true,
        sp(),
    )?;
    let (c0a, c0b) = (c_int(&mut b, rb, 0)?, c_int(&mut b, rb, 0)?);
    let (cnid, ctb, eh2_v, c_res) =
        add_rich_nested_consumer(&mut b, rb, rps[0], rps[1], rps[2], (c0a, c0b))?;
    b.set_region_results(rb, &[c_res])?;
    let m = b.finish();
    validate_module(&m)?;

    let uses = compute_subtree_uses(&m, &collect_subtree_regions(&m, rb));
    let cons = match_counted_stream_consumer(&m, &uses, rb, rps[0], cnid, &[true]).ok_or("cons")?;
    let breg = m.regions.get(ctb).ok_or("ctb")?;
    let cons_sub: FastHashSet<RegionId> = collect_subtree_regions(&m, ctb).into_iter().collect();
    let empty_dis = FastHashSet::default();
    let ctx = SliceCtx {
        elem_vals: &cons.elem_vals,
        j_param: breg.params[0],
        disallowed: &empty_dis,
        dead_guard_regs: [RegionId(u32::MAX), RegionId(u32::MAX)],
        cons_subtree: &cons_sub,
    };
    let acc_target = breg.results[4];
    let (mut ui, mut co, mut pc) = (false, Vec::new(), Vec::new());
    assert!(
        build_region_slice_plan(&m, ctb, &[acc_target], ctx, 0, &mut ui, &mut co, &mut pc)
            .is_some()
    );
    assert!(
        build_region_slice_plan(&m, ctb, &[acc_target], ctx, 0, &mut ui, &mut co, &mut pc)
            .is_some()
    );
    assert_eq!(co, vec![rps[2]]);

    assert_slice_gamma_and_else_mutations(&m, (rb, ctb), ctx, (acc_target, eh2_v))
}

fn assert_slice_gamma_and_else_mutations(
    m: &ZirModule,
    (rb, ctb): (RegionId, RegionId),
    ctx: SliceCtx<'_>,
    (acc_target, eh2_v): (ValueId, ValueId),
) -> TestRes {
    let breg = m.regions.get(ctb).ok_or("ctb")?;
    let g_nid = breg
        .nodes
        .iter()
        .copied()
        .find(|&n| matches!(m.nodes.get(n).map(|x| x.kind), Some(NodeKind::Gamma { .. })))
        .ok_or("gn")?;
    let br_span = match m.nodes.get(g_nid).ok_or("gn")?.kind {
        NodeKind::Gamma { branches } => branches,
        _ => IdSpan::EMPTY,
    };
    let wb1 = m.gamma_branches(br_span).ok_or("brs")?[1];
    let eh2_nid = breg
        .nodes
        .iter()
        .rev()
        .copied()
        .find(|&n| {
            matches!(
                m.nodes.get(n).map(|x| x.kind),
                Some(NodeKind::ElseHandle { .. })
            )
        })
        .ok_or("eh2")?;
    let (eb2, arms2, def2) = match m.nodes.get(eh2_nid).ok_or("eh2")?.kind {
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => (body, arms, default_arm),
        _ => (RegionId(0), IdSpan::EMPTY, None),
    };

    let mut m_gb = m.clone();
    m_gb.nodes.get_mut(g_nid).ok_or("g")?.kind = NodeKind::Gamma {
        branches: IdSpan::new(999, 2),
    };
    let mut m_gi = m.clone();
    m_gi.nodes.get_mut(g_nid).ok_or("g")?.inputs = IdSpan::new(999, 2);
    let mut m_ge = m.clone();
    m_ge.nodes.get_mut(g_nid).ok_or("g")?.inputs = IdSpan::EMPTY;
    let mut m_br = m.clone();
    m_br.region_pool[br_span.start as usize] = RegionId(999);
    for bad in [&m_gb, &m_gi, &m_ge, &m_br] {
        let (mut ui, mut co, mut pc) = (false, Vec::new(), Vec::new());
        assert!(
            build_region_slice_plan(bad, ctb, &[acc_target], ctx, 0, &mut ui, &mut co, &mut pc)
                .is_none()
        );
    }

    let mut m_eb = m.clone();
    m_eb.nodes.get_mut(eh2_nid).ok_or("eh2")?.kind = NodeKind::ElseHandle {
        body: RegionId(999),
        arms: arms2,
        default_arm: def2,
    };
    let mut m_ev = m.clone();
    m_ev.regions
        .get_mut(eb2)
        .ok_or("eb2")?
        .results
        .push(ValueId(999));
    for bad in [&m_eb, &m_ev] {
        let (mut ui, mut co, mut pc) = (false, Vec::new(), Vec::new());
        assert!(
            build_region_slice_plan(bad, ctb, &[eh2_v], ctx, 0, &mut ui, &mut co, &mut pc)
                .is_none()
        );
    }
    assert_projected_gamma_clone_edges(m, rb, g_nid, wb1, (m_gb, m_gi, m_br))
}

fn assert_projected_gamma_clone_edges(
    m: &ZirModule,
    rb: RegionId,
    g_nid: NodeId,
    wb1: RegionId,
    (mut m_gb, mut m_gi, mut m_br): (ZirModule, ZirModule, ZirModule),
) -> TestRes {
    let gp_ok = ProjectedGammaPlan {
        keep_outputs: vec![0],
        keep_fwds: vec![0],
        branch_plans: vec![empty_region_plan(), empty_region_plan()],
    };
    assert!(
        clone_projected_gamma(
            &mut m.clone(),
            NodeId(999),
            rb,
            &gp_ok,
            &mut FastHashMap::default()
        )
        .is_none()
    );
    let mut m_go = m.clone();
    m_go.nodes.get_mut(g_nid).ok_or("g")?.outputs = IdSpan::new(999, 1);
    for bad_m in [&mut m_gb, &mut m_gi, &mut m_go, &mut m_br] {
        assert!(
            clone_projected_gamma(bad_m, g_nid, rb, &gp_ok, &mut FastHashMap::default()).is_none()
        );
    }

    let ws1_n = m.regions.get(wb1).ok_or("wb1")?.nodes[0];
    let mut m_bp = m.clone();
    m_bp.nodes.get_mut(ws1_n).ok_or("ws1")?.kind = NodeKind::PortCall {
        port: SymId(9),
        op: PortOp::Sync,
    };
    let mut br1_plan = empty_region_plan();
    br1_plan.live_nodes.insert(ws1_n);
    let gp_port = ProjectedGammaPlan {
        keep_outputs: vec![0],
        keep_fwds: vec![0],
        branch_plans: vec![empty_region_plan(), br1_plan],
    };
    assert!(
        clone_projected_gamma(&mut m_bp, g_nid, rb, &gp_port, &mut FastHashMap::default())
            .is_none()
    );
    Ok(())
}

#[test]
fn hoist_emit_push_tree_and_layout_edge_failures() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, rb, rps) = b.begin_function(
        SymId(805),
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
    let (cg_n, _, _, c_res) = add_rich_nested_consumer(&mut b, rb, pgo[0], rps[0], c1, (c0, c0))?;
    b.set_region_results(rb, &[c_res])?;
    let m = b.finish();
    validate_module(&m)?;

    assert_emit_push_tree_mutations(&m, (rb, ptb, fb0), (pg_n, fg_n, push_n, cg_n))
}

fn assert_emit_push_tree_mutations(
    m: &ZirModule,
    (rb, ptb, fb0): (RegionId, RegionId, RegionId),
    (pg_n, fg_n, push_n, cg_n): (NodeId, NodeId, NodeId, NodeId),
) -> TestRes {
    let uses = compute_subtree_uses(m, &collect_subtree_regions(m, rb));
    let mk_p = |m_ref: &ZirModule| -> Option<ArrayPushProducer> {
        match_array_push_producer(m_ref, &uses, rb, pg_n, &[true])
    };
    let mid = mk_p(m).ok_or("prod")?.mid_val;
    let cons = match_counted_stream_consumer(m, &uses, rb, mid, cg_n, &[true]).ok_or("cons")?;
    let cs = std::slice::from_ref(&cons);

    let mut p_bad_body = mk_p(m).ok_or("p")?;
    p_bad_body.prod_body = RegionId(999);
    assert!(!rewrite_producer_with_consumers(
        &mut m.clone(),
        rb,
        p_bad_body,
        cs
    ));

    let mut m_tr = m.clone();
    m_tr.regions.get_mut(ptb).ok_or("ptb")?.results.truncate(1);
    let mut m_vo = m.clone();
    m_vo.regions.get_mut(ptb).ok_or("ptb")?.results[2] = ValueId(999);
    let mut m_no = m.clone();
    let out_v = m_no.regions.get(ptb).ok_or("ptb")?.results[2];
    m_no.values.get_mut(out_v).ok_or("ov")?.origin = ValueOrigin::NodeOutput {
        node: NodeId(999),
        index: 0,
    };
    let mut m_gb = m.clone();
    m_gb.nodes.get_mut(fg_n).ok_or("fg")?.kind = NodeKind::Gamma {
        branches: IdSpan::new(999, 2),
    };
    let mut m_gi = m.clone();
    m_gi.nodes.get_mut(fg_n).ok_or("fg")?.inputs = IdSpan::new(999, 2);
    let mut m_ge = m.clone();
    m_ge.nodes.get_mut(fg_n).ok_or("fg")?.inputs = IdSpan::EMPTY;
    let fg_brs = match m.nodes.get(fg_n).ok_or("fg")?.kind {
        NodeKind::Gamma { branches } => branches,
        _ => IdSpan::EMPTY,
    };
    let mut m_br = m.clone();
    m_br.region_pool[fg_brs.start as usize] = RegionId(999);
    let mut m_fr = m.clone();
    m_fr.regions.get_mut(fb0).ok_or("fb0")?.results.clear();
    let mut m_pi = m.clone();
    m_pi.nodes.get_mut(push_n).ok_or("pn")?.inputs = IdSpan::new(999, 2);

    for mut bad_m in [m_tr, m_vo, m_no, m_gb, m_gi, m_ge, m_br, m_fr, m_pi] {
        assert!(!rewrite_producer_with_consumers(
            &mut bad_m,
            rb,
            mk_p(m).ok_or("p")?,
            cs
        ));
    }
    assert_orphan_and_unforwarded_emit(m, &uses, rb, pg_n, cs)
}

fn assert_orphan_and_unforwarded_emit(
    m: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    rb: RegionId,
    pg_n: NodeId,
    cs: &[super::hoist::CountedStreamConsumer],
) -> TestRes {
    let mut p_orphan = match_array_push_producer(m, uses, rb, pg_n, &[true]).ok_or("p")?;
    p_orphan.region = RegionId(999);
    p_orphan.guarded = None;
    assert!(rewrite_producer_with_consumers(
        &mut m.clone(),
        rb,
        p_orphan,
        cs
    ));

    let mut p_unfwd = match_array_push_producer(m, uses, rb, pg_n, &[true]).ok_or("p")?;
    p_unfwd.guarded = Some(GuardedOuter {
        gamma_nid: pg_n,
        gamma_out_slot: 0,
        br_zero: RegionId(999),
        br_run: RegionId(999),
        fwd_arr_idx: None,
    });
    assert!(rewrite_producer_with_consumers(
        &mut m.clone(),
        rb,
        p_unfwd,
        cs
    ));
    Ok(())
}

#[test]
fn lower_clone_map_inliner_theta_builder_and_horiz_commit_edges() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (leaf_fn, leaf_b, lps) = b.begin_function(SymId(810), &[pspec(1, f_int())], false, sp())?;
    let c1 = c_int(&mut b, leaf_b, 1)?;
    let (leaf_add_n, lsum) = b.emit_prim(leaf_b, PrimOp::Add, &[lps[0], c1], f_int(), sp())?;
    let _ = b.emit_return(leaf_b, &[lsum], sp())?;
    b.set_region_results(leaf_b, &[lsum])?;

    let (_, caller_b, cps) = b.begin_function(SymId(811), &[pspec(1, f_int())], true, sp())?;
    let (call_n, cout) = b.emit_apply(
        caller_b,
        ApplyTarget::Direct(leaf_fn),
        &[cps[0]],
        &[f_int()],
        sp(),
    )?;
    let (tb, tps) = b.create_region(RegionKind::ThetaBody, &[pspec(2, f_int())])?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb, &[cf, tps[0]])?;
    let (th_n, tout) = b.emit_theta(caller_b, tb, &[cout[0]], &[f_int()], sp())?;
    b.set_region_results(caller_b, &[tout[0]])?;
    let m = b.finish();
    validate_module(&m)?;

    assert_lower_clone_and_inliner_mutations(
        &m,
        leaf_fn,
        (leaf_b, caller_b, tb),
        (leaf_add_n, call_n, th_n),
    )?;
    assert_eight_round_dual_consumer_and_horiz_fallback()
}

fn assert_lower_clone_and_inliner_mutations(
    m: &ZirModule,
    leaf_fn: FuncId,
    (leaf_b, caller_b, tb): (RegionId, RegionId, RegionId),
    (leaf_add_n, call_n, th_n): (NodeId, NodeId, NodeId),
) -> TestRes {
    assert!(map_body_clone_ids(m, RegionId(999), RegionId(998)).is_none());
    assert!(map_body_clone_ids(m, leaf_b, RegionId(999)).is_none());

    let bad_cl = FusionCluster {
        region: leaf_b,
        call_nodes: vec![leaf_add_n],
        estimated_growth: 1,
        has_horizontal: false,
    };
    assert!(build_inlined_candidate(&mut m.clone(), leaf_b, &[bad_cl]).is_none());

    let t_999: FastHashSet<NodeId> = [NodeId(999)].into_iter().collect();
    let mut m_n999 = m.clone();
    m_n999
        .regions
        .get_mut(caller_b)
        .ok_or("cb")?
        .nodes
        .push(NodeId(999));
    assert!(
        inline_target_calls_in_region(&mut m_n999, caller_b, &t_999, &mut FastHashMap::default())
            .is_none()
    );

    let t_call: FastHashSet<NodeId> = [call_n].into_iter().collect();
    let mut m_cb = m.clone();
    m_cb.funcs.get_mut(leaf_fn).ok_or("lf")?.body = RegionId(999);
    let mut m_ci = m.clone();
    m_ci.nodes.get_mut(call_n).ok_or("cn")?.inputs = IdSpan::new(999, 1);
    let mut m_co = m.clone();
    m_co.nodes.get_mut(call_n).ok_or("cn")?.outputs = IdSpan::new(999, 1);
    for mut bad_m in [m_cb, m_ci, m_co] {
        assert!(
            inline_target_calls_in_region(
                &mut bad_m,
                caller_b,
                &t_call,
                &mut FastHashMap::default(),
            )
            .is_none()
        );
    }

    let mut m_tb = m.clone();
    m_tb.nodes.get_mut(th_n).ok_or("th")?.kind = NodeKind::Theta {
        body: RegionId(999),
    };
    assert_eq!(count_collection_producers(&m_tb, caller_b), 0);
    let mut m_tn = m.clone();
    m_tn.regions
        .get_mut(tb)
        .ok_or("tb")?
        .nodes
        .push(NodeId(999));
    assert_eq!(count_collection_producers(&m_tn, caller_b), 0);
    Ok(())
}

fn assert_eight_round_dual_consumer_and_horiz_fallback() -> TestRes {
    let mut b = ModuleBuilder::new();
    let prod = add_map_or_filter_fn(&mut b, 812, 2, false)?;
    let bad_c = add_fold_consumer_fn(&mut b, 813, false, false, 2)?;
    let (dual_c, dcb, dcps) = b.begin_function(SymId(814), &[pspec(1, f_arr())], false, sp())?;
    let lp_a = emit_local_sum_loop(&mut b, dcb, dcps[0], false)?;
    let lp_b = emit_local_sum_loop(&mut b, dcb, dcps[0], true)?;
    let (_, dsum) = b.emit_prim(dcb, PrimOp::Add, &[lp_a.res, lp_b.res], f_int(), sp())?;
    b.set_region_results(dcb, &[dsum])?;

    let (_, c1b, c1ps) = b.begin_function(SymId(815), &[pspec(1, f_arr())], true, sp())?;
    let mut acc = c_int(&mut b, c1b, 0)?;
    for _ in 0..9 {
        let av = call1(&mut b, c1b, prod, c1ps[0], f_arr())?;
        let rv = call1(&mut b, c1b, dual_c, av, f_int())?;
        acc = b.emit_prim(c1b, PrimOp::Add, &[acc, rv], f_int(), sp())?.1;
    }
    b.set_region_results(c1b, &[acc])?;

    let (_, c2b, c2ps) = b.begin_function(SymId(816), &[pspec(1, f_arr())], true, sp())?;
    let hp = call1(&mut b, c2b, prod, c2ps[0], f_arr())?;
    let h1 = call1(&mut b, c2b, bad_c, hp, f_int())?;
    let h2 = call1(&mut b, c2b, bad_c, hp, f_int())?;
    let (_, hsum) = b.emit_prim(c2b, PrimOp::Add, &[h1, h2], f_int(), sp())?;
    b.set_region_results(c2b, &[hsum])?;

    let cfg = CrossFnFuseConfig {
        max_caller_growth: 4096,
        max_module_growth: Some(8192),
        ..CrossFnFuseConfig::release()
    };
    let out = fuse_cross_function_collections(&b.finish(), &Interner::new(), &cfg)?;
    assert_eq!(
        (
            out.stats.cross_fn_collections_fused,
            out.stats.horizontal_fusions,
            out.stats.rollbacks,
        ),
        (8, 8, 1)
    );
    Ok(())
}
