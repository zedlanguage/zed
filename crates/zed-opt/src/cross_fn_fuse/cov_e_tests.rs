//! Additional surgical unit tests lifting every `cross_fn_fuse` submodule past
//! `>= 96.0%` region, `100.00%` function, and `>= 96.0%` line coverage (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    ConstVal, IdSpan, KeyPath, KeyStep, NodeId, NodeKind, OriginDescriptor, PrimOp, RegionId,
    RegionKind, ValueId, ValueKeyPath, ZirModule, validate_module,
};

use super::analyze::{analyze_module_funcs, refresh_func_summary};
use super::clone::{
    clone_sub_region_full, collect_subtree_regions, compute_subtree_uses, const_bool_of,
    const_i64_of,
};
use super::hoist::{
    ArrayPushProducer, GuardedOuter, ProjectedGammaPlan, RegionSlicePlan, find_sole_theta_only,
    hoist_stream_producers_in_tree, verify_linear_push_tree,
};
use super::hoist_consumer::{match_counted_stream_consumer, verify_step_one_lt_len};
use super::hoist_emit::rewrite_producer_with_consumers;
use super::hoist_range::collect_exclusive_consumers;
use super::hoist_slice::{SliceCtx, build_region_slice_plan, clone_projected_gamma};
use super::lower::map_body_clone_ids;
use super::role_scan::{value_is_fresh_collection, verify_local_len_exclusivity};
use super::simplify::set_node_input_at;
use super::tests::{TestRes, add_map_or_filter_fn, c_int, call1, f_arr, f_bool, f_int, pspec, sp};
use super::tests_cov_a::emit_local_sum_loop;
use super::tests_cov_c::add_rich_nested_consumer;
use super::{CollectionRole, CrossFnFuseConfig, fuse_cross_function_collections};

#[test]
fn analyze_top_down_dfs_multi_result_and_role_scan_guards() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (caller_first, cf_b, cf_p) =
        b.begin_function(SymId(500), &[pspec(1, f_int())], true, sp())?;
    let (callee_later, cl_b, cl_p) =
        b.begin_function(SymId(501), &[pspec(1, f_int())], false, sp())?;
    let one = c_int(&mut b, cl_b, 1)?;
    let (_, cl_s) = b.emit_prim(cl_b, PrimOp::Add, &[cl_p[0], one], f_int(), sp())?;
    b.set_region_results(cl_b, &[cl_s])?;
    let cf_v = call1(&mut b, cf_b, callee_later, cf_p[0], f_int())?;
    b.set_region_results(cf_b, &[cf_v])?;

    let (two_res, tr_b, _) = b.begin_function(SymId(502), &[pspec(1, f_arr())], false, sp())?;
    let (_, tr_am) = b.emit_prim(tr_b, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let tr_z = c_int(&mut b, tr_b, 0)?;
    b.set_region_results(tr_b, &[tr_am, tr_z])?;

    let (_, st_b, _) = b.begin_function(SymId(503), &[pspec(1, f_int())], false, sp())?;
    let st_z = c_int(&mut b, st_b, 0)?;
    let (stb, stp) = b.create_region(RegionKind::ThetaBody, &[pspec(2, f_int())])?;
    let (_, st_cf) = b.emit_const(stb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(stb, &[st_cf, stp[0]])?;
    let (_, sto) = b.emit_theta(st_b, stb, &[st_z], &[f_int()], sp())?;
    b.set_region_results(st_b, &[sto[0]])?;

    let (rec_f, rec_b, rec_p) = b.begin_function(SymId(504), &[pspec(1, f_int())], false, sp())?;
    let rv = call1(&mut b, rec_b, rec_f, rec_p[0], f_int())?;
    b.set_region_results(rec_b, &[rv])?;
    let (cs_f, cs_b, cs_p) = b.begin_function(SymId(505), &[pspec(1, f_int())], false, sp())?;
    b.record_cryptosafe(cs_f);
    b.set_region_results(cs_b, &[cs_p[0]])?;

    let (_, lpc_b, lpc_p) = b.begin_function(SymId(506), &[pspec(1, f_arr())], true, sp())?;
    let lp = emit_local_sum_loop(&mut b, lpc_b, lpc_p[0], false)?;
    b.set_region_results(lpc_b, &[lp.res])?;
    let _ = b.emit_return(lpc_b, &[lp.res], sp())?;

    let m = b.finish();
    validate_module(&m)?;
    assert!(!value_is_fresh_collection(&m, sto[0], 0));
    let cfg = CrossFnFuseConfig::release();
    let mut fa = analyze_module_funcs(&m, &cfg);
    assert_eq!(fa.roles[two_res.index()], CollectionRole::None);
    refresh_func_summary(&m, rec_f, &cfg, &mut fa);
    refresh_func_summary(&m, cs_f, &cfg, &mut fa);
    let mut m_bad = m.clone();
    m_bad.funcs.get_mut(caller_first).ok_or("cf")?.body = RegionId(999);
    refresh_func_summary(&m_bad, caller_first, &cfg, &mut fa);
    assert!(!fa.pure_body[caller_first.index()]);
    assert_pred_len_exclusivity_guards(&m, lpc_b, lpc_p[0], &lp);
    Ok(())
}

fn assert_pred_len_exclusivity_guards(
    m: &ZirModule,
    lpc_b: RegionId,
    arr_p: ValueId,
    lp: &super::tests_cov_a::LocalSumLoop,
) {
    let regs = collect_subtree_regions(m, lpc_b);
    assert!(verify_local_len_exclusivity(
        m,
        &regs,
        lpc_b,
        &[lp.len_nid],
        &[lp.loop_nid]
    ));
    let mut m_p1 = m.clone();
    set_node_input_at(&mut m_p1, lp.len_nid, 0, lp.cmp_v);
    assert!(!verify_local_len_exclusivity(
        &m_p1,
        &regs,
        lpc_b,
        &[lp.len_nid],
        &[lp.loop_nid]
    ));
    let mut m_p2 = m.clone();
    set_node_input_at(&mut m_p2, lp.loop_nid, 0, arr_p);
    set_node_input_at(&mut m_p2, lp.loop_nid, 1, lp.cmp_v);
    assert!(!verify_local_len_exclusivity(
        &m_p2,
        &regs,
        lpc_b,
        &[lp.len_nid],
        &[lp.loop_nid]
    ));
}

#[test]
fn sites_non_root_escape_len_only_crypto_peer_and_clone_edges() -> TestRes {
    let mut b = ModuleBuilder::new();
    let prod = add_map_or_filter_fn(&mut b, 510, 2, false)?;
    let filt = add_map_or_filter_fn(&mut b, 511, 1, true)?;
    let (cs_peer, csp_b, csp_p) =
        b.begin_function(SymId(512), &[pspec(1, f_int())], false, sp())?;
    b.record_cryptosafe(cs_peer);
    b.set_region_results(csp_b, &[csp_p[0]])?;

    let (cs_caller, csc_b, csc_p) =
        b.begin_function(SymId(513), &[pspec(1, f_int())], true, sp())?;
    b.record_cryptosafe(cs_caller);
    let csc_v = call1(&mut b, csc_b, cs_peer, csc_p[0], f_int())?;
    b.set_region_results(csc_b, &[csc_v])?;

    let (_, lb, lps) = b.begin_function(SymId(514), &[pspec(1, f_arr())], true, sp())?;
    let mid = call1(&mut b, lb, prod, lps[0], f_arr())?;
    let (_, lv) = b.emit_prim(lb, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
    b.attach_keypath(ValueKeyPath::root(
        lv,
        KeyPath::from_steps(vec![KeyStep::Field(SymId(88))]),
        OriginDescriptor::synthetic(),
    ))?;
    b.set_region_results(lb, &[lv])?;
    let _ = b.emit_return(lb, &[lv], sp())?;

    let (_, nb, nps) = b.begin_function(SymId(515), &[pspec(1, f_arr())], true, sp())?;
    let e1 = call1(&mut b, nb, prod, nps[0], f_arr())?;
    let e2 = call1(&mut b, nb, filt, e1, f_arr())?;
    b.set_region_results(nb, &[e2])?;

    let m = b.finish();
    validate_module(&m)?;
    assert!(map_body_clone_ids(&m, csp_b, csc_b).is_none());
    assert!(const_bool_of(&m, ValueId(999)).is_none());
    assert!(const_i64_of(&m, ValueId(999)).is_none());
    assert!(
        clone_sub_region_full(&mut m.clone(), RegionId(999), &FastHashMap::default()).is_none()
    );
    assert!(compute_subtree_uses(&m, &[lb])[&lv] >= 2);

    let out = fuse_cross_function_collections(&m, &Interner::new(), &CrossFnFuseConfig::release())?;
    validate_module(&out.module)?;
    assert_eq!(out.stats.skipped_cryptosafe, 0);
    assert!(out.stats.skipped_escaping >= 1);
    Ok(())
}

#[test]
fn hoist_slice_and_consumer_clone_guards() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, rb, rps) = b.begin_function(
        SymId(520),
        &[pspec(1, f_arr()), pspec(2, f_int()), pspec(3, f_int())],
        true,
        sp(),
    )?;
    let (c0a, c0b) = (c_int(&mut b, rb, 0)?, c_int(&mut b, rb, 0)?);
    let (cnid, ctb, eh2_v, c_res) =
        add_rich_nested_consumer(&mut b, rb, rps[0], rps[1], rps[2], (c0a, c0b))?;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bt) = b.emit_const(gb0, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(gb0, &[bt, c0a])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bf) = b.emit_const(gb1, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(gb1, &[bf, c0b])?;
    let (_, eq0) = b.emit_prim(rb, PrimOp::Eq, &[rps[1], rps[2]], f_bool(), sp())?;
    let (_, g_step) = b.emit_gamma(rb, eq0, &[], &[gb0, gb1], &[f_bool(), f_int()], sp())?;
    b.set_region_results(rb, &[c_res])?;
    let m = b.finish();
    validate_module(&m)?;

    assert!(!verify_step_one_lt_len(
        &m,
        rb,
        rps[1],
        &FastHashSet::default(),
        &FastHashSet::default(),
        (g_step[0], g_step[1]),
        0,
    ));
    let uses = compute_subtree_uses(&m, &collect_subtree_regions(&m, rb));
    let cons = match_counted_stream_consumer(&m, &uses, rb, rps[0], cnid, &[true]).ok_or("c")?;
    assert_slice_plan_and_projected_gamma_errors(&m, rb, ctb, &cons.elem_vals, (eh2_v, rps[2]))?;
    assert_consumer_header_clone_mutations(&m, &uses, (rb, ctb), cnid, (rps[0], rps[2]))
}

fn assert_slice_plan_and_projected_gamma_errors(
    m: &ZirModule,
    rb: RegionId,
    ctb: RegionId,
    elem_vals: &[ValueId],
    (eh2_v, bias): (ValueId, ValueId),
) -> TestRes {
    let breg = m.regions.get(ctb).ok_or("ctb")?;
    let cons_sub: FastHashSet<RegionId> = collect_subtree_regions(m, ctb).into_iter().collect();
    let empty_dis = FastHashSet::default();
    let ctx_ok = SliceCtx {
        elem_vals,
        j_param: breg.params[0],
        disallowed: &empty_dis,
        dead_guard_regs: [RegionId(u32::MAX), RegionId(u32::MAX)],
        cons_subtree: &cons_sub,
    };
    let (mut ui, mut co, mut pc) = (false, Vec::new(), Vec::new());
    assert!(
        build_region_slice_plan(m, ctb, &[eh2_v], ctx_ok, 0, &mut ui, &mut co, &mut pc).is_some()
    );
    assert!(ui && co == vec![bias]);
    assert!(
        build_region_slice_plan(
            m,
            RegionId(999),
            &[eh2_v],
            ctx_ok,
            0,
            &mut ui,
            &mut co,
            &mut pc
        )
        .is_none()
    );

    let g_nid = breg
        .nodes
        .iter()
        .copied()
        .find(|&n| matches!(m.nodes.get(n).map(|x| x.kind), Some(NodeKind::Gamma { .. })))
        .ok_or("g_nid")?;
    let br0 = match m.nodes.get(g_nid).ok_or("gn")?.kind {
        NodeKind::Gamma { branches } => m.gamma_branches(branches).ok_or("brs")?[0],
        _ => RegionId(0),
    };
    let mut m_tr = m.clone();
    m_tr.regions.get_mut(br0).ok_or("br0")?.results.clear();
    assert!(
        build_region_slice_plan(
            &m_tr,
            ctb,
            &[breg.results[4]],
            ctx_ok,
            0,
            &mut ui,
            &mut co,
            &mut pc
        )
        .is_none()
    );
    let make_rp = || RegionSlicePlan {
        live_nodes: FastHashSet::default(),
        gammas: FastHashMap::default(),
        used_param_indices: Vec::new(),
    };
    for (outs, fwds) in [(vec![0], vec![99]), (vec![99], Vec::new())] {
        let gp = ProjectedGammaPlan {
            keep_outputs: outs,
            keep_fwds: fwds,
            branch_plans: vec![make_rp(), make_rp()],
        };
        assert!(
            clone_projected_gamma(&mut m.clone(), g_nid, rb, &gp, &mut FastHashMap::default())
                .is_none()
        );
    }
    Ok(())
}

fn assert_consumer_header_clone_mutations(
    m: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    (rb, ctb): (RegionId, RegionId),
    cnid: NodeId,
    (mid, bias): (ValueId, ValueId),
) -> TestRes {
    let c_brs = match m.nodes.get(cnid).ok_or("cnid")?.kind {
        NodeKind::Gamma { branches } => branches,
        _ => IdSpan::EMPTY,
    };
    let mut m_sw = m.clone();
    let s_idx = c_brs.start as usize;
    m_sw.region_pool.swap(s_idx, s_idx + 1);
    assert!(match_counted_stream_consumer(&m_sw, uses, rb, mid, cnid, &[true]).is_none());
    let mut m_iz = m.clone();
    let cz_id = m.gamma_branches(c_brs).ok_or("cbr")?[0];
    m_iz.regions.get_mut(cz_id).ok_or("cz")?.results = vec![bias];
    assert!(match_counted_stream_consumer(&m_iz, uses, rb, mid, cnid, &[true]).is_none());
    let mut m_dis = m.clone();
    let cont_v = m.regions.get(ctb).ok_or("ctb")?.results[0];
    m_dis.regions.get_mut(ctb).ok_or("ctb")?.results[4] = cont_v;
    assert!(match_counted_stream_consumer(&m_dis, uses, rb, mid, cnid, &[true]).is_none());
    Ok(())
}

#[test]
fn hoist_producer_guards_push_tree_and_emit_failures() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, hb, hps) = b.begin_function(
        SymId(530),
        &[pspec(1, f_int()), pspec(2, f_bool())],
        true,
        sp(),
    )?;
    let (c0, c1) = (c_int(&mut b, hb, 0)?, c_int(&mut b, hb, 1)?);
    let (init_n, empty) = b.emit_prim(hb, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (_, non_empty) = b.emit_prim(hb, PrimOp::ArrayMake, &[c0], f_arr(), sp())?;

    let (g1b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g1b, &[empty])?;
    let _ = b.emit_gamma(hb, hps[1], &[], &[g1b], &[f_arr()], sp())?;

    let (_, ptp) = add_multi_slot_guarded_and_bare_thetas(&mut b, hb, hps[1], c0, non_empty)?;
    let (vtb, vtp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(10, f_int()), pspec(11, f_arr())],
    )?;
    let (_, pushed) = b.emit_prim(vtb, PrimOp::ArrayPush, &[vtp[1], vtp[0]], f_arr(), sp())?;
    let (_, vadd) = b.emit_prim(vtb, PrimOp::Add, &[vtp[0], c1], f_int(), sp())?;
    let (v1b, v1p) = b.create_region(RegionKind::GammaBranch, &[pspec(12, f_int())])?;
    b.set_region_results(v1b, &[v1p[0]])?;
    let (_, vg1) = b.emit_gamma(vtb, hps[1], &[vadd], &[v1b], &[f_int()], sp())?;
    let (_, vcf) = b.emit_prim(vtb, PrimOp::Lt, &[vg1[0], hps[0]], f_bool(), sp())?;
    b.set_region_results(vtb, &[vcf, vg1[0], pushed])?;
    let (vt_n, vt_o) = b.emit_theta(hb, vtb, &[c0, empty], &[f_int(), f_arr()], sp())?;
    let lp_a = emit_local_sum_loop(&mut b, hb, vt_o[1], false)?;
    let lp_b = emit_local_sum_loop(&mut b, hb, vt_o[1], true)?;
    let (_, tot) = b.emit_prim(hb, PrimOp::Add, &[lp_a.res, lp_b.res], f_int(), sp())?;
    b.set_region_results(hb, &[tot])?;

    let m = b.finish();
    validate_module(&m)?;
    assert!(find_sole_theta_only(&m, RegionId(999)).is_none());
    assert_eq!(
        hoist_stream_producers_in_tree(&mut m.clone(), hb, false, true, &[true])
            .intermediates_eliminated,
        0
    );
    let regs = collect_subtree_regions(&m, hb);
    let uses = compute_subtree_uses(&m, &regs);
    assert!(verify_linear_push_tree(&m, &uses, vtb, non_empty, vadd, 0).is_none());
    assert!(verify_linear_push_tree(&m, &uses, vtb, vadd, ptp[0], 0).is_none());
    assert!(verify_linear_push_tree(&m, &uses, vtb, vadd, empty, 0).is_none());
    let mut u_vg1 = uses.clone();
    u_vg1.insert(vg1[0], 1);
    assert!(verify_linear_push_tree(&m, &u_vg1, vtb, vadd, vg1[0], 0).is_none());
    assert_emit_failure_clones(&m, &regs, &uses, (hb, vtb), (vt_n, init_n), (vt_o[1], vadd))
}

fn add_multi_slot_guarded_and_bare_thetas(
    b: &mut ModuleBuilder,
    hb: RegionId,
    pred: ValueId,
    c0: ValueId,
    non_empty: ValueId,
) -> Result<(RegionId, Vec<ValueId>), Box<dyn Error>> {
    let (gz, gzp) = b.create_region(
        RegionKind::GammaBranch,
        &[pspec(3, f_arr()), pspec(4, f_arr())],
    )?;
    b.set_region_results(gz, &[gzp[0], c0, gzp[1], gzp[1]])?;
    let (gr, grp) = b.create_region(
        RegionKind::GammaBranch,
        &[pspec(3, f_arr()), pspec(4, f_arr())],
    )?;
    let (gtb, gtp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(5, f_arr()), pspec(6, f_int()), pspec(7, f_arr())],
    )?;
    let (_, gcf) = b.emit_const(gtb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(gtb, &[gcf, gtp[0], gtp[1], gtp[2]])?;
    let (_, gto) = b.emit_theta(
        gr,
        gtb,
        &[grp[0], c0, grp[1]],
        &[f_arr(), f_int(), f_arr()],
        sp(),
    )?;
    b.set_region_results(gr, &[gto[0], gto[1], gto[2], gto[2]])?;
    let (_, ggo) = b.emit_gamma(
        hb,
        pred,
        &[non_empty, non_empty],
        &[gz, gr],
        &[f_arr(), f_int(), f_arr(), f_arr()],
        sp(),
    )?;
    let _ = b.emit_prim(hb, PrimOp::Add, &[ggo[1], c0], f_int(), sp())?;
    let _ = b.emit_prim(hb, PrimOp::ArrayLen, &[ggo[2]], f_int(), sp())?;
    let _ = b.emit_prim(hb, PrimOp::ArrayLen, &[ggo[3]], f_int(), sp())?;

    let (btb, btp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(8, f_int()), pspec(9, f_arr())],
    )?;
    let (_, bcf) = b.emit_const(btb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(btb, &[bcf, btp[0], btp[1]])?;
    let (_, bto) = b.emit_theta(hb, btb, &[c0, non_empty], &[f_int(), f_arr()], sp())?;
    let _ = b.emit_prim(hb, PrimOp::Add, &[bto[0], c0], f_int(), sp())?;
    let _ = b.emit_prim(hb, PrimOp::ArrayLen, &[bto[1]], f_int(), sp())?;
    Ok((btb, btp))
}

fn assert_emit_failure_clones(
    m: &ZirModule,
    regs: &[RegionId],
    uses: &FastHashMap<ValueId, u32>,
    (hb, vtb): (RegionId, RegionId),
    (vt_n, init_n): (NodeId, NodeId),
    (mid_v, vadd): (ValueId, ValueId),
) -> TestRes {
    let make_prod = |guarded: Option<GuardedOuter>| ArrayPushProducer {
        region: hb,
        outer_node: vt_n,
        init_arr_node: init_n,
        guarded,
        prod_theta: vt_n,
        prod_body: vtb,
        theta_arr_slot: 1,
        mid_val: mid_v,
        is_source_free_or_range: true,
    };
    assert!(collect_exclusive_consumers(m, regs, uses, &make_prod(None), false, &[true]).is_none());

    let mut m_param = m.clone();
    let p0 = m.regions.get(vtb).ok_or("vtb")?.params[0];
    m_param.regions.get_mut(vtb).ok_or("vtb")?.results[2] = p0;
    assert!(!rewrite_producer_with_consumers(
        &mut m_param,
        hb,
        make_prod(None),
        &[]
    ));

    let mut m_add = m.clone();
    m_add.regions.get_mut(vtb).ok_or("vtb")?.results[2] = vadd;
    assert!(!rewrite_producer_with_consumers(
        &mut m_add,
        hb,
        make_prod(None),
        &[]
    ));

    let bad_g = GuardedOuter {
        gamma_nid: vt_n,
        gamma_out_slot: 0,
        br_zero: RegionId(999),
        br_run: vtb,
        fwd_arr_idx: Some(0),
    };
    assert!(!rewrite_producer_with_consumers(
        &mut m.clone(),
        hb,
        make_prod(Some(bad_g)),
        &[]
    ));
    Ok(())
}
