//! Comprehensive unit tests covering [`super`], [`super::analyze`],
//! and [`super::role_scan`] (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, KeyPath, KeyStep, LineageTransform, NodeId, NodeKind,
    OriginDescriptor, ParForkPlan, PrimOp, RegionId, RegionKind, ValueId, ValueKeyPath, ZirAdKind,
    ZirAdSite, ZirFfiPrim, ZirForeignImport, ZirModule, ZirType, validate_module,
};

use super::analyze::{analyze_module_funcs, refresh_func_summary};
use super::clone::collect_subtree_regions;
use super::lower::count_collection_producers;
use super::role_scan::{
    is_collection_candidate_param, is_local_loop_consumer, param_is_exclusively_consumed,
    value_in_keypaths, value_is_fresh_collection, verify_local_len_exclusivity,
};
use super::tests::{
    TestRes, add_fold_consumer_fn, add_map_or_filter_fn, c_int, call1, f_arr, f_bool, f_int, pspec,
    sp,
};
use super::{
    CollectionRole, CrossFnFuseConfig, CrossFnFuseStats, classify_module_collection_roles,
    fuse_cross_function_collections,
};

fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn mod_config_validation_and_role_methods() -> TestRes {
    let interner = Interner::new();
    let cfg_def = CrossFnFuseConfig::default();
    assert_eq!(cfg_def, CrossFnFuseConfig::release());
    let cfg_cap = CrossFnFuseConfig {
        max_module_growth: Some(12),
        ..cfg_def
    };
    assert_eq!(cfg_cap.effective_module_budget(500), 12);
    assert_eq!(cfg_def.effective_module_budget(10), 1024);
    let skip_stats = CrossFnFuseStats {
        skipped_escaping: 1,
        skipped_cryptosafe: 2,
        skipped_recursive: 3,
        skipped_impure_or_special: 4,
        skipped_budget: 5,
        ..CrossFnFuseStats::default()
    };
    assert_eq!(skip_stats.total_skips(), 15);

    let (r_none, r_prod) = (CollectionRole::None, CollectionRole::CollectionProducer);
    let r_cons = CollectionRole::CollectionConsumer { param_idx: 1 };
    let r_xform = CollectionRole::CollectionTransformer { param_idx: 2 };
    assert!(!r_none.is_producer() && !r_none.is_consumer() && r_none.consumed_param().is_none());
    assert!(r_prod.is_producer() && !r_prod.is_consumer() && r_prod.consumed_param().is_none());
    assert!(!r_cons.is_producer() && r_cons.is_consumer() && r_cons.consumed_param() == Some(1));
    assert!(r_xform.is_producer() && r_xform.is_consumer() && r_xform.consumed_param() == Some(2));

    let mut bad = ZirModule::new();
    bad.entry = Some(FuncId(99));
    assert!(fuse_cross_function_collections(&bad, &interner, &cfg_def).is_err());

    let empty_m = ModuleBuilder::new().finish();
    let z1 = CrossFnFuseConfig {
        max_callee_nodes: 0,
        ..cfg_def
    };
    let z2 = CrossFnFuseConfig {
        max_caller_growth: 0,
        ..cfg_def
    };
    for zcfg in [z1, z2] {
        assert_eq!(
            fuse_cross_function_collections(&empty_m, &interner, &zcfg)?
                .stats
                .inlined_calls,
            0
        );
    }
    Ok(())
}

fn push_special_tables(m: &mut ZirModule, fa_id: FuncId, fb_id: FuncId, leaf: FuncId) {
    m.cryptosafe_funcs.push(FuncId(999));
    m.memoized_funcs.push(FuncId(999));
    m.foreign_imports.push(ZirForeignImport {
        func: fb_id,
        library: "c".into(),
        symbol: "ext".into(),
        isolated: false,
        commutes_all: false,
        params: Vec::new(),
        param_consumes: Vec::new(),
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    });
    m.ad_sites.push(ZirAdSite {
        func: fa_id,
        primal_func: leaf,
        kind: ZirAdKind::Grad,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    });
}

#[test]
fn analyze_special_tables_diamond_dag_impure_prims_and_refresh() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (leaf, lb, lps) = b.begin_function(SymId(110), &[pspec(1, f_int())], false, sp())?;
    let one = c_int(&mut b, lb, 1)?;
    let (_, lsum) = b.emit_prim(lb, PrimOp::Add, &[lps[0], one], f_int(), sp())?;
    b.set_region_results(lb, &[lsum])?;
    let (fa_id, ab, aps) = b.begin_function(SymId(111), &[pspec(1, f_int())], false, sp())?;
    let av = call1(&mut b, ab, leaf, aps[0], f_int())?;
    b.set_region_results(ab, &[av])?;
    let (fb_id, bb, bps) = b.begin_function(SymId(112), &[pspec(1, f_int())], false, sp())?;
    let bv = call1(&mut b, bb, leaf, bps[0], f_int())?;
    b.set_region_results(bb, &[bv])?;
    let (top_id, tb, tps) = b.begin_function(SymId(113), &[pspec(1, f_int())], true, sp())?;
    let tv1 = call1(&mut b, tb, fa_id, tps[0], f_int())?;
    let tv2 = call1(&mut b, tb, fb_id, tv1, f_int())?;
    b.set_region_results(tb, &[tv2])?;
    let (imp_id, ib, ips) = b.begin_function(SymId(114), &[pspec(1, f_int())], false, sp())?;
    let (_, st) = b.emit_prim(ib, PrimOp::StoreOp, &[ips[0]], f_int(), sp())?;
    b.set_region_results(ib, &[st])?;
    let (_, cib, cips) = b.begin_function(SymId(115), &[pspec(1, f_int())], false, sp())?;
    let civ = call1(&mut b, cib, imp_id, cips[0], f_int())?;
    b.set_region_results(cib, &[civ])?;

    let mut m = b.finish();
    push_special_tables(&mut m, fa_id, fb_id, leaf);
    let cfg = CrossFnFuseConfig::release();
    let mut fa = analyze_module_funcs(&m, &cfg);
    assert!(fa.pure_body[leaf.index()] && !fa.pure_body[imp_id.index()]);
    refresh_func_summary(&m, FuncId(999), &cfg, &mut fa);
    refresh_func_summary(&m, fb_id, &cfg, &mut fa);
    let tiny = CrossFnFuseConfig {
        max_callee_nodes: 1,
        ..cfg
    };
    refresh_func_summary(&m, top_id, &tiny, &mut fa);
    assert_eq!(fa.roles[top_id.index()], CollectionRole::None);
    if let Some(f) = m.funcs.get_mut(top_id) {
        f.body = ib;
    }
    refresh_func_summary(&m, top_id, &cfg, &mut fa);
    assert!(!fa.pure_body[top_id.index()]);
    m.par_fork_plans.push(ParForkPlan {
        node: NodeId(0),
        branch_quanta: Vec::new(),
        guard: None,
        spec_mem_headroom_pct: 50,
        cryptosafe: false,
    });
    assert!(
        analyze_module_funcs(&m, &cfg)
            .special_caller
            .iter()
            .all(|&x| x)
    );
    Ok(())
}

#[test]
fn role_scan_fresh_collections_aliases_and_keypaths() -> TestRes {
    let mut b = ModuleBuilder::new();
    let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let f_set = EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)));
    let f_unk = EdgeFact::unknown();
    let specs = [
        pspec(1, f_arr()),
        pspec(2, f_rng),
        pspec(3, f_map()),
        pspec(4, f_set),
        pspec(5, f_unk.clone()),
        pspec(6, f_int()),
        pspec(7, f_bool()),
    ];
    let (_, r0, ps) = b.begin_function(SymId(120), &specs, true, sp())?;
    let c0 = c_int(&mut b, r0, 0)?;
    let mut cur = b
        .emit_prim(r0, PrimOp::PrefixScan, &[ps[0], c0, c0], f_map(), sp())?
        .1;
    let shallow = cur;
    for _ in 0..8 {
        let (_, t) = b.emit_prim(r0, PrimOp::TupleMake, &[cur], f_unk.clone(), sp())?;
        cur = b.emit_prim(r0, PrimOp::TupleGet(0), &[t], f_map(), sp())?.1;
    }
    let (_, bad_tget) = b.emit_prim(r0, PrimOp::TupleGet(3), &[ps[0]], f_arr(), sp())?;
    let (_, k1) = b.emit_const(r0, ConstVal::Atom(SymId(1)), f_unk.clone(), sp())?;
    let (_, rec) = b.emit_prim(
        r0,
        PrimOp::RecordMake,
        &[c0, shallow, k1, shallow],
        f_unk,
        sp(),
    )?;
    let (_, ok_rget) = b.emit_prim(r0, PrimOp::RecordGet(SymId(1)), &[rec], f_map(), sp())?;
    let (_, bad_rget) = b.emit_prim(r0, PrimOp::RecordGet(SymId(2)), &[rec], f_map(), sp())?;
    let (_, param_rget) = b.emit_prim(r0, PrimOp::RecordGet(SymId(1)), &[ps[0]], f_map(), sp())?;
    let (_, ct) = b.emit_const(r0, ConstVal::Bool(true), f_bool(), sp())?;
    let (gb0, gp0) = b.create_region(RegionKind::GammaBranch, &[pspec(8, f_map())])?;
    b.set_region_results(gb0, &[gp0[0]])?;
    let (gb1, gp1) = b.create_region(RegionKind::GammaBranch, &[pspec(8, f_map())])?;
    b.set_region_results(gb1, &[gp1[0]])?;
    let (_, g_const) = b.emit_gamma(r0, ct, &[shallow], &[gb0, gb1], &[f_map()], sp())?;
    let (gb_solo, gp_solo) = b.create_region(RegionKind::GammaBranch, &[pspec(8, f_map())])?;
    b.set_region_results(gb_solo, &[gp_solo[0]])?;
    let (_, g_1br) = b.emit_gamma(r0, ct, &[shallow], &[gb_solo], &[f_map()], sp())?;
    let (t_inv0, t_inv1, g_swap) = add_swapped_builder(&mut b, r0, ps[6], c0)?;
    b.attach_keypath(ValueKeyPath::derived(
        g_const[0],
        ps[0],
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(c0)]),
        OriginDescriptor::synthetic(),
    ))?;
    b.set_region_results(r0, &[c0])?;
    add_alias_role_helpers(&mut b)?;
    let m = b.finish();
    validate_module(&m)?;

    assert_fresh_collections_and_roles(
        &m,
        r0,
        &ps,
        &[shallow, ok_rget, g_const[0], g_swap, t_inv1],
        &[
            cur,
            ps[0],
            ValueId(999),
            bad_tget,
            bad_rget,
            param_rget,
            g_1br[0],
            t_inv0,
        ],
        c0,
    );
    Ok(())
}

fn assert_fresh_collections_and_roles(
    m: &ZirModule,
    r0: RegionId,
    ps: &[ValueId],
    fresh_vals: &[ValueId],
    stale_vals: &[ValueId],
    c0: ValueId,
) {
    for &pv in &ps[..5] {
        assert!(is_collection_candidate_param(m, pv));
    }
    assert!(!is_collection_candidate_param(m, ps[5]));
    assert!(!is_collection_candidate_param(m, ValueId(999)));
    for &fresh in fresh_vals {
        assert!(value_is_fresh_collection(m, fresh, 0));
    }
    for &stale in stale_vals {
        assert!(!value_is_fresh_collection(m, stale, 0));
    }
    assert!(value_in_keypaths(m, fresh_vals[2]) && value_in_keypaths(m, ps[0]));
    assert!(value_in_keypaths(m, c0));
    let roles = classify_module_collection_roles(m, &CrossFnFuseConfig::release());
    assert_eq!(
        roles[2],
        CollectionRole::CollectionConsumer { param_idx: 0 }
    );
    assert_eq!(
        (roles[3], roles[4]),
        (CollectionRole::None, CollectionRole::None)
    );
    let r0_regs = collect_subtree_regions(m, r0);
    assert!(!param_is_exclusively_consumed(
        m, r0, &r0_regs, 0, ps[0], &roles
    ));
}

fn add_swapped_builder(
    b: &mut ModuleBuilder,
    r0: RegionId,
    pred: ValueId,
    c0: ValueId,
) -> Result<(ValueId, ValueId, ValueId), Box<dyn Error>> {
    let (_, empty_arr) = b.emit_prim(r0, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (tb, tpi) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(9, f_arr()), pspec(10, f_arr())],
    )?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, pushed) = b.emit_prim(tb, PrimOp::ArrayPush, &[tpi[1], c0], f_arr(), sp())?;
    b.set_region_results(tb, &[cf, tpi[0], pushed])?;
    let (sb_r, srp) = b.create_region(RegionKind::GammaBranch, &[pspec(11, f_arr())])?;
    let (_, t_inv) = b.emit_theta(sb_r, tb, &[srp[0], srp[0]], &[f_arr(), f_arr()], sp())?;
    b.set_region_results(sb_r, &[t_inv[1]])?;
    let (sb_z, szp) = b.create_region(RegionKind::GammaBranch, &[pspec(11, f_arr())])?;
    b.set_region_results(sb_z, &[szp[0]])?;
    let (_, g_swap) = b.emit_gamma(r0, pred, &[empty_arr], &[sb_r, sb_z], &[f_arr()], sp())?;
    Ok((t_inv[0], t_inv[1], g_swap[0]))
}

fn add_alias_role_helpers(b: &mut ModuleBuilder) -> TestRes {
    let sub_c = add_fold_consumer_fn(b, 121, false, false, 1)?;
    let (_, wrap_b, _) = b.begin_function(SymId(122), &[pspec(1, f_arr())], false, sp())?;
    let (_, lp0) = b.emit_load_param(wrap_b, 0, f_arr(), sp())?;
    let wres = call1(b, wrap_b, sub_c, lp0, f_int())?;
    let _ = b.emit_return(wrap_b, &[wres], sp())?;
    b.set_region_results(wrap_b, &[wres])?;
    let (_, cap_esc_b, ceps) = b.begin_function(SymId(123), &[pspec(1, f_arr())], false, sp())?;
    let (_, cb_pred) = b.emit_const(cap_esc_b, ConstVal::Bool(true), f_bool(), sp())?;
    let (ceb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ceb0, &[ceps[0]])?;
    let (ceb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ceb1, &[ceps[0]])?;
    let (_, ceg) = b.emit_gamma(cap_esc_b, cb_pred, &[], &[ceb0, ceb1], &[f_arr()], sp())?;
    let (_, cel) = b.emit_prim(cap_esc_b, PrimOp::ArrayLen, &[ceg[0]], f_int(), sp())?;
    b.set_region_results(cap_esc_b, &[cel])?;
    let (_, root_esc_b, reps) = b.begin_function(SymId(124), &[pspec(1, f_arr())], false, sp())?;
    b.set_region_results(root_esc_b, &[reps[0]])?;
    Ok(())
}

pub(super) struct LocalSumLoop {
    pub(super) len_nid: NodeId,
    pub(super) len_v: ValueId,
    pub(super) cmp_nid: NodeId,
    pub(super) cmp_v: ValueId,
    pub(super) loop_nid: NodeId,
    pub(super) res: ValueId,
}

pub(super) fn emit_local_sum_loop(
    b: &mut ModuleBuilder,
    cb: RegionId,
    mid: ValueId,
    use_gt: bool,
) -> Result<LocalSumLoop, Box<dyn Error>> {
    let z0 = c_int(b, cb, 0)?;
    let (len_nid, len_v) = b.emit_prim(cb, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
    let (cmp_nid, cmp_v) = if use_gt {
        b.emit_prim(cb, PrimOp::Gt, &[len_v, z0], f_bool(), sp())?
    } else {
        b.emit_prim(cb, PrimOp::Lt, &[z0, len_v], f_bool(), sp())?
    };
    let specs = [
        pspec(2, f_int()),
        pspec(3, f_int()),
        pspec(4, f_arr()),
        pspec(5, f_int()),
    ];
    let (bz, pzb) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(bz, &[pzb[3]])?;
    let (br, prb) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (tb, tpb) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[tpb[2], tpb[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tpb[3], el], f_int(), sp())?;
    let o1 = c_int(b, tb, 1)?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tpb[0], o1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tpb[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tpb[1], tpb[2], na])?;
    let (_, touts) = b.emit_theta(br, tb, &prb, &[f_int(), f_int(), f_arr(), f_int()], sp())?;
    b.set_region_results(br, &[touts[3]])?;
    let (loop_nid, gouts) = b.emit_gamma(
        cb,
        cmp_v,
        &[z0, len_v, mid, z0],
        &[bz, br],
        &[f_int()],
        sp(),
    )?;
    Ok(LocalSumLoop {
        len_nid,
        len_v,
        cmp_nid,
        cmp_v,
        loop_nid,
        res: gouts[0],
    })
}

#[test]
fn role_scan_local_loop_consumer_and_len_exclusivity_guards() -> TestRes {
    let interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let prod = add_map_or_filter_fn(&mut b, 130, 2, false)?;
    let (cfid, cb, cps) = b.begin_function(SymId(131), &[pspec(1, f_arr())], true, sp())?;
    let mid = call1(&mut b, cb, prod, cps[0], f_arr())?;
    let lp1 = emit_local_sum_loop(&mut b, cb, mid, false)?;
    b.set_region_results(cb, &[lp1.res])?;
    let (gt_fid, gt_b, gtps) = b.begin_function(SymId(132), &[pspec(1, f_arr())], true, sp())?;
    let mid2 = call1(&mut b, gt_b, prod, gtps[0], f_arr())?;
    let lp2 = emit_local_sum_loop(&mut b, gt_b, mid2, true)?;
    b.set_region_results(gt_b, &[lp2.res])?;
    let m = b.finish();

    let regs = collect_subtree_regions(&m, cb);
    assert!(!is_local_loop_consumer(&m, lp1.len_nid, mid));
    assert!(!is_local_loop_consumer(&m, lp1.loop_nid, lp1.res));
    assert!(is_local_loop_consumer(&m, lp1.loop_nid, mid));
    assert_len_exclusivity_negatives(&m, &regs, cb, &lp1);

    let out = fuse_cross_function_collections(&m, &interner, &CrossFnFuseConfig::release())?;
    assert_eq!(out.stats.cross_fn_collections_fused, 2);
    for fid in [cfid, gt_fid] {
        let post_b = out.module.funcs.get(fid).ok_or("f")?.body;
        assert_eq!(count_collection_producers(&out.module, post_b), 0);
    }
    Ok(())
}

fn assert_len_exclusivity_negatives(
    m: &ZirModule,
    regs: &[RegionId],
    cb: RegionId,
    lp: &LocalSumLoop,
) {
    let (len_nid, loop_nid) = (lp.len_nid, lp.loop_nid);
    assert!(verify_local_len_exclusivity(m, regs, cb, &[], &[]));
    assert!(!verify_local_len_exclusivity(m, regs, cb, &[len_nid], &[]));
    assert!(verify_local_len_exclusivity(
        m,
        regs,
        cb,
        &[len_nid],
        &[loop_nid]
    ));
    assert!(!verify_local_len_exclusivity(
        m,
        regs,
        cb,
        &[len_nid],
        &[NodeId(0)]
    ));
    let mut m_eq = m.clone();
    if let Some(cn) = m_eq.nodes.get_mut(lp.cmp_nid) {
        cn.kind = NodeKind::Prim(PrimOp::Eq);
    }
    assert!(!verify_local_len_exclusivity(
        &m_eq,
        regs,
        cb,
        &[len_nid],
        &[loop_nid]
    ));
    for kv in [lp.len_v, lp.cmp_v] {
        let mut mk = m.clone();
        mk.keypaths.push(ValueKeyPath::root(
            kv,
            KeyPath::root(),
            OriginDescriptor::synthetic(),
        ));
        assert!(!verify_local_len_exclusivity(
            &mk,
            regs,
            cb,
            &[len_nid],
            &[loop_nid]
        ));
        let mut mr = m.clone();
        if let Some(r) = mr.regions.get_mut(cb) {
            r.results = vec![kv];
        }
        assert!(!verify_local_len_exclusivity(
            &mr,
            regs,
            cb,
            &[len_nid],
            &[loop_nid]
        ));
    }
}
