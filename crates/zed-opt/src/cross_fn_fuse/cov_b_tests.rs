//! Comprehensive unit tests covering [`super::lower`], [`super::simplify`],
//! [`super::hoist`], and [`super::hoist_emit`] (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, NodeId,
    NodeRemapInfo, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirRemapOp, ZirType,
    validate_module,
};

use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;

use super::analyze::analyze_module_funcs;
use super::clone::{collect_subtree_regions, compute_subtree_uses};
use super::hoist::{
    ArrayPushProducer, find_sole_theta_only, hoist_stream_producers_in_tree,
    region_has_only_consts, subtree_is_pure_no_load_param, verify_linear_push_tree,
};
use super::hoist_emit::rewrite_producer_with_consumers;
use super::lower::{
    build_inlined_candidate, count_collection_producers, inline_target_calls_in_region,
};
use super::simplify::simplify_region_tree;
use super::sites::FusionCluster;
use super::tests::{
    TestRes, add_fold_consumer_fn, add_map_or_filter_fn, c_int, call1, f_arr, f_bool, f_int, pspec,
    sp,
};
use super::tests_cov_a::emit_local_sum_loop;
use super::{CrossFnFuseConfig, fuse_cross_function_collections};

fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn emit_discard_op(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arg: ValueId,
    thresh: i64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Bool],
    };
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[pspec(2, f_int()), pspec(3, f_int())])?;
    let ct = c_int(b, lr, thresh)?;
    let (_, cmp) = b.emit_prim(lr, PrimOp::Lt, &[lp[1], ct], f_bool(), sp())?;
    b.set_region_results(lr, &[cmp])?;
    let (_, lam) = b.emit_lambda(rid, lr, 2, 1, &[], EdgeFact::typed(fn_ty), sp())?;
    Ok(b.emit_prim(rid, PrimOp::Discard, &[arg, lam], f_map(), sp())?)
}

#[test]
fn lower_rem_budget_fallback_outcomes_and_inliner_guards() -> TestRes {
    let interner = Interner::new();
    let cfg = CrossFnFuseConfig::release();
    let mut b1 = ModuleBuilder::new();
    let p1 = add_map_or_filter_fn(&mut b1, 160, 2, false)?;
    let bad1 = add_fold_consumer_fn(&mut b1, 161, false, false, 2)?;
    let (_, mb1, mps1) = b1.begin_function(SymId(162), &[pspec(1, f_arr())], true, sp())?;
    let mp1 = call1(&mut b1, mb1, p1, mps1[0], f_arr())?;
    let mc1 = call1(&mut b1, mb1, bad1, mp1, f_int())?;
    b1.set_region_results(mb1, &[mc1])?;
    let out_miss = fuse_cross_function_collections(&b1.finish(), &interner, &cfg)?;
    assert_eq!(
        (
            out_miss.stats.cross_fn_collections_fused,
            out_miss.stats.rollbacks
        ),
        (0, 1)
    );

    let mut b2 = ModuleBuilder::new();
    let (d1, d1b, d1p) = b2.begin_function(SymId(163), &[pspec(1, f_arr())], false, sp())?;
    let (dn1, dv1) = emit_discard_op(&mut b2, d1b, d1p[0], 0)?;
    b2.set_region_results(d1b, &[dv1])?;
    let (_, wb, wps) = b2.begin_function(SymId(164), &[pspec(1, f_arr())], true, sp())?;
    let wm1 = call1(&mut b2, wb, d1, wps[0], f_map())?;
    let (dn2, wm2) = emit_discard_op(&mut b2, wb, wm1, 10)?;
    let (_, wlen) = b2.emit_prim(wb, PrimOp::MapLen, &[wm2], f_int(), sp())?;
    b2.set_region_results(wb, &[wlen])?;
    let mut m_weld = b2.finish();
    for dn in [dn1, dn2] {
        m_weld.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let out_weld = fuse_cross_function_collections(&m_weld, &interner, &cfg)?;
    assert_eq!(out_weld.stats.cross_fn_collections_fused, 1);
    assert!(out_weld.stats.downstream_weld_fusions >= 1);
    check_rem_caller_exhaustion_and_inliner_errors(&interner, &mut m_weld, wb)?;
    Ok(())
}

fn check_rem_caller_exhaustion_and_inliner_errors(
    interner: &Interner,
    m_weld: &mut ZirModule,
    wb: RegionId,
) -> TestRes {
    let mut b = ModuleBuilder::new();
    let p = add_map_or_filter_fn(&mut b, 170, 3, false)?;
    let (lp_cons, wcb, _) = b.begin_function(SymId(172), &[pspec(1, f_arr())], false, sp())?;
    let (_, lp) = b.emit_load_param(wcb, 0, f_arr(), sp())?;
    let wloop = emit_local_sum_loop(&mut b, wcb, lp, false)?;
    b.set_region_results(wcb, &[wloop.res])?;
    let (_, tb, tps) = b.begin_function(SymId(173), &[pspec(1, f_arr())], true, sp())?;
    let a1 = call1(&mut b, tb, p, tps[0], f_arr())?;
    let r1 = call1(&mut b, tb, lp_cons, a1, f_int())?;
    let a2 = call1(&mut b, tb, p, tps[0], f_arr())?;
    let r2 = call1(&mut b, tb, lp_cons, a2, f_int())?;
    let (_, tot) = b.emit_prim(tb, PrimOp::Add, &[r1, r2], f_int(), sp())?;
    b.set_region_results(tb, &[tot])?;
    let m = b.finish();
    let cfg = CrossFnFuseConfig::release();
    let fa = analyze_module_funcs(&m, &cfg);
    let cap_cfg = CrossFnFuseConfig {
        max_caller_growth: fa.node_counts[p.index()] + fa.node_counts[lp_cons.index()],
        ..cfg
    };
    let out = fuse_cross_function_collections(&m, interner, &cap_cfg)?;
    assert_eq!(
        (
            out.stats.cross_fn_collections_fused,
            out.stats.skipped_budget
        ),
        (1, 1)
    );

    assert!(build_inlined_candidate(m_weld, RegionId(999), &[]).is_none());
    let fake_cluster = FusionCluster {
        region: RegionId(999),
        call_nodes: vec![NodeId(0)],
        estimated_growth: 1,
        has_horizontal: false,
    };
    assert!(build_inlined_candidate(m_weld, wb, &[fake_cluster]).is_none());
    let first_non_call = m_weld.regions.get(wb).ok_or("wb")?.nodes[1];
    let targets: FastHashSet<NodeId> = [first_non_call].into_iter().collect();
    let mut empty_sub = FastHashMap::default();
    assert!(inline_target_calls_in_region(m_weld, wb, &targets, &mut empty_sub).is_none());
    let call_nid = m_weld.regions.get(wb).ok_or("wb")?.nodes[0];
    let d1_body = m_weld.funcs.get(FuncId(0)).ok_or("d1")?.body;
    let call_set: FastHashSet<NodeId> = [call_nid].into_iter().collect();
    let mut m_in = m_weld.clone();
    m_in.regions
        .get_mut(d1_body)
        .ok_or("d1b")?
        .params
        .push(ValueId(0));
    assert!(inline_target_calls_in_region(&mut m_in, wb, &call_set, &mut empty_sub).is_none());
    let mut m_out = m_weld.clone();
    m_out.regions.get_mut(d1_body).ok_or("d1b")?.results.clear();
    assert!(inline_target_calls_in_region(&mut m_out, wb, &call_set, &mut empty_sub).is_none());
    Ok(())
}

#[test]
fn simplify_projections_trivial_gammas_theta_slots_and_dce() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, sb, sps) = b.begin_function(
        SymId(200),
        &[
            pspec(1, f_int()),
            pspec(2, f_bool()),
            pspec(3, f_arr()),
            pspec(11, EdgeFact::unknown()),
        ],
        true,
        sp(),
    )?;
    let (c0, c1, c5) = (
        c_int(&mut b, sb, 0)?,
        c_int(&mut b, sb, 1)?,
        c_int(&mut b, sb, 5)?,
    );
    let (_, sum_k) = b.emit_prim(sb, PrimOp::Add, &[sps[0], c1], f_int(), sp())?;
    let (_, k_atom) = b.emit_const(sb, ConstVal::Atom(SymId(7)), EdgeFact::unknown(), sp())?;
    let rec_ins = [sps[0], c0, sum_k, c0, c0, c0, k_atom, c1];
    let (_, rec) = b.emit_prim(sb, PrimOp::RecordMake, &rec_ins, EdgeFact::unknown(), sp())?;
    let (_, rget) = b.emit_prim(sb, PrimOp::RecordGet(SymId(7)), &[rec], f_int(), sp())?;
    let _ = b.emit_prim(sb, PrimOp::RecordGet(SymId(999)), &[rec], f_int(), sp())?;
    let _ = b.emit_prim(sb, PrimOp::TupleGet(0), &[sps[2]], f_int(), sp())?;

    let (gb_eq0, gp_eq0) = b.create_region(RegionKind::GammaBranch, &[pspec(4, f_int())])?;
    let _ = b.emit_return(gb_eq0, &[gp_eq0[0]], sp())?;
    b.set_region_results(gb_eq0, &[gp_eq0[0]])?;
    let (gb_eq1, gp_eq1) = b.create_region(RegionKind::GammaBranch, &[pspec(4, f_int())])?;
    b.set_region_results(gb_eq1, &[gp_eq1[0]])?;
    let (_, g_eq) = b.emit_gamma(sb, sps[1], &[rget], &[gb_eq0, gb_eq1], &[f_int()], sp())?;

    let (_, bf) = b.emit_const(sb, ConstVal::Bool(false), f_bool(), sp())?;
    let (gb_f0, gp_f0) = b.create_region(RegionKind::GammaBranch, &[pspec(5, f_int())])?;
    b.set_region_results(gb_f0, &[gp_f0[0]])?;
    let (gb_f1, _) = b.create_region(RegionKind::GammaBranch, &[pspec(5, f_int())])?;
    b.set_region_results(gb_f1, &[c0])?;
    let (_, g_false) = b.emit_gamma(sb, bf, &[g_eq[0]], &[gb_f0, gb_f1], &[f_int()], sp())?;
    let (gb_solo, gp_solo) = b.create_region(RegionKind::GammaBranch, &[pspec(5, f_int())])?;
    b.set_region_results(gb_solo, &[gp_solo[0]])?;
    let (_, g_1br) = b.emit_gamma(sb, c0, &[g_false[0]], &[gb_solo], &[f_int()], sp())?;

    let (gb_ne0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb_ne0, &[c0])?;
    let (gb_ne1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb_ne1, &[c1])?;
    let (_, g_ne) = b.emit_gamma(sb, sps[1], &[], &[gb_ne0, gb_ne1], &[f_int()], sp())?;
    let (gb_wk, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, wk_v) = b.emit_prim(gb_wk, PrimOp::Add, &[c0, c1], f_int(), sp())?;
    b.set_region_results(gb_wk, &[wk_v])?;
    let (gb_ne2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb_ne2, &[c1])?;
    let (_, g_wk) = b.emit_gamma(sb, sps[1], &[], &[gb_wk, gb_ne2], &[f_int()], sp())?;

    let bare_out = add_bare_theta_and_dead_prunable_ops(&mut b, sb, sps[1], sps[2], (c0, c1, c5))?;
    let grd_out = add_guarded_dead_theta_and_pushes(&mut b, sb, sps[1], sps[3], (c0, c1, c5))?;
    let mut tot = g_1br[0];
    for v in [g_ne[0], g_wk[0], grd_out, bare_out] {
        tot = b.emit_prim(sb, PrimOp::Add, &[tot, v], f_int(), sp())?.1;
    }
    b.set_region_results(sb, &[tot])?;

    let mut m = b.finish();
    validate_module(&m)?;
    assert_eq!(count_collection_producers(&m, sb), 0);
    let pre_nodes = m.regions.get(sb).ok_or("sb")?.nodes.len();
    simplify_region_tree(&mut m, sb);
    simplify_region_tree(&mut m, sb);
    assert!(m.regions.get(sb).ok_or("sb")?.nodes.len() < pre_nodes);
    let mut batch = RewriteBatch::new(&m, 0);
    let compacted = compact_module(&mut m, &mut batch)?;
    validate_module(&compacted)?;
    Ok(())
}

fn add_guarded_dead_theta_and_pushes(
    b: &mut ModuleBuilder,
    sb: RegionId,
    pred: ValueId,
    unk_p: ValueId,
    (c0, c1, c5): (ValueId, ValueId, ValueId),
) -> Result<ValueId, Box<dyn Error>> {
    let (_, tup) = b.emit_prim(sb, PrimOp::TupleMake, &[c5], EdgeFact::unknown(), sp())?;
    let (_, tget0) = b.emit_prim(sb, PrimOp::TupleGet(0), &[tup], f_int(), sp())?;
    let _ = b.emit_prim(sb, PrimOp::TupleGet(2), &[tup], f_int(), sp())?;
    let (_, empty) = b.emit_prim(sb, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (gz, gzp) = b.create_region(RegionKind::GammaBranch, &[pspec(12, f_arr())])?;
    b.set_region_results(gz, &[c0, gzp[0]])?;
    let (gr, grp) = b.create_region(RegionKind::GammaBranch, &[pspec(12, f_arr())])?;
    let (gtb, gtp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(13, f_int()), pspec(14, f_arr())],
    )?;
    let (_, gcf) = b.emit_const(gtb, ConstVal::Bool(false), f_bool(), sp())?;
    let (glr, glp) = b.create_region(RegionKind::Lambda, &[pspec(15, f_int())])?;
    b.set_region_results(glr, &[glp[0]])?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let _ = b.emit_lambda(gtb, glr, 1, 1, &[], EdgeFact::typed(fn_ty), sp())?;
    b.set_region_results(gtb, &[gcf, gtp[0], empty])?;
    let (_, gt_o) = b.emit_theta(gr, gtb, &[c1, grp[0]], &[f_int(), f_arr()], sp())?;
    b.set_region_results(gr, &[gt_o[0], gt_o[1]])?;
    let (_, gg_o) = b.emit_gamma(sb, pred, &[empty], &[gz, gr], &[f_int(), f_arr()], sp())?;

    let (_, dead_am) = b.emit_prim(sb, PrimOp::ArrayMake, &[c1], f_arr(), sp())?;
    let _ = b.emit_prim(sb, PrimOp::ArrayPush, &[dead_am, c1], f_arr(), sp())?;
    let _ = b.emit_prim(
        sb,
        PrimOp::ArrayPush,
        &[unk_p, c1],
        EdgeFact::unknown(),
        sp(),
    )?;
    let cn1 = c_int(b, sb, -1)?;
    let _ = b.emit_prim(sb, PrimOp::ArraySet, &[dead_am, cn1, c1], f_arr(), sp())?;
    Ok(
        b.emit_prim(sb, PrimOp::Add, &[gg_o[0], tget0], f_int(), sp())?
            .1,
    )
}

fn add_bare_theta_and_dead_prunable_ops(
    b: &mut ModuleBuilder,
    sb: RegionId,
    pred: ValueId,
    arr_p: ValueId,
    (c0, c1, c5): (ValueId, ValueId, ValueId),
) -> Result<ValueId, Box<dyn Error>> {
    let (_, empty) = b.emit_prim(sb, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (tb, tps) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(6, f_int()), pspec(7, f_arr())],
    )?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb, &[cf, tps[0], empty])?;
    let (_, touts) = b.emit_theta(sb, tb, &[c1, empty], &[f_int(), f_arr()], sp())?;

    let (rz, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(rz, &[c0])?;
    let (rr2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb2a, tp2a) = b.create_region(RegionKind::ThetaBody, &[pspec(8, f_int())])?;
    let (_, cf2a) = b.emit_const(tb2a, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb2a, &[cf2a, tp2a[0]])?;
    let (_, t2a) = b.emit_theta(rr2, tb2a, &[c0], &[f_int()], sp())?;
    let (tb2b, tp2b) = b.create_region(RegionKind::ThetaBody, &[pspec(9, f_int())])?;
    let (_, cf2b) = b.emit_const(tb2b, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb2b, &[cf2b, tp2b[0]])?;
    let (_, t2b) = b.emit_theta(rr2, tb2b, &[t2a[0]], &[f_int()], sp())?;
    b.set_region_results(rr2, &[t2b[0]])?;
    let (_, g2t) = b.emit_gamma(sb, pred, &[], &[rz, rr2], &[f_int()], sp())?;

    let (_, am1) = b.emit_prim(sb, PrimOp::ArrayMake, &[c1], f_arr(), sp())?;
    let (_, as1) = b.emit_prim(sb, PrimOp::ArraySet, &[am1, c0, c5], f_arr(), sp())?;
    let _ = b.emit_prim(sb, PrimOp::ArraySet, &[as1, c0, c1], f_arr(), sp())?;
    let _ = b.emit_prim(sb, PrimOp::ArraySet, &[am1, c5, c1], f_arr(), sp())?;
    let _ = b.emit_prim(sb, PrimOp::ArraySet, &[arr_p, c0, c1], f_arr(), sp())?;
    let (_, ap1) = b.emit_prim(sb, PrimOp::ArrayPush, &[am1, c1], f_arr(), sp())?;
    let _ = b.emit_prim(sb, PrimOp::ArraySet, &[ap1, c0, c1], f_arr(), sp())?;
    let mut deep = am1;
    for _ in 0..9 {
        deep = b
            .emit_prim(sb, PrimOp::ArraySet, &[deep, c0, c1], f_arr(), sp())?
            .1;
    }
    let _ = deep;
    let _ = b.emit_load_param(sb, 0, f_int(), sp())?;
    let _ = b.emit_prim(sb, PrimOp::Div, &[c5, c1], f_int(), sp())?;
    let (lr, lps) = b.create_region(RegionKind::Lambda, &[pspec(10, f_int())])?;
    b.set_region_results(lr, &[lps[0]])?;
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let _ = b.emit_lambda(sb, lr, 1, 1, &[], EdgeFact::typed(fn_ty), sp())?;
    Ok(
        b.emit_prim(sb, PrimOp::Add, &[touts[0], g2t[0]], f_int(), sp())?
            .1,
    )
}

#[test]
fn hoist_unforwarded_swapped_guarded_range_flag_and_helpers() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, ub, ups) = b.begin_function(SymId(210), &[pspec(1, f_int())], true, sp())?;
    let c0 = c_int(&mut b, ub, 0)?;
    let (_, le0) = b.emit_prim(ub, PrimOp::Le, &[ups[0], c0], f_bool(), sp())?;
    let (_, empty) = b.emit_prim(ub, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (br_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(2, f_int()), pspec(3, f_arr())],
    )?;
    let (_, pushed) = b.emit_prim(ptb, PrimOp::ArrayPush, &[ptp[1], ptp[0]], f_arr(), sp())?;
    let p1 = c_int(&mut b, ptb, 1)?;
    let (_, pni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], p1], f_int(), sp())?;
    let (_, pcont) = b.emit_prim(ptb, PrimOp::Lt, &[pni, ups[0]], f_bool(), sp())?;
    b.set_region_results(ptb, &[pcont, pni, pushed])?;
    let (pt_nid, ptouts) = b.emit_theta(br_r, ptb, &[c0, empty], &[f_int(), f_arr()], sp())?;
    b.set_region_results(br_r, &[ptouts[1]])?;
    let (br_z, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_z, &[empty])?;
    let (gnid, gouts) = b.emit_gamma(ub, le0, &[], &[br_r, br_z], &[f_arr()], sp())?;
    let mid = gouts[0];

    let (_, len_v) = b.emit_prim(ub, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
    let (_, gt0) = b.emit_prim(ub, PrimOp::Lt, &[c0, len_v], f_bool(), sp())?;
    let cspecs = [
        pspec(4, f_int()),
        pspec(5, f_int()),
        pspec(6, f_arr()),
        pspec(7, f_int()),
    ];
    let (cz, czp) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    b.set_region_results(cz, &[czp[3]])?;
    let (cr, crp) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    let (ctb, ctp) = b.create_region(RegionKind::ThetaBody, &cspecs)?;
    let (_, el) = b.emit_prim(ctb, PrimOp::ArrayGet, &[ctp[2], ctp[0]], f_int(), sp())?;
    let (_, idx_el) = b.emit_prim(ctb, PrimOp::Add, &[el, ctp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(ctb, PrimOp::Add, &[ctp[3], idx_el], f_int(), sp())?;
    let c1 = c_int(&mut b, ctb, 1)?;
    let (_, cni) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], c1], f_int(), sp())?;
    let (_, ccont) = b.emit_prim(ctb, PrimOp::Lt, &[cni, ctp[1]], f_bool(), sp())?;
    b.set_region_results(ctb, &[ccont, cni, ctp[1], ctp[2], na])?;
    let (_, ctouts) = b.emit_theta(cr, ctb, &crp, &[f_int(), f_int(), f_arr(), f_int()], sp())?;
    b.set_region_results(cr, &[ctouts[3]])?;
    let (_, cgouts) = b.emit_gamma(ub, gt0, &[c0, len_v, mid, c0], &[cz, cr], &[f_int()], sp())?;
    b.set_region_results(ub, &[cgouts[0]])?;

    let mut m = b.finish();
    validate_module(&m)?;
    check_hoist_predicates_and_bad_rewrite(
        &mut m.clone(),
        ub,
        (br_z, br_r, ptb),
        (gnid, pt_nid, mid),
    )?;
    let mut m_skip = m.clone();
    let st_skip = hoist_stream_producers_in_tree(&mut m_skip, ub, true, false, &[true]);
    assert_eq!(st_skip.intermediates_eliminated, 0);

    let st = hoist_stream_producers_in_tree(&mut m, ub, true, true, &[true]);
    assert_eq!(
        (st.intermediates_eliminated, st.range_stream_hoists),
        (1, 1)
    );
    assert_eq!(count_collection_producers(&m, ub), 0);
    let mut batch = RewriteBatch::new(&m, 0);
    let compacted = compact_module(&mut m, &mut batch)?;
    validate_module(&compacted)?;
    Ok(())
}

fn check_hoist_predicates_and_bad_rewrite(
    m: &mut ZirModule,
    ub: RegionId,
    (br_z, br_r, ptb): (RegionId, RegionId, RegionId),
    (gnid, pt_nid, mid): (NodeId, NodeId, ValueId),
) -> TestRes {
    assert!(find_sole_theta_only(m, br_z).is_none() && find_sole_theta_only(m, ub).is_none());
    assert_eq!(find_sole_theta_only(m, br_r), Some((pt_nid, ptb)));
    assert!(region_has_only_consts(m, br_z) && !region_has_only_consts(m, ub));

    let mut hb = ModuleBuilder::new();
    let (cal, cal_b, cal_p) = hb.begin_function(SymId(211), &[pspec(1, f_int())], false, sp())?;
    hb.set_region_results(cal_b, &[cal_p[0]])?;
    let (_, cb, cps) = hb.begin_function(SymId(212), &[pspec(1, f_int())], false, sp())?;
    let (_, cv) = hb.emit_apply(cb, ApplyTarget::Direct(cal), &[cps[0]], &[f_int()], sp())?;
    hb.set_region_results(cb, &[cv[0]])?;
    let (_, imp_b, ips) = hb.begin_function(SymId(213), &[pspec(1, f_int())], false, sp())?;
    let (_, st) = hb.emit_prim(imp_b, PrimOp::StoreOp, &[ips[0]], f_int(), sp())?;
    hb.set_region_results(imp_b, &[st])?;
    let (_, lp_b, _) = hb.begin_function(SymId(214), &[pspec(1, f_int())], false, sp())?;
    let (_, lpv) = hb.emit_load_param(lp_b, 0, f_int(), sp())?;
    hb.set_region_results(lp_b, &[lpv])?;
    let hm = hb.finish();
    assert!(subtree_is_pure_no_load_param(
        &hm,
        cb,
        &[true, true, false, false]
    ));
    assert!(!subtree_is_pure_no_load_param(
        &hm,
        cb,
        &[false, false, false, false]
    ));
    assert!(!subtree_is_pure_no_load_param(
        &hm,
        imp_b,
        &[true, true, true, true]
    ));
    assert!(!subtree_is_pure_no_load_param(
        &hm,
        lp_b,
        &[true, true, true, true]
    ));

    let uses = compute_subtree_uses(m, &collect_subtree_regions(m, ub));
    let arr_p = m.regions.get(ptb).ok_or("ptb")?.params[1];
    let arr_o = m.regions.get(ptb).ok_or("ptb")?.results[2];
    let ni_o = m.regions.get(ptb).ok_or("ptb")?.results[1];
    assert_eq!(
        verify_linear_push_tree(m, &uses, ptb, arr_p, arr_p, 0),
        Some(0)
    );
    assert!(verify_linear_push_tree(m, &uses, ptb, arr_p, arr_o, 7).is_none());
    assert!(verify_linear_push_tree(m, &uses, ptb, arr_p, ni_o, 0).is_none());

    let bad_prod = ArrayPushProducer {
        region: ub,
        outer_node: gnid,
        init_arr_node: NodeId(0),
        guarded: None,
        prod_theta: pt_nid,
        prod_body: ptb,
        theta_arr_slot: 99,
        mid_val: mid,
        is_source_free_or_range: true,
    };
    assert!(!rewrite_producer_with_consumers(m, ub, bad_prod, &[]));
    Ok(())
}
