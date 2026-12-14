//! Surgical branch-closure unit tests for [`super::simplify`] (including both
//! unit-fact guard closures) and [`super::hoist`] (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    validate_module,
};

use super::clone::{collect_subtree_regions, compute_subtree_uses};
use super::hoist::{
    find_sole_theta_only, match_array_push_producer, match_empty_array_make_in,
    validate_producer_body, verify_linear_push_tree,
};
use super::simplify::{
    const_atom_of, is_dead_prunable_node, neutralize_bare_theta_slots,
    neutralize_guarded_theta_slots, set_node_input_at, simplify_region_tree,
    try_fold_trivial_gamma,
};
use super::tests::{
    TestRes, add_fold_consumer_fn, add_map_or_filter_fn, c_int, call1, f_arr, f_bool, f_int, pspec,
    sp,
};
use super::{CrossFnFuseConfig, fuse_cross_function_collections};

struct GuardedThetaFixture {
    sb: RegionId,
    gz: RegionId,
    bt_body: RegionId,
    bt_nid: NodeId,
    gg_nid: NodeId,
    gt_nid: NodeId,
    live_unit_refs: [ValueId; 3],
}

#[test]
fn simplify_closures_trivial_gamma_and_theta_slot_guards() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, sb, sps) = b.begin_function(
        SymId(600),
        &[pspec(1, f_int()), pspec(2, f_bool())],
        true,
        sp(),
    )?;
    let (c0, c1) = (c_int(&mut b, sb, 0)?, c_int(&mut b, sb, 1)?);
    let (_, bt) = b.emit_const(sb, ConstVal::Bool(true), f_bool(), sp())?;
    let (am_n, am_v) = b.emit_prim(sb, PrimOp::ArrayMake, &[c1], f_arr(), sp())?;
    let (as_dyn_n, _) = b.emit_prim(sb, PrimOp::ArraySet, &[am_v, sps[0], c1], f_arr(), sp())?;
    let (tup_n, tup_v) = b.emit_prim(sb, PrimOp::TupleMake, &[c1], EdgeFact::unknown(), sp())?;
    let (_, bad_rg) = b.emit_prim(sb, PrimOp::RecordGet(SymId(1)), &[tup_v], f_int(), sp())?;

    let (ok0, okp0) = b.create_region(RegionKind::GammaBranch, &[pspec(3, f_int())])?;
    b.set_region_results(ok0, &[okp0[0]])?;
    let (ok1, okp1) = b.create_region(RegionKind::GammaBranch, &[pspec(3, f_int())])?;
    b.set_region_results(ok1, &[okp1[0]])?;
    let (g_ok_n, g_ok_v) = b.emit_gamma(sb, bt, &[c1], &[ok0, ok1], &[f_int()], sp())?;

    let (w0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(w0, &[c0])?;
    let (w1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, w1s) = b.emit_prim(w1, PrimOp::Add, &[c0, c1], f_int(), sp())?;
    b.set_region_results(w1, &[w1s])?;
    let (_, g_bt_wk) = b.emit_gamma(sb, bt, &[], &[w0, w1], &[f_int()], sp())?;

    let (nw0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(nw0, &[c0])?;
    let (nw1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, nw1s) = b.emit_prim(nw1, PrimOp::Add, &[c0, c1], f_int(), sp())?;
    b.set_region_results(nw1, &[nw1s])?;
    let (_, g_nc_wk) = b.emit_gamma(sb, sps[1], &[], &[nw0, nw1], &[f_int()], sp())?;

    let fx = emit_theta_slot_fixtures(&mut b, sb, sps[0], sps[1], (c0, c1, am_v))?;
    let mut tot = bad_rg;
    for v in [g_ok_v[0], g_bt_wk[0], g_nc_wk[0]] {
        tot = b.emit_prim(sb, PrimOp::Add, &[tot, v], f_int(), sp())?.1;
    }
    b.set_region_results(sb, &[tot])?;
    let mut m = b.finish();
    validate_module(&m)?;

    assert!(const_atom_of(&m, ValueId(999)).is_none());
    assert!(!is_dead_prunable_node(&m, NodeId(999)) && !is_dead_prunable_node(&m, as_dyn_n));
    assert!(is_dead_prunable_node(&m, am_n) && is_dead_prunable_node(&m, tup_n));
    set_node_input_at(&mut m, NodeId(999), 0, c0);
    set_node_input_at(&mut m, am_n, 99, c0);
    assert_trivial_gamma_and_theta_closures(&mut m, g_ok_n, ok1, &fx)
}

fn emit_theta_slot_fixtures(
    b: &mut ModuleBuilder,
    sb: RegionId,
    x_int: ValueId,
    pred: ValueId,
    (c0, c1, am_v): (ValueId, ValueId, ValueId),
) -> Result<GuardedThetaFixture, Box<dyn Error>> {
    let bspecs = [pspec(4, f_int()), pspec(5, f_arr()), pspec(6, f_arr())];
    let (bt_body, btp) = b.create_region(RegionKind::ThetaBody, &bspecs)?;
    let (_, bt_cf) = b.emit_const(bt_body, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, bp0_u) = b.emit_prim(bt_body, PrimOp::Add, &[btp[0], c1], f_int(), sp())?;
    b.set_region_results(bt_body, &[bt_cf, bp0_u, am_v, am_v])?;
    let (bt_nid, _) = b.emit_theta(
        sb,
        bt_body,
        &[c0, am_v, am_v],
        &[f_int(), f_arr(), f_arr()],
        sp(),
    )?;

    let gspecs = [
        pspec(10, f_int()),
        pspec(11, f_int()),
        pspec(12, f_int()),
        pspec(13, f_int()),
        pspec(14, f_int()),
    ];
    let (gz, zp) = b.create_region(RegionKind::GammaBranch, &gspecs)?;
    b.set_region_results(gz, &[c0, zp[0], zp[1], zp[2], zp[3], zp[4]])?;
    let (gr, rp) = b.create_region(RegionKind::GammaBranch, &gspecs)?;
    let tspecs = [
        pspec(20, f_int()),
        pspec(21, f_int()),
        pspec(22, f_int()),
        pspec(23, f_int()),
    ];
    let (gt_body, gtp) = b.create_region(RegionKind::ThetaBody, &tspecs)?;
    let (_, gt_cf) = b.emit_const(gt_body, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, gtp1_u) = b.emit_prim(gt_body, PrimOp::Add, &[gtp[1], c1], f_int(), sp())?;
    b.set_region_results(gt_body, &[gt_cf, gtp[0], gtp1_u, c0, c0])?;
    let (gt_nid, gto) = b.emit_theta(
        gr,
        gt_body,
        &[c0, rp[2], rp[3], rp[4]],
        &[f_int(), f_int(), f_int(), f_int()],
        sp(),
    )?;
    b.set_region_results(gr, &[c0, c0, gto[0], gto[1], gto[2], gto[3]])?;
    let (gg_nid, _) = b.emit_gamma(
        sb,
        pred,
        &[c0, c1, x_int, c0, c1],
        &[gz, gr],
        &[f_int(), f_int(), f_int(), f_int(), f_int(), f_int()],
        sp(),
    )?;
    Ok(GuardedThetaFixture {
        sb,
        gz,
        bt_body,
        bt_nid,
        gg_nid,
        gt_nid,
        live_unit_refs: [zp[3], rp[3], gto[2]],
    })
}

fn assert_trivial_gamma_and_theta_closures(
    m: &mut ZirModule,
    g_ok_n: NodeId,
    ok1: RegionId,
    fx: &GuardedThetaFixture,
) -> TestRes {
    let empty_sub = FastHashMap::default();
    assert!(try_fold_trivial_gamma(m, g_ok_n, IdSpan::new(999, 2), &empty_sub).is_none());
    let ok_brs = match m.nodes.get(g_ok_n).ok_or("g_ok")?.kind {
        NodeKind::Gamma { branches } => branches,
        _ => IdSpan::EMPTY,
    };
    let mut m_gp = m.clone();
    m_gp.regions.get_mut(ok1).ok_or("ok1")?.params.clear();
    assert!(try_fold_trivial_gamma(&m_gp, g_ok_n, ok_brs, &empty_sub).is_none());
    let mut m_gr = m.clone();
    m_gr.regions.get_mut(ok1).ok_or("ok1")?.results.clear();
    assert!(try_fold_trivial_gamma(&m_gr, g_ok_n, ok_brs, &empty_sub).is_none());

    simplify_region_tree(m, fx.sb);
    let empty_uses = FastHashMap::default();
    neutralize_bare_theta_slots(m, fx.sb, fx.bt_nid, RegionId(999), &empty_uses);
    neutralize_bare_theta_slots(m, fx.sb, fx.bt_nid, fx.bt_body, &empty_uses);

    let gg_brs = match m.nodes.get(fx.gg_nid).ok_or("gg")?.kind {
        NodeKind::Gamma { branches } => branches,
        _ => IdSpan::EMPTY,
    };
    let mut unit_uses = FastHashMap::default();
    for v in fx.live_unit_refs {
        unit_uses.insert(v, 1);
    }
    neutralize_guarded_theta_slots(m, fx.sb, fx.gg_nid, gg_brs, &unit_uses);

    let mut m_zr = m.clone();
    m_zr.regions.get_mut(fx.gz).ok_or("gz")?.results.clear();
    neutralize_guarded_theta_slots(&mut m_zr, fx.sb, fx.gg_nid, gg_brs, &unit_uses);
    let mut m_tb = m.clone();
    m_tb.nodes.get_mut(fx.gt_nid).ok_or("gt")?.kind = NodeKind::Theta {
        body: RegionId(999),
    };
    neutralize_guarded_theta_slots(&mut m_tb, fx.sb, fx.gg_nid, gg_brs, &unit_uses);
    let mut m_br = m.clone();
    m_br.region_pool[gg_brs.start as usize] = RegionId(999);
    neutralize_guarded_theta_slots(&mut m_br, fx.sb, fx.gg_nid, gg_brs, &unit_uses);
    Ok(())
}

#[test]
fn hoist_producer_matcher_and_push_tree_guards() -> TestRes {
    let mut b0 = ModuleBuilder::new();
    let p_arr = add_map_or_filter_fn(&mut b0, 610, 2, false)?;
    let c_arr = add_fold_consumer_fn(&mut b0, 611, false, false, 1)?;
    let (_, ab, aps) = b0.begin_function(SymId(612), &[pspec(1, f_arr())], true, sp())?;
    let av = call1(&mut b0, ab, p_arr, aps[0], f_arr())?;
    let cv = call1(&mut b0, ab, c_arr, av, f_int())?;
    b0.set_region_results(ab, &[cv])?;
    let no_rng = CrossFnFuseConfig {
        enable_range_hoist: false,
        ..CrossFnFuseConfig::release()
    };
    let out = fuse_cross_function_collections(&b0.finish(), &Interner::new(), &no_rng)?;
    assert_eq!(
        (
            out.stats.cross_fn_collections_fused,
            out.stats.range_stream_hoists
        ),
        (1, 0)
    );

    let mut b = ModuleBuilder::new();
    let (_, hb, hps) = b.begin_function(
        SymId(613),
        &[pspec(1, f_arr()), pspec(2, f_bool()), pspec(3, f_int())],
        true,
        sp(),
    )?;
    let c0 = c_int(&mut b, hb, 0)?;
    let (am_n, empty) = b.emit_prim(hb, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (add_n, add_v) = b.emit_prim(hb, PrimOp::Add, &[hps[2], c0], f_int(), sp())?;
    let (r_two_th, r_const_th, nop_tb, imp_tb) = emit_theta_region_variants(&mut b, hb, c0)?;
    let (gn_bad, bt_bad) = emit_rejected_producers(&mut b, hb, hps[0], hps[1])?;
    let (vg_nofwd, vg_1br, vg_badbr) = emit_push_tree_gammas(&mut b, hb, hps[0], hps[1], c0)?;
    b.set_region_results(hb, &[add_v])?;
    let m = b.finish();
    validate_module(&m)?;

    assert!(find_sole_theta_only(&m, r_two_th).is_none());
    assert!(find_sole_theta_only(&m, r_const_th).is_some());
    assert!(match_empty_array_make_in(&m, hb, ValueId(999)).is_none());
    assert!(match_empty_array_make_in(&m, hb, hps[0]).is_none());
    assert!(match_empty_array_make_in(&m, r_const_th, empty).is_none());
    assert!(match_empty_array_make_in(&m, hb, add_v).is_none());
    assert_eq!(match_empty_array_make_in(&m, hb, empty), Some(am_n));

    let uses = compute_subtree_uses(&m, &collect_subtree_regions(&m, hb));
    assert!(!validate_producer_body(&m, &uses, imp_tb, 0, &[true]));
    assert!(!validate_producer_body(
        &m,
        &uses,
        RegionId(999),
        0,
        &[true]
    ));
    assert!(!validate_producer_body(&m, &uses, nop_tb, 99, &[true]));
    assert!(!validate_producer_body(&m, &uses, nop_tb, 0, &[true]));
    for nid in [NodeId(999), add_n, gn_bad, bt_bad] {
        assert!(match_array_push_producer(&m, &uses, hb, nid, &[true]).is_none());
    }
    for gv in [vg_nofwd, vg_1br, vg_badbr] {
        let mut u = uses.clone();
        u.insert(hps[0], 1);
        u.insert(gv, 1);
        assert!(verify_linear_push_tree(&m, &u, hb, hps[0], gv, 0).is_none());
    }
    Ok(())
}

fn emit_theta_region_variants(
    b: &mut ModuleBuilder,
    hb: RegionId,
    c0: ValueId,
) -> Result<(RegionId, RegionId, RegionId, RegionId), Box<dyn Error>> {
    let (r2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (t1b, t1p) = b.create_region(RegionKind::ThetaBody, &[pspec(4, f_int())])?;
    let (_, cf1) = b.emit_const(t1b, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(t1b, &[cf1, t1p[0]])?;
    let (_, o1) = b.emit_theta(r2, t1b, &[c0], &[f_int()], sp())?;
    let (t2b, t2p) = b.create_region(RegionKind::ThetaBody, &[pspec(5, f_int())])?;
    let (_, cf2) = b.emit_const(t2b, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(t2b, &[cf2, t2p[0]])?;
    let (_, o2) = b.emit_theta(r2, t2b, &[o1[0]], &[f_int()], sp())?;
    b.set_region_results(r2, &[o2[0]])?;

    let (rc, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let cz = c_int(b, rc, 0)?;
    let (nop_tb, ntp) = b.create_region(RegionKind::ThetaBody, &[pspec(6, f_arr())])?;
    let (_, cfn) = b.emit_const(nop_tb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(nop_tb, &[cfn, ntp[0]])?;
    let (_, empty_rc) = b.emit_prim(hb, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let _ = b.emit_theta(rc, nop_tb, &[empty_rc], &[f_arr()], sp())?;
    let _ = b.emit_return(rc, &[cz], sp())?;
    b.set_region_results(rc, &[cz])?;
    let (_, bt) = b.emit_const(hb, ConstVal::Bool(true), f_bool(), sp())?;
    let _ = b.emit_gamma(hb, bt, &[], &[r2, rc], &[f_int()], sp())?;

    let (imp_tb, itp) = b.create_region(RegionKind::ThetaBody, &[pspec(7, f_int())])?;
    let (_, cfi) = b.emit_const(imp_tb, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, st) = b.emit_prim(imp_tb, PrimOp::StoreOp, &[itp[0], c0], f_int(), sp())?;
    b.set_region_results(imp_tb, &[cfi, st])?;
    let _ = b.emit_theta(hb, imp_tb, &[c0], &[f_int()], sp())?;
    Ok((r2, rc, nop_tb, imp_tb))
}

fn emit_rejected_producers(
    b: &mut ModuleBuilder,
    hb: RegionId,
    arr_p: ValueId,
    pred: ValueId,
) -> Result<(NodeId, NodeId), Box<dyn Error>> {
    let mut es = Vec::new();
    for _ in 0..8 {
        es.push(b.emit_prim(hb, PrimOp::ArrayMake, &[], f_arr(), sp())?.1);
    }
    let gspecs = [
        pspec(10, f_arr()),
        pspec(11, f_arr()),
        pspec(12, f_arr()),
        pspec(13, f_arr()),
        pspec(14, f_arr()),
    ];
    let (gz, zp) = b.create_region(RegionKind::GammaBranch, &gspecs)?;
    b.set_region_results(gz, &[zp[0], zp[1], zp[2], zp[3], es[4], zp[4]])?;
    let (gr, rp) = b.create_region(RegionKind::GammaBranch, &gspecs)?;
    let tspecs = [
        pspec(15, f_arr()),
        pspec(16, f_arr()),
        pspec(17, f_arr()),
        pspec(18, f_arr()),
    ];
    let (gtb, gtp) = b.create_region(RegionKind::ThetaBody, &tspecs)?;
    let (_, gcf) = b.emit_const(gtb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(gtb, &[gcf, gtp[0], gtp[1], gtp[2], gtp[3]])?;
    let (_, gto) = b.emit_theta(
        gr,
        gtb,
        &[rp[2], arr_p, es[4], rp[4]],
        &[f_arr(), f_arr(), f_arr(), f_arr()],
        sp(),
    )?;
    b.set_region_results(gr, &[gto[0], arr_p, gto[0], gto[1], gto[2], gto[3]])?;
    let (gn_bad, ggo) = b.emit_gamma(
        hb,
        pred,
        &[es[0], es[1], es[2], es[3], es[5]],
        &[gz, gr],
        &[f_arr(), f_arr(), f_arr(), f_arr(), f_arr(), f_arr()],
        sp(),
    )?;
    for &v in &ggo[1..] {
        let _ = b.emit_prim(hb, PrimOp::ArrayLen, &[v], f_int(), sp())?;
    }
    let _ = b.emit_prim(hb, PrimOp::ArrayLen, &[es[4]], f_int(), sp())?;

    let (btb, btp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(20, f_arr()), pspec(21, f_arr()), pspec(22, f_arr())],
    )?;
    let (_, bcf) = b.emit_const(btb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(btb, &[bcf, btp[0], btp[1], btp[2]])?;
    let (bt_bad, bto) = b.emit_theta(
        hb,
        btb,
        &[arr_p, es[6], es[7]],
        &[f_arr(), f_arr(), f_arr()],
        sp(),
    )?;
    let _ = b.emit_prim(hb, PrimOp::ArrayLen, &[es[6]], f_int(), sp())?;
    let _ = b.emit_prim(hb, PrimOp::ArrayLen, &[bto[1]], f_int(), sp())?;
    let _ = b.emit_prim(hb, PrimOp::ArrayLen, &[bto[2]], f_int(), sp())?;
    Ok((gn_bad, bt_bad))
}

fn emit_push_tree_gammas(
    b: &mut ModuleBuilder,
    hb: RegionId,
    arr_p: ValueId,
    pred: ValueId,
    c0: ValueId,
) -> Result<(ValueId, ValueId, ValueId), Box<dyn Error>> {
    let (nf0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(nf0, &[arr_p])?;
    let (nf1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(nf1, &[arr_p])?;
    let (_, g_nf) = b.emit_gamma(hb, pred, &[], &[nf0, nf1], &[f_arr()], sp())?;

    let (ob0, op0) = b.create_region(RegionKind::GammaBranch, &[pspec(25, f_arr())])?;
    b.set_region_results(ob0, &[op0[0]])?;
    let (_, g_1br) = b.emit_gamma(hb, pred, &[arr_p], &[ob0], &[f_arr()], sp())?;

    let (bb0, bp0) = b.create_region(RegionKind::GammaBranch, &[pspec(26, f_arr())])?;
    let (_, pushed) = b.emit_prim(bb0, PrimOp::ArrayPush, &[bp0[0], c0], f_arr(), sp())?;
    b.set_region_results(bb0, &[pushed])?;
    let (bb1, _) = b.create_region(RegionKind::GammaBranch, &[pspec(26, f_arr())])?;
    b.set_region_results(bb1, &[arr_p])?;
    let (_, g_bad) = b.emit_gamma(hb, pred, &[arr_p], &[bb0, bb1], &[f_arr()], sp())?;
    Ok((g_nf[0], g_1br[0], g_bad[0]))
}
