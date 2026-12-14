//! Surgical branch-closure unit tests for [`super::clone`], [`super::role_scan`],
//! and [`super::hoist_range`] scalarization/pre-guard paths (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::builder::{ModuleBuilder, ParamSpec};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, NodeId, NodeKind, PortOp, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType, validate_module,
};

use super::CollectionRole;
use super::clone::{
    clone_region_nodes_full, clone_single_node_full, collect_subtree_regions, compute_subtree_uses,
    topo_reorder_region_nodes,
};
use super::hoist_range::{
    collect_exclusive_range_gets, match_consumer_pre_guard, try_scalarize_range_for,
    verify_mid_inside_cons_body,
};
use super::role_scan::{
    is_local_loop_consumer, param_is_exclusively_consumed, value_is_fresh_collection,
    verify_local_len_exclusivity,
};
use super::simplify::set_node_input_at;
use super::tests::{TestRes, c_int, f_arr, f_bool, f_int, pspec, sp};
use super::tests_cov_a::emit_local_sum_loop;

struct RangeSlotHandles {
    rb: RegionId,
    bz: RegionId,
    tb: RegionId,
    gn: NodeId,
    rng_n: NodeId,
    rlen_n: NodeId,
    th_n: NodeId,
    pz: ValueId,
    pr: ValueId,
    tout_v: ValueId,
}

fn make_port_subregion(
    b: &mut ModuleBuilder,
    kind: RegionKind,
    params: &[ParamSpec],
) -> Result<RegionId, Box<dyn Error>> {
    let f_unit = EdgeFact::typed(ZirType::Unit);
    let st_f = EdgeFact::typed(ZirType::State(SymId(9)));
    let (rid, _) = b.create_region(kind, params)?;
    let (_, uv) = b.emit_const(rid, ConstVal::Unit, f_unit, sp())?;
    let _ = b.emit_port_call(rid, SymId(9), PortOp::Sync, &[uv], &[st_f], sp())?;
    if kind == RegionKind::ThetaBody {
        let (_, cf) = b.emit_const(rid, ConstVal::Bool(false), f_bool(), sp())?;
        b.set_region_results(rid, &[cf, uv])?;
    } else {
        b.set_region_results(rid, &[uv])?;
    }
    Ok(rid)
}

fn emit_unit_else_case(
    b: &mut ModuleBuilder,
    fb: RegionId,
    top_u: ValueId,
    atom_id: u32,
    (bad_body, bad_arm, bad_def): (bool, bool, bool),
) -> Result<NodeId, Box<dyn Error>> {
    let f_unit = EdgeFact::typed(ZirType::Unit);
    let h_spec = [pspec(3, EdgeFact::unknown())];
    let eb = if bad_body {
        make_port_subregion(b, RegionKind::ElseBody, &[])?
    } else {
        let (r, _) = b.create_region(RegionKind::ElseBody, &[])?;
        b.set_region_results(r, &[top_u])?;
        r
    };
    let hb = if bad_arm {
        make_port_subregion(b, RegionKind::ElseHandler, &h_spec)?
    } else {
        let (r, _) = b.create_region(RegionKind::ElseHandler, &h_spec)?;
        b.set_region_results(r, &[top_u])?;
        r
    };
    let def_arm = if bad_def {
        Some(make_port_subregion(b, RegionKind::ElseHandler, &h_spec)?)
    } else {
        None
    };
    let arm = [ElseArm {
        atom: SymId(atom_id),
        handler: hb,
    }];
    Ok(
        b.emit_else_handle(fb, eb, &arm, def_arm, &[], &[f_unit], sp())?
            .0,
    )
}

#[test]
fn clone_nested_failures_and_topo_cycle_guard() -> TestRes {
    let f_unit = EdgeFact::typed(ZirType::Unit);
    let mut b = ModuleBuilder::new();
    let (_, fb, _) = b.begin_function(SymId(640), &[pspec(1, f_int())], true, sp())?;
    let (_, top_u) = b.emit_const(fb, ConstVal::Unit, f_unit.clone(), sp())?;
    let (_, bt) = b.emit_const(fb, ConstVal::Bool(true), f_bool(), sp())?;

    let th_r = make_port_subregion(&mut b, RegionKind::ThetaBody, &[pspec(2, f_unit.clone())])?;
    let (th_n, _) = b.emit_theta(fb, th_r, &[top_u], std::slice::from_ref(&f_unit), sp())?;
    let lam_r = make_port_subregion(&mut b, RegionKind::Lambda, &[])?;
    let (lam_n, _) = b.emit_lambda(fb, lam_r, 0, 1, &[], EdgeFact::unknown(), sp())?;
    let gm_r = make_port_subregion(&mut b, RegionKind::GammaBranch, &[])?;
    let (gm_n, _) = b.emit_gamma(fb, bt, &[], &[gm_r], &[f_unit], sp())?;

    let eh_body_n = emit_unit_else_case(&mut b, fb, top_u, 1, (true, false, false))?;
    let eh_arm_n = emit_unit_else_case(&mut b, fb, top_u, 2, (false, true, false))?;
    let eh_def_n = emit_unit_else_case(&mut b, fb, top_u, 3, (false, false, true))?;

    let (_, lp_b, _) = b.begin_function(SymId(641), &[pspec(1, f_int())], false, sp())?;
    let (_, lpv) = b.emit_load_param(lp_b, 0, f_int(), sp())?;
    let (n0, v0) = b.emit_prim(lp_b, PrimOp::Add, &[lpv, lpv], f_int(), sp())?;
    let (_, v1) = b.emit_prim(lp_b, PrimOp::Add, &[v0, lpv], f_int(), sp())?;
    b.set_region_results(lp_b, &[v1])?;
    let mut m = b.finish();

    for nid in [
        NodeId(999),
        th_n,
        lam_n,
        gm_n,
        eh_body_n,
        eh_arm_n,
        eh_def_n,
    ] {
        assert!(
            clone_single_node_full(&mut m.clone(), nid, fb, &mut FastHashMap::default()).is_none()
        );
    }
    assert!(
        clone_region_nodes_full(
            &mut m.clone(),
            lp_b,
            fb,
            true,
            &[],
            &mut FastHashMap::default()
        )
        .is_some()
    );
    set_node_input_at(&mut m, n0, 0, v1);
    topo_reorder_region_nodes(&mut m, lp_b);
    Ok(())
}

#[test]
fn role_scan_fresh_theta_bounds_and_len_exclusivity_edges() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (noop_fn, nb, nps) = b.begin_function(
        SymId(650),
        &[pspec(1, f_int()), pspec(2, f_arr())],
        false,
        sp(),
    )?;
    b.set_region_results(nb, &[nps[0]])?;

    let (_, rsb, rsps) = b.begin_function(
        SymId(651),
        &[pspec(1, f_arr()), pspec(2, f_bool())],
        true,
        sp(),
    )?;
    let c0 = c_int(&mut b, rsb, 0)?;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb0, &[rsps[0]])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, pscan) = b.emit_prim(gb1, PrimOp::PrefixScan, &[rsps[0], c0, c0], f_arr(), sp())?;
    b.set_region_results(gb1, &[pscan])?;
    let (_, g_param_init) = b.emit_gamma(rsb, rsps[1], &[], &[gb0, gb1], &[f_arr()], sp())?;

    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(3, f_int()), pspec(4, f_arr())],
    )?;
    let _ = b.emit_prim(tb, PrimOp::ArrayGet, &[tp[1], tp[0]], f_int(), sp())?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb, &[cf, tp[0], tp[1]])?;
    let (th_n, tho) = b.emit_theta(rsb, tb, &[c0, rsps[0]], &[f_int(), f_arr()], sp())?;

    let (sb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (sib_add_n, sib_s) = b.emit_prim(sb0, PrimOp::Add, &[c0, c0], f_int(), sp())?;
    b.set_region_results(sb0, &[sib_s])?;
    let (sb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(sb1, &[c0])?;
    let _ = b.emit_gamma(rsb, rsps[1], &[], &[sb0, sb1], &[f_int()], sp())?;
    let (not_n, _) = b.emit_prim(rsb, PrimOp::Not, &[rsps[1]], f_bool(), sp())?;
    let lp = emit_local_sum_loop(&mut b, rsb, rsps[0], false)?;
    let (_, ap_out) = b.emit_apply(
        rsb,
        ApplyTarget::Direct(noop_fn),
        &[lp.res, rsps[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(rsb, &[ap_out[0]])?;
    let m = b.finish();
    validate_module(&m)?;

    assert!(!value_is_fresh_collection(&m, g_param_init[0], 0));
    assert!(is_local_loop_consumer(&m, th_n, rsps[0]));
    assert!(!param_is_exclusively_consumed(
        &m,
        rsb,
        &[RegionId(999)],
        0,
        rsps[0],
        &[]
    ));
    assert!(!param_is_exclusively_consumed(
        &m,
        rsb,
        &collect_subtree_regions(&m, rsb),
        0,
        rsps[0],
        &[CollectionRole::None, CollectionRole::None],
    ));
    assert_role_scan_theta_and_len_mutations(&m, (rsb, tb), (th_n, sib_add_n, not_n), tho[1], &lp)
}

fn assert_role_scan_theta_and_len_mutations(
    m: &ZirModule,
    (rsb, tb): (RegionId, RegionId),
    (th_n, sib_add_n, not_n): (NodeId, NodeId, NodeId),
    th_arr_out: ValueId,
    lp: &super::tests_cov_a::LocalSumLoop,
) -> TestRes {
    let mut m_trunc = m.clone();
    m_trunc.regions.get_mut(tb).ok_or("tb")?.results.truncate(1);
    assert!(!value_is_fresh_collection(&m_trunc, th_arr_out, 0));
    let mut m_bad_b = m.clone();
    m_bad_b.nodes.get_mut(th_n).ok_or("th")?.kind = NodeKind::Theta {
        body: RegionId(999),
    };
    assert!(!value_is_fresh_collection(&m_bad_b, th_arr_out, 0));

    let mut regs = collect_subtree_regions(m, rsb);
    regs.push(RegionId(999));
    assert!(verify_local_len_exclusivity(
        m,
        &regs,
        rsb,
        &[lp.len_nid],
        &[lp.loop_nid]
    ));
    assert!(!verify_local_len_exclusivity(
        m,
        &regs,
        rsb,
        &[NodeId(999)],
        &[lp.loop_nid]
    ));
    for (nid, kv) in [
        (sib_add_n, lp.len_v),
        (sib_add_n, lp.cmp_v),
        (not_n, lp.cmp_v),
    ] {
        let mut mc = m.clone();
        set_node_input_at(&mut mc, nid, 0, kv);
        assert!(!verify_local_len_exclusivity(
            &mc,
            &regs,
            rsb,
            &[lp.len_nid],
            &[lp.loop_nid]
        ));
    }
    Ok(())
}

#[test]
fn hoist_range_slot_rejections_pre_guard_and_gamma_aliases() -> TestRes {
    let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let (_, rb, rps) = b.begin_function(
        SymId(700),
        &[pspec(1, f_int()), pspec(2, f_arr())],
        true,
        sp(),
    )?;
    let (c0, c1) = (c_int(&mut b, rb, 0)?, c_int(&mut b, rb, 1)?);
    let (_, alen) = b.emit_prim(rb, PrimOp::ArrayLen, &[rps[1]], f_int(), sp())?;
    let (_, lt_c1) = b.emit_prim(rb, PrimOp::Lt, &[c1, alen], f_bool(), sp())?;
    let (_, gt_c1) = b.emit_prim(rb, PrimOp::Gt, &[alen, c1], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, lt_parent_len) = b.emit_prim(eb, PrimOp::Lt, &[c0, alen], f_bool(), sp())?;
    b.set_region_results(eb, &[lt_parent_len])?;
    let (hb, _) = b.create_region(RegionKind::ElseHandler, &[pspec(3, EdgeFact::unknown())])?;
    let (_, bt) = b.emit_const(hb, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(hb, &[bt])?;
    let _ = b.emit_else_handle(
        rb,
        eb,
        &[ElseArm {
            atom: SymId(77),
            handler: hb,
        }],
        None,
        &[],
        &[f_bool()],
        sp(),
    )?;

    let (rng_n, rng) = b.emit_prim(
        rb,
        PrimOp::RangeMake { inclusive: false },
        &[c0, rps[0]],
        f_rng.clone(),
        sp(),
    )?;
    let (rlen_n, rlen) = b.emit_prim(rb, PrimOp::RangeLen, &[rng], f_int(), sp())?;
    let (_, gt0) = b.emit_prim(rb, PrimOp::Lt, &[c0, rlen], f_bool(), sp())?;
    let specs = [pspec(4, f_int()), pspec(5, f_rng.clone())];
    let (bz, pzb) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(bz, &[pzb[0]])?;
    let (br, prb) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (tb, tpb) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (_, rg) = b.emit_prim(tb, PrimOp::RangeGet, &[tpb[1], tpb[0]], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[rg, rps[0]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, rg, tpb[1]])?;
    let (th_n, touts) = b.emit_theta(br, tb, &prb, &[f_int(), f_rng], sp())?;
    b.set_region_results(br, &[touts[0]])?;
    let (gn, gouts) = b.emit_gamma(rb, gt0, &[c0, rng], &[bz, br], &[f_int()], sp())?;
    b.set_region_results(rb, &[gouts[0]])?;
    let m = b.finish();
    validate_module(&m)?;

    assert!(collect_exclusive_range_gets(&m, RegionId(999), rng).is_none());
    assert!(match_consumer_pre_guard(&m, rb, rps[1], lt_c1).is_none());
    assert!(match_consumer_pre_guard(&m, rb, rps[1], gt_c1).is_none());
    assert!(match_consumer_pre_guard(&m, eb, rps[1], lt_parent_len).is_none());
    assert_range_slot_and_alias_negatives(
        &m,
        &RangeSlotHandles {
            rb,
            bz,
            tb,
            gn,
            rng_n,
            rlen_n,
            th_n,
            pz: pzb[1],
            pr: prb[1],
            tout_v: touts[1],
        },
    )
}

fn assert_range_slot_and_alias_negatives(m: &ZirModule, h: &RangeSlotHandles) -> TestRes {
    let uses = compute_subtree_uses(m, &collect_subtree_regions(m, h.rb));
    let mut sub = FastHashMap::default();
    for (vid, cnt) in [(h.pz, 1), (h.pr, 2), (h.tout_v, 1)] {
        let mut u = uses.clone();
        u.insert(vid, cnt);
        assert!(try_scalarize_range_for(&mut m.clone(), h.rb, h.gn, &u, &mut sub).is_none());
    }
    let mut m_tb = m.clone();
    m_tb.regions.get_mut(h.tb).ok_or("tb")?.results[2] = h.pz;
    assert!(try_scalarize_range_for(&mut m_tb, h.rb, h.gn, &uses, &mut sub).is_none());
    let mut m_nl = m.clone();
    m_nl.regions
        .get_mut(h.rb)
        .ok_or("rb")?
        .nodes
        .retain(|&n| n != h.rlen_n);
    assert!(try_scalarize_range_for(&mut m_nl, h.rb, h.gn, &uses, &mut sub).is_none());
    let mut m_nt = m.clone();
    set_node_input_at(&mut m_nt, h.th_n, 1, h.pz);
    assert!(try_scalarize_range_for(&mut m_nt, h.rb, h.gn, &uses, &mut sub).is_none());
    let mut m_rg = m.clone();
    m_rg.nodes.get_mut(h.rng_n).ok_or("rng")?.region = h.bz;
    assert!(try_scalarize_range_for(&mut m_rg, h.rb, h.gn, &uses, &mut sub).is_none());
    assert!(try_scalarize_range_for(&mut m.clone(), h.rb, h.gn, &uses, &mut sub).is_some());

    let mut b2 = ModuleBuilder::new();
    let (_, cb, cps) = b2.begin_function(
        SymId(701),
        &[pspec(1, f_arr()), pspec(2, f_bool())],
        true,
        sp(),
    )?;
    let z0 = c_int(&mut b2, cb, 0)?;
    let (gb0, gp0) = b2.create_region(RegionKind::GammaBranch, &[pspec(3, f_arr())])?;
    let (_, l0) = b2.emit_prim(gb0, PrimOp::ArrayLen, &[gp0[0]], f_int(), sp())?;
    b2.set_region_results(gb0, &[l0])?;
    let (gb1, gp1) = b2.create_region(RegionKind::GammaBranch, &[pspec(3, f_arr())])?;
    let (ap_n, ap_v) = b2.emit_prim(gb1, PrimOp::ArrayPush, &[gp1[0], z0], f_arr(), sp())?;
    let (_, l1) = b2.emit_prim(gb1, PrimOp::ArrayLen, &[ap_v], f_int(), sp())?;
    b2.set_region_results(gb1, &[l1])?;
    let (_, go) = b2.emit_gamma(cb, cps[1], &[cps[0]], &[gb0, gb1], &[f_int()], sp())?;
    b2.set_region_results(cb, &[go[0]])?;
    let m2 = b2.finish();
    validate_module(&m2)?;
    let aliases: FastHashSet<ValueId> = [cps[0]].into_iter().collect();
    let empty_set = FastHashSet::default();
    assert!(!verify_mid_inside_cons_body(
        &m2,
        RegionId(999),
        &aliases,
        &empty_set
    ));
    assert!(!verify_mid_inside_cons_body(&m2, cb, &aliases, &empty_set));
    let allow_ap: FastHashSet<NodeId> = [ap_n].into_iter().collect();
    assert!(verify_mid_inside_cons_body(&m2, cb, &aliases, &allow_ap));
    Ok(())
}
