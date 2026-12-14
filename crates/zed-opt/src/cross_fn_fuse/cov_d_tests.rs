//! Comprehensive unit tests covering [`super::sites`], [`super::clone`],
//! [`super::hoist_range`] ownership, and [`super::hoist_consumer`] header guards
//! (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, KeyPath, KeyStep,
    LineageTransform, NodeId, OriginDescriptor, ParBoolOp, PortOp, PrimOp, RegionId, RegionKind,
    ValueId, ValueKeyPath, ZirModule, ZirType, validate_module,
};

use super::clone::{
    clone_func_body_detached, clone_sub_region_full, collect_subtree_regions, compute_subtree_uses,
    const_bool_of, const_i64_of, sanitize_cloned_fact, topo_reorder_region_nodes,
};
use super::hoist::{ArrayPushProducer, GuardedOuter};
use super::hoist_consumer::match_counted_stream_consumer;
use super::hoist_range::{collect_exclusive_consumers, verify_mid_inside_cons_body};
use super::lower::{build_inlined_candidate, map_body_clone_ids};
use super::simplify::set_node_input_at;
use super::tests::{
    TestRes, add_fold_consumer_fn, add_map_or_filter_fn, c_int, call1, f_arr, f_bool, f_int, pspec,
    sp,
};
use super::{CrossFnFuseConfig, fuse_cross_function_collections};

#[test]
fn sites_cryptosafe_parbool_escapes_and_horiz_flags() -> TestRes {
    let interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let prod = add_map_or_filter_fn(&mut b, 140, 2, false)?;
    let filt = add_map_or_filter_fn(&mut b, 141, 1, true)?;
    let cons = add_fold_consumer_fn(&mut b, 142, false, false, 1)?;
    let (id_fn, id_b, id_ps) = b.begin_function(SymId(143), &[pspec(1, f_int())], false, sp())?;
    b.set_region_results(id_b, &[id_ps[0]])?;
    let (cons2, c2_b, c2ps) = b.begin_function(
        SymId(144),
        &[pspec(1, f_arr()), pspec(2, f_arr())],
        false,
        sp(),
    )?;
    let c2v = call1(&mut b, c2_b, cons, c2ps[0], f_int())?;
    b.set_region_results(c2_b, &[c2v])?;

    let (cs_caller, cs_b, cs_ps) =
        b.begin_function(SymId(145), &[pspec(1, f_arr())], true, sp())?;
    b.record_cryptosafe(cs_caller);
    let cp = call1(&mut b, cs_b, prod, cs_ps[0], f_arr())?;
    let cc = call1(&mut b, cs_b, cons, cp, f_int())?;
    let cid = call1(&mut b, cs_b, id_fn, cc, f_int())?;
    b.set_region_results(cs_b, &[cid])?;

    let (_, par_b, pps) = b.begin_function(SymId(146), &[pspec(1, f_arr())], true, sp())?;
    let (pb0, pbp0) = b.create_region(RegionKind::ParBoolBranch, &[pspec(2, f_arr())])?;
    let ppv = call1(&mut b, pb0, prod, pbp0[0], f_arr())?;
    let pcv = call1(&mut b, pb0, cons, ppv, f_int())?;
    let pz0 = c_int(&mut b, pb0, 0)?;
    let (_, pcmp) = b.emit_prim(pb0, PrimOp::Gt, &[pcv, pz0], f_bool(), sp())?;
    b.set_region_results(pb0, &[pcmp])?;
    let (pb1, _) = b.create_region(RegionKind::ParBoolBranch, &[pspec(2, f_arr())])?;
    let (_, pbt) = b.emit_const(pb1, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(pb1, &[pbt])?;
    let (_, pb_out) = b.emit_par_bool(
        par_b,
        ParBoolOp::And,
        true,
        &[pps[0]],
        &[pb0, pb1],
        f_bool(),
        sp(),
    )?;
    b.set_region_results(par_b, &[pb_out])?;

    let mix_b = add_escape_and_horiz_callers(&mut b, prod, filt, cons, cons2)?;
    let mut m = b.finish();
    validate_module(&m)?;

    let cfg = CrossFnFuseConfig::release();
    let no_h = CrossFnFuseConfig {
        enable_horizontal: false,
        ..cfg
    };
    let out_no_h = fuse_cross_function_collections(&m, &interner, &no_h)?;
    assert_eq!(out_no_h.stats.cross_fn_collections_fused, 1);
    assert!(out_no_h.stats.skipped_cryptosafe >= 3 && out_no_h.stats.skipped_escaping >= 4);
    for cap_cfg in [
        CrossFnFuseConfig {
            max_module_growth: Some(10),
            ..cfg
        },
        CrossFnFuseConfig {
            max_callee_nodes: 3,
            ..cfg
        },
    ] {
        assert!(
            fuse_cross_function_collections(&m, &interner, &cap_cfg)?
                .stats
                .skipped_budget
                >= 1
        );
    }
    assert!(build_inlined_candidate(&mut m, par_b, &[]).is_none());
    assert!(map_body_clone_ids(&m, mix_b, cs_b).is_none());
    Ok(())
}

fn add_escape_and_horiz_callers(
    b: &mut ModuleBuilder,
    prod: FuncId,
    filt: FuncId,
    cons: FuncId,
    cons2: FuncId,
) -> Result<RegionId, Box<dyn Error>> {
    let (_, mix_b, mps) = b.begin_function(SymId(147), &[pspec(1, f_arr())], true, sp())?;
    let (_, bt) = b.emit_const(mix_b, ConstVal::Bool(true), f_bool(), sp())?;
    let p_cap = call1(b, mix_b, prod, mps[0], f_arr())?;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ig0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let igz0 = c_int(b, ig0, 0)?;
    let (_, ig_push) = b.emit_prim(ig0, PrimOp::ArrayPush, &[p_cap, igz0], f_arr(), sp())?;
    let (_, igl0) = b.emit_prim(ig0, PrimOp::ArrayLen, &[ig_push], f_int(), sp())?;
    b.set_region_results(ig0, &[igl0])?;
    let (ig1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let igz1 = c_int(b, ig1, 0)?;
    b.set_region_results(ig1, &[igz1])?;
    let (_, igv) = b.emit_gamma(gb0, bt, &[], &[ig0, ig1], &[f_int()], sp())?;
    b.set_region_results(gb0, &[igv[0]])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let gbz1 = c_int(b, gb1, 0)?;
    b.set_region_results(gb1, &[gbz1])?;
    let (_, gout1) = b.emit_gamma(mix_b, bt, &[], &[gb0, gb1], &[f_int()], sp())?;

    let p_res_cap = call1(b, mix_b, prod, mps[0], f_arr())?;
    let (rb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let p_in_br = call1(b, rb0, prod, mps[0], f_arr())?;
    b.set_region_results(rb0, &[p_in_br])?;
    let (rb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(rb1, &[p_res_cap])?;
    let (_, rgout) = b.emit_gamma(mix_b, bt, &[], &[rb0, rb1], &[f_arr()], sp())?;
    let (_, rlen) = b.emit_prim(mix_b, PrimOp::ArrayLen, &[rgout[0]], f_int(), sp())?;
    let p_slot = call1(b, mix_b, prod, mps[0], f_arr())?;
    let (_, slot_out) = b.emit_apply(
        mix_b,
        ApplyTarget::Direct(cons2),
        &[mps[0], p_slot],
        &[f_int()],
        sp(),
    )?;
    let (_, s1) = b.emit_prim(mix_b, PrimOp::Add, &[gout1[0], rlen], f_int(), sp())?;
    let (_, s2) = b.emit_prim(mix_b, PrimOp::Add, &[s1, slot_out[0]], f_int(), sp())?;
    b.set_region_results(mix_b, &[s2])?;

    let (_, hb, hps) = b.begin_function(SymId(148), &[pspec(1, f_arr())], true, sp())?;
    let m1 = call1(b, hb, prod, hps[0], f_arr())?;
    let m2 = call1(b, hb, filt, m1, f_arr())?;
    let (c1, c2) = (
        call1(b, hb, cons, m2, f_int())?,
        call1(b, hb, cons, m2, f_int())?,
    );
    let h1 = call1(b, hb, prod, hps[0], f_arr())?;
    let (hc1, hc2) = (
        call1(b, hb, cons, h1, f_int())?,
        call1(b, hb, cons, h1, f_int())?,
    );
    let (_, hs1) = b.emit_prim(hb, PrimOp::Add, &[c1, c2], f_int(), sp())?;
    let (_, hs2) = b.emit_prim(hb, PrimOp::Add, &[hc1, hc2], f_int(), sp())?;
    let (_, htot) = b.emit_prim(hb, PrimOp::Add, &[hs1, hs2], f_int(), sp())?;
    b.set_region_results(hb, &[htot])?;
    Ok(mix_b)
}

#[test]
fn clone_aliasing_else_default_port_and_topo_reorder() -> TestRes {
    assert_eq!(sanitize_cloned_fact(None).alias, AliasClass::Unknown);
    let (mut unique_f, mut reg_f) = (f_arr(), f_arr());
    unique_f.alias = AliasClass::Unique;
    reg_f.alias = AliasClass::Region(RegionId(0));
    assert_eq!(
        sanitize_cloned_fact(Some(&unique_f)).alias,
        AliasClass::Unknown
    );
    assert_eq!(
        sanitize_cloned_fact(Some(&reg_f)).alias,
        AliasClass::Unknown
    );

    let mut b = ModuleBuilder::new();
    let (_, fbody, fps) = b.begin_function(
        SymId(150),
        &[pspec(1, f_int()), pspec(2, f_bool())],
        true,
        sp(),
    )?;
    let (_, lp) = b.emit_load_param(fbody, 0, f_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb, &[lp])?;
    let (hb, _) = b.create_region(RegionKind::ElseHandler, &[pspec(3, EdgeFact::unknown())])?;
    b.set_region_results(hb, &[fps[0]])?;
    let (db, _) = b.create_region(RegionKind::ElseHandler, &[pspec(4, EdgeFact::unknown())])?;
    b.set_region_results(db, &[fps[0]])?;
    let arm = ElseArm {
        atom: SymId(55),
        handler: hb,
    };
    let (eh_n, eh_v) = b.emit_else_handle(fbody, eb, &[arm], Some(db), &[], &[f_int()], sp())?;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (gn, gv) = b.emit_gamma(fbody, fps[1], &[], &[gb0, gb1], &[f_int()], sp())?;
    let (late_n, late_v) = b.emit_prim(fbody, PrimOp::Add, &[eh_v[0], fps[0]], f_int(), sp())?;
    b.set_region_results(gb0, &[late_v])?;
    let (_, gb1_sum) = b.emit_prim(gb1, PrimOp::Add, &[late_v, fps[0]], f_int(), sp())?;
    b.set_region_results(gb1, &[gb1_sum])?;
    b.attach_keypath(ValueKeyPath::derived(
        gv[0],
        fps[0],
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(late_v)]),
        OriginDescriptor::synthetic(),
    ))?;
    b.set_region_results(fbody, &[gv[0]])?;
    let _ = b.emit_return(fbody, &[gv[0]], sp())?;

    let (_, pbody, _) = b.begin_function(SymId(151), &[], false, sp())?;
    let (_, u_v) = b.emit_const(pbody, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
    let st_f = EdgeFact::typed(ZirType::State(SymId(9)));
    let _ = b.emit_port_call(pbody, SymId(9), PortOp::Sync, &[u_v], &[st_f], sp())?;
    b.set_region_results(pbody, &[u_v])?;

    let mut m = b.finish();
    assert_clone_consts_and_reorder(
        &mut m,
        (fbody, gb0, pbody),
        (fps[0], fps[1], u_v, late_v),
        (eh_n, late_n, gn),
    )
}

fn assert_clone_consts_and_reorder(
    m: &mut ZirModule,
    (fbody, gb0, pbody): (RegionId, RegionId, RegionId),
    (fp0, fp1, u_v, late_v): (ValueId, ValueId, ValueId, ValueId),
    (eh_n, late_n, gn): (NodeId, NodeId, NodeId),
) -> TestRes {
    for v in [fp1, u_v, late_v] {
        assert!(const_bool_of(m, v).is_none());
    }
    for v in [fp0, u_v, late_v] {
        assert!(const_i64_of(m, v).is_none());
    }
    assert!(clone_func_body_detached(m, gb0).is_none());
    assert!(clone_func_body_detached(m, RegionId(999)).is_none());
    assert!(clone_sub_region_full(&mut m.clone(), pbody, &FastHashMap::default()).is_none());

    topo_reorder_region_nodes(m, gb0);
    topo_reorder_region_nodes(m, fbody);
    validate_module(m)?;
    let nodes = &m.regions.get(fbody).ok_or("fbody")?.nodes;
    let pos = |t: NodeId| nodes.iter().position(|&n| n == t);
    assert!(pos(eh_n) < pos(late_n) && pos(late_n) < pos(gn));
    let cloned = clone_func_body_detached(m, fbody).ok_or("clone")?;
    assert!(compute_subtree_uses(m, &collect_subtree_regions(m, cloned))[&late_v] >= 1);
    Ok(())
}

#[test]
fn hoist_range_exclusive_ownership_and_consumer_header_guards() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, ob, ops) = b.begin_function(SymId(301), &[pspec(1, f_int())], true, sp())?;
    let (c0, c1) = (c_int(&mut b, ob, 0)?, c_int(&mut b, ob, 1)?);
    let (_, gt_n) = b.emit_prim(ob, PrimOp::Lt, &[c0, ops[0]], f_bool(), sp())?;
    let (init_n, empty) = b.emit_prim(ob, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let (pz, pzp) = b.create_region(RegionKind::GammaBranch, &[pspec(2, f_arr())])?;
    b.set_region_results(pz, &[pzp[0], c0])?;
    let (pr, prp) = b.create_region(RegionKind::GammaBranch, &[pspec(2, f_arr())])?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(3, f_int()), pspec(4, f_arr())],
    )?;
    let (_, pushed) = b.emit_prim(ptb, PrimOp::ArrayPush, &[ptp[1], ptp[0]], f_arr(), sp())?;
    let o1 = c_int(&mut b, ptb, 1)?;
    let (_, pni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], o1], f_int(), sp())?;
    let (_, pcont) = b.emit_prim(ptb, PrimOp::Lt, &[pni, ops[0]], f_bool(), sp())?;
    b.set_region_results(ptb, &[pcont, pni, pushed])?;
    let (pt_n, pt_o) = b.emit_theta(pr, ptb, &[c0, prp[0]], &[f_int(), f_arr()], sp())?;
    b.set_region_results(pr, &[pt_o[1], c1])?;
    let (gn, go) = b.emit_gamma(ob, gt_n, &[empty], &[pz, pr], &[f_arr(), f_int()], sp())?;
    let (mid, side) = (go[0], go[1]);
    let (dep_n, dep_init) = b.emit_prim(ob, PrimOp::Add, &[side, c1], f_int(), sp())?;
    let (cr, ctb, ag_n, cg_n, (len_v, cmp_v, tp_mid, t0_v)) =
        emit_ownership_consumer(&mut b, ob, mid, c0, dep_init)?;
    let m = b.finish();
    validate_module(&m)?;

    assert_ownership_and_header_negatives(
        m,
        OwnershipFixture {
            ob,
            pz,
            pr,
            ptb,
            cr,
            ctb,
            gn,
            init_n,
            pt_n,
            dep_n,
            ag_n,
            cg_n,
            mid,
            len_v,
            cmp_v,
            dep_init,
            c1,
            tp_mid,
            t0_v,
        },
    )
}

type ConsumerHandles = (
    RegionId,
    RegionId,
    NodeId,
    NodeId,
    (ValueId, ValueId, ValueId, ValueId),
);

fn emit_ownership_consumer(
    b: &mut ModuleBuilder,
    ob: RegionId,
    mid: ValueId,
    c0: ValueId,
    dep_init: ValueId,
) -> Result<ConsumerHandles, Box<dyn Error>> {
    let (_, len_v) = b.emit_prim(ob, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
    let (_, cmp_v) = b.emit_prim(ob, PrimOp::Lt, &[c0, len_v], f_bool(), sp())?;
    let cspecs = [
        pspec(5, f_int()),
        pspec(6, f_int()),
        pspec(7, f_arr()),
        pspec(8, f_int()),
    ];
    let (cz, czp) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    b.set_region_results(cz, &[czp[3]])?;
    let (cr, crp) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    let (ctb, ctp) = b.create_region(RegionKind::ThetaBody, &cspecs)?;
    let (ag_n, el) = b.emit_prim(ctb, PrimOp::ArrayGet, &[ctp[2], ctp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(ctb, PrimOp::Add, &[ctp[3], el], f_int(), sp())?;
    let c1b = c_int(b, ctb, 1)?;
    let (_, cni) = b.emit_prim(ctb, PrimOp::Add, &[ctp[0], c1b], f_int(), sp())?;
    let (_, ccont) = b.emit_prim(ctb, PrimOp::Lt, &[cni, ctp[1]], f_bool(), sp())?;
    b.set_region_results(ctb, &[ccont, cni, ctp[1], ctp[2], na])?;
    let (_, ct_o) = b.emit_theta(cr, ctb, &crp, &[f_int(), f_int(), f_arr(), f_int()], sp())?;
    b.set_region_results(cr, &[ct_o[3]])?;
    let (cg_n, cg_o) = b.emit_gamma(
        ob,
        cmp_v,
        &[c0, len_v, mid, c0],
        &[cz, cr],
        &[f_int()],
        sp(),
    )?;
    let (_, ret_v) = b.emit_prim(ob, PrimOp::Add, &[cg_o[0], dep_init], f_int(), sp())?;
    b.set_region_results(ob, &[ret_v])?;
    Ok((cr, ctb, ag_n, cg_n, (len_v, cmp_v, ctp[2], ct_o[0])))
}

struct OwnershipFixture {
    ob: RegionId,
    pz: RegionId,
    pr: RegionId,
    ptb: RegionId,
    cr: RegionId,
    ctb: RegionId,
    gn: NodeId,
    init_n: NodeId,
    pt_n: NodeId,
    dep_n: NodeId,
    ag_n: NodeId,
    cg_n: NodeId,
    mid: ValueId,
    len_v: ValueId,
    cmp_v: ValueId,
    dep_init: ValueId,
    c1: ValueId,
    tp_mid: ValueId,
    t0_v: ValueId,
}

fn assert_ownership_and_header_negatives(m: ZirModule, fx: OwnershipFixture) -> TestRes {
    let regs = collect_subtree_regions(&m, fx.ob);
    let uses = compute_subtree_uses(&m, &regs);
    let make_prod = || ArrayPushProducer {
        region: fx.ob,
        outer_node: fx.gn,
        init_arr_node: fx.init_n,
        guarded: Some(GuardedOuter {
            gamma_nid: fx.gn,
            gamma_out_slot: 0,
            br_zero: fx.pz,
            br_run: fx.pr,
            fwd_arr_idx: Some(0),
        }),
        prod_theta: fx.pt_n,
        prod_body: fx.ptb,
        theta_arr_slot: 1,
        mid_val: fx.mid,
        is_source_free_or_range: true,
    };
    assert_eq!(
        collect_exclusive_consumers(&m, &regs, &uses, &make_prod(), true, &[true])
            .ok_or("ok")?
            .len(),
        1
    );
    let mut m_dep = m.clone();
    set_node_input_at(&mut m_dep, fx.cg_n, 4, fx.dep_init);
    assert!(
        collect_exclusive_consumers(&m_dep, &regs, &uses, &make_prod(), true, &[true]).is_none()
    );
    for kv in [fx.mid, fx.len_v, fx.cmp_v] {
        let mut mk = m.clone();
        mk.keypaths.push(ValueKeyPath::root(
            kv,
            KeyPath::root(),
            OriginDescriptor::synthetic(),
        ));
        assert!(
            collect_exclusive_consumers(&mk, &regs, &uses, &make_prod(), true, &[true]).is_none()
        );
        let mut mbad = m.clone();
        set_node_input_at(&mut mbad, fx.dep_n, 0, kv);
        assert!(
            collect_exclusive_consumers(&mbad, &regs, &uses, &make_prod(), true, &[true]).is_none()
        );
    }
    let mut m_res = m.clone();
    if let Some(r) = m_res.regions.get_mut(fx.ob) {
        r.results = vec![fx.len_v];
    }
    assert!(
        collect_exclusive_consumers(&m_res, &regs, &uses, &make_prod(), true, &[true]).is_none()
    );
    let aliases: FastHashSet<ValueId> = [fx.tp_mid].into_iter().collect();
    let allowed: FastHashSet<NodeId> = [fx.ag_n].into_iter().collect();
    assert!(verify_mid_inside_cons_body(&m, fx.ctb, &aliases, &allowed));
    assert!(!verify_mid_inside_cons_body(
        &m,
        fx.ctb,
        &aliases,
        &FastHashSet::default()
    ));

    let no_uses = FastHashMap::default();
    assert!(match_counted_stream_consumer(&m, &no_uses, fx.ob, fx.mid, fx.cg_n, &[true]).is_none());
    let mut m_i1 = m.clone();
    set_node_input_at(&mut m_i1, fx.cg_n, 1, fx.c1);
    assert!(match_counted_stream_consumer(&m_i1, &uses, fx.ob, fx.mid, fx.cg_n, &[true]).is_none());
    let mut m_t0 = m;
    if let Some(r) = m_t0.regions.get_mut(fx.cr) {
        r.results = vec![fx.t0_v];
    }
    assert!(match_counted_stream_consumer(&m_t0, &uses, fx.ob, fx.mid, fx.cg_n, &[true]).is_none());
    Ok(())
}
