//! Downstream High-ZIR Weld fallback, atomic rollback-on-miss, bare-`Theta`
//! with `where`-filter hoisting, and fail-closed negative-control unit tests
//! for [`super`] (`Wave O24`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_zir::builder::ModuleBuilder;
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, KeyPath, KeyStep, LineageTransform, NodeId,
    NodeRemapInfo, OriginDescriptor, PortOp, PrimOp, RegionKind, ValueKeyPath, ZirRemapOp, ZirType,
    validate_module,
};

use super::lower::count_collection_producers;
use super::tests::{
    TestRes, add_fold_consumer_fn, add_map_or_filter_fn, c_int, call1, f_arr, f_bool, f_int, pspec,
    sp,
};
use super::{CrossFnFuseConfig, fuse_cross_function_collections};

fn f_map() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn add_discard_fn(
    b: &mut ModuleBuilder,
    sym: u32,
    in_fact: EdgeFact,
    thresh: i64,
) -> Result<(FuncId, NodeId), Box<dyn Error>> {
    let fn_ty = ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Bool],
    };
    let (fid, body, ps) = b.begin_function(SymId(sym), &[pspec(1, in_fact)], false, sp())?;
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[pspec(2, f_int()), pspec(3, f_int())])?;
    let ct = c_int(b, lr, thresh)?;
    let (_, cmp) = b.emit_prim(lr, PrimOp::Lt, &[lp[1], ct], f_bool(), sp())?;
    b.set_region_results(lr, &[cmp])?;
    let (_, lam) = b.emit_lambda(body, lr, 2, 1, &[], EdgeFact::typed(fn_ty), sp())?;
    let (dn, disc) = b.emit_prim(body, PrimOp::Discard, &[ps[0], lam], f_map(), sp())?;
    b.set_region_results(body, &[disc])?;
    Ok((fid, dn))
}

fn add_bare_theta_prod(b: &mut ModuleBuilder) -> Result<FuncId, Box<dyn Error>> {
    let (pfid, pbody, pps) = b.begin_function(SymId(70), &[pspec(1, f_int())], false, sp())?;
    let c0 = c_int(b, pbody, 0)?;
    let (_, empty) = b.emit_prim(pbody, PrimOp::ArrayMake, &[], f_arr(), sp())?;
    let tspecs = [pspec(2, f_int()), pspec(3, f_int()), pspec(4, f_arr())];
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &tspecs)?;
    let (_, pushed) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[2], tp[0]], f_arr(), sp())?;
    let c1 = c_int(b, tb, 1)?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, tp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, tp[1], pushed])?;
    let (_, touts) = b.emit_theta(
        pbody,
        tb,
        &[c0, pps[0], empty],
        &[f_int(), f_int(), f_arr()],
        sp(),
    )?;
    let (_, k_atom) = b.emit_const(pbody, ConstVal::Atom(SymId(71)), EdgeFact::default(), sp())?;
    let (_, rec) = b.emit_prim(
        pbody,
        PrimOp::RecordMake,
        &[k_atom, touts[2]],
        EdgeFact::default(),
        sp(),
    )?;
    let (_, rget) = b.emit_prim(pbody, PrimOp::RecordGet(SymId(71)), &[rec], f_arr(), sp())?;
    b.set_region_results(pbody, &[rget])?;
    Ok(pfid)
}

fn add_where_consumer(b: &mut ModuleBuilder) -> Result<FuncId, Box<dyn Error>> {
    let (cfid, cbody, cps) = b.begin_function(SymId(72), &[pspec(1, f_arr())], false, sp())?;
    let z0 = c_int(b, cbody, 0)?;
    let (_, len) = b.emit_prim(cbody, PrimOp::ArrayLen, &[cps[0]], f_int(), sp())?;
    let (_, gt0) = b.emit_prim(cbody, PrimOp::Lt, &[z0, len], f_bool(), sp())?;
    let cspecs = [
        pspec(2, f_int()),
        pspec(3, f_int()),
        pspec(4, f_arr()),
        pspec(5, f_int()),
    ];
    let (bz, pzb) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    b.set_region_results(bz, &[pzb[3]])?;
    let (br, prb) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    let (ctb, ctp) = b.create_region(RegionKind::ThetaBody, &cspecs)?;
    let (_, elem) = b.emit_prim(ctb, PrimOp::ArrayGet, &[ctp[2], ctp[0]], f_int(), sp())?;
    let cz = c_int(b, ctb, 0)?;
    let (_, pos) = b.emit_prim(ctb, PrimOp::Gt, &[elem, cz], f_bool(), sp())?;
    let (wb0, wp0) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    let o0 = c_int(b, wb0, 1)?;
    let (_, j0) = b.emit_prim(wb0, PrimOp::Add, &[wp0[0], o0], f_int(), sp())?;
    let (_, k0) = b.emit_prim(wb0, PrimOp::Lt, &[j0, wp0[1]], f_bool(), sp())?;
    b.set_region_results(wb0, &[k0, j0, wp0[1], wp0[2], wp0[3]])?;
    let (wb1, wp1) = b.create_region(RegionKind::GammaBranch, &cspecs)?;
    let o1 = c_int(b, wb1, 1)?;
    let (_, j1) = b.emit_prim(wb1, PrimOp::Add, &[wp1[0], o1], f_int(), sp())?;
    let (_, k1) = b.emit_prim(wb1, PrimOp::Lt, &[j1, wp1[1]], f_bool(), sp())?;
    let (_, na) = b.emit_prim(wb1, PrimOp::Add, &[wp1[3], elem], f_int(), sp())?;
    b.set_region_results(wb1, &[k1, j1, wp1[1], wp1[2], na])?;
    let (_, wouts) = b.emit_gamma(
        ctb,
        pos,
        &ctp,
        &[wb0, wb1],
        &[f_bool(), f_int(), f_int(), f_arr(), f_int()],
        sp(),
    )?;
    b.set_region_results(ctb, &wouts)?;
    let (_, ctouts) = b.emit_theta(br, ctb, &prb, &[f_int(), f_int(), f_arr(), f_int()], sp())?;
    b.set_region_results(br, &[ctouts[3]])?;
    let (_, cgouts) = b.emit_gamma(
        cbody,
        gt0,
        &[z0, len, cps[0], z0],
        &[bz, br],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(cbody, &[cgouts[0]])?;
    Ok(cfid)
}

#[test]
fn downstream_high_zir_weld_fallback_and_atomic_rollback_on_miss() -> TestRes {
    let interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (d1, dn1) = add_discard_fn(&mut b, 30, f_arr(), 0)?;
    let (d2, dn2) = add_discard_fn(&mut b, 31, f_map(), 10)?;
    let prod = add_map_or_filter_fn(&mut b, 32, 2, false)?;
    let bad_cons = add_fold_consumer_fn(&mut b, 33, false, false, 2)?;
    let (bare_prod, where_cons) = (add_bare_theta_prod(&mut b)?, add_where_consumer(&mut b)?);

    let (ok_caller, ok_body, ok_ps) = b.begin_function(
        SymId(34),
        &[pspec(1, f_arr()), pspec(2, f_int())],
        true,
        sp(),
    )?;
    let m1 = call1(&mut b, ok_body, d1, ok_ps[0], f_map())?;
    let m2 = call1(&mut b, ok_body, d2, m1, f_map())?;
    let bp = call1(&mut b, ok_body, bare_prod, ok_ps[1], f_arr())?;
    let wc = call1(&mut b, ok_body, where_cons, bp, f_int())?;
    let (_, ml) = b.emit_prim(ok_body, PrimOp::MapLen, &[m2], f_int(), sp())?;
    let (_, sum) = b.emit_prim(ok_body, PrimOp::Add, &[ml, wc], f_int(), sp())?;
    b.set_region_results(ok_body, &[sum])?;

    let (miss_caller, miss_body, miss_ps) =
        b.begin_function(SymId(35), &[pspec(1, f_arr())], true, sp())?;
    let mp = call1(&mut b, miss_body, prod, miss_ps[0], f_arr())?;
    let mc = call1(&mut b, miss_body, bad_cons, mp, f_int())?;
    b.set_region_results(miss_body, &[mc])?;

    let mut module = b.finish();
    for dn in [dn1, dn2] {
        module.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let orig_miss_nodes = module
        .regions
        .get(miss_body)
        .ok_or("miss_body")?
        .nodes
        .len();
    let out = fuse_cross_function_collections(&module, &interner, &CrossFnFuseConfig::release())?;
    validate_module(&out.module)?;
    assert_eq!(out.stats.cross_fn_collections_fused, 2);
    assert!(out.stats.downstream_weld_fusions >= 1);
    assert_eq!(out.stats.rollbacks, 1);
    let ok_post_body = out.module.funcs.get(ok_caller).ok_or("ok_caller")?.body;
    assert_eq!(count_collection_producers(&out.module, ok_post_body), 1);
    let miss_post_body = out.module.funcs.get(miss_caller).ok_or("miss_caller")?.body;
    assert_eq!(
        out.module
            .regions
            .get(miss_post_body)
            .ok_or("miss_post_reg")?
            .nodes
            .len(),
        orig_miss_nodes
    );
    Ok(())
}

fn add_port_impure_fn(b: &mut ModuleBuilder) -> Result<FuncId, Box<dyn Error>> {
    let (imp_fid, imp_body, imp_ps) =
        b.begin_function(SymId(45), &[pspec(1, f_arr())], false, sp())?;
    let (_, st_in) = b.emit_const(
        imp_body,
        ConstVal::Unit,
        EdgeFact::typed(ZirType::Unit),
        sp(),
    )?;
    let (_, p_out) = b.emit_port_call(
        imp_body,
        SymId(88),
        PortOp::Sync,
        &[st_in, imp_ps[0]],
        &[EdgeFact::typed(ZirType::State(SymId(88))), f_int()],
        sp(),
    )?;
    b.set_region_results(imp_body, &[p_out[1]])?;
    Ok(imp_fid)
}

#[test]
fn negative_controls_escape_cryptosafe_recursive_special_and_budgets() -> TestRes {
    let interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let prod = add_map_or_filter_fn(&mut b, 40, 2, false)?;
    let cons = add_fold_consumer_fn(&mut b, 41, false, false, 1)?;
    let crypto_cons = add_fold_consumer_fn(&mut b, 42, false, false, 1)?;
    b.record_cryptosafe(crypto_cons);
    let memo_cons = add_fold_consumer_fn(&mut b, 43, false, false, 1)?;

    let (rec_fid, rec_body, rec_ps) =
        b.begin_function(SymId(44), &[pspec(1, f_arr())], false, sp())?;
    let rc_out = call1(&mut b, rec_body, rec_fid, rec_ps[0], f_int())?;
    b.set_region_results(rec_body, &[rc_out])?;
    let imp_fid = add_port_impure_fn(&mut b)?;

    let (_, esc_body, esc_ps) = b.begin_function(SymId(50), &[pspec(1, f_arr())], true, sp())?;
    let ep = call1(&mut b, esc_body, prod, esc_ps[0], f_arr())?;
    let ec = call1(&mut b, esc_body, cons, ep, f_int())?;
    let (_, el) = b.emit_prim(esc_body, PrimOp::ArrayLen, &[ep], f_int(), sp())?;
    let (_, et) = b.emit_prim(
        esc_body,
        PrimOp::TupleMake,
        &[ec, el],
        EdgeFact::default(),
        sp(),
    )?;
    let kp_p = call1(&mut b, esc_body, prod, esc_ps[0], f_arr())?;
    let kp_c = call1(&mut b, esc_body, cons, kp_p, f_int())?;
    b.attach_keypath(ValueKeyPath::root(
        kp_p,
        KeyPath::from_steps(vec![KeyStep::Field(SymId(77))]),
        OriginDescriptor::synthetic(),
    ))?;
    let (_, pair) = b.emit_prim(
        esc_body,
        PrimOp::TupleMake,
        &[et, kp_c],
        EdgeFact::default(),
        sp(),
    )?;
    b.set_region_results(esc_body, &[pair])?;

    let (_, guard_body, gps) = b.begin_function(SymId(51), &[pspec(1, f_arr())], true, sp())?;
    let mut acc = c_int(&mut b, guard_body, 0)?;
    for bad_callee in [crypto_cons, rec_fid, memo_cons, imp_fid] {
        let pv = call1(&mut b, guard_body, prod, gps[0], f_arr())?;
        let cv = call1(&mut b, guard_body, bad_callee, pv, f_int())?;
        acc = b
            .emit_prim(guard_body, PrimOp::Add, &[acc, cv], f_int(), sp())?
            .1;
    }
    b.set_region_results(guard_body, &[acc])?;

    let mut module = b.finish();
    module.memoized_funcs.push(memo_cons);
    let out = fuse_cross_function_collections(&module, &interner, &CrossFnFuseConfig::release())?;
    assert_eq!(out.stats.cross_fn_collections_fused, 0);
    assert!(out.stats.skipped_escaping >= 2);
    assert!(out.stats.skipped_cryptosafe >= 1);
    assert!(out.stats.skipped_recursive >= 1);
    assert!(out.stats.skipped_impure_or_special >= 2);

    check_budget_and_disabled_flags(&interner)?;
    Ok(())
}

fn check_budget_and_disabled_flags(interner: &Interner) -> TestRes {
    let mut b2 = ModuleBuilder::new();
    let p_ok = add_map_or_filter_fn(&mut b2, 60, 2, false)?;
    let c_ok = add_fold_consumer_fn(&mut b2, 61, false, false, 1)?;
    let (_, cb, cps) = b2.begin_function(SymId(62), &[pspec(1, f_arr())], true, sp())?;
    let pv = call1(&mut b2, cb, p_ok, cps[0], f_arr())?;
    let cv = call1(&mut b2, cb, c_ok, pv, f_int())?;
    b2.set_region_results(cb, &[cv])?;
    let m2 = b2.finish();

    let dis = fuse_cross_function_collections(&m2, interner, &CrossFnFuseConfig::disabled())?;
    assert_eq!(dis.stats.cross_fn_collections_fused, 0);
    let tight = CrossFnFuseConfig {
        max_caller_growth: 4,
        ..CrossFnFuseConfig::release()
    };
    let cap_out = fuse_cross_function_collections(&m2, interner, &tight)?;
    assert_eq!(cap_out.stats.cross_fn_collections_fused, 0);
    assert!(cap_out.stats.skipped_budget >= 1);
    Ok(())
}
