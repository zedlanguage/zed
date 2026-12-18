//! Unit tests (part B) for `const_map_lower`: empty maps, single-entry auto-total
//! maps, `@cryptosafe` guards, unsupported/non-const maps, `ElseHandle` forwarding,
//! missing `notFound` interning, `BiMap`/`MapInverse` inversion & collision bailout,
//! `O(1)` dense int-range `MapContains`, `O(1)` affine `MapGet`, and `MapSet`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType,
};

use crate::const_map_lower::lower_const_maps;

type Res = Result<(), Box<dyn Error>>;
type VRes = Result<ValueId, Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::unknown()
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn ci(b: &mut ModuleBuilder, reg: RegionId, n: i64) -> VRes {
    Ok(
        b.emit_const(reg, ConstVal::Int(Int::from(n)), f_int(), sp())?
            .1,
    )
}
fn ca(b: &mut ModuleBuilder, reg: RegionId, s: SymId, fact: EdgeFact) -> VRes {
    Ok(b.emit_const(reg, ConstVal::Atom(s), fact, sp())?.1)
}
fn cb(b: &mut ModuleBuilder, reg: RegionId, v: bool) -> VRes {
    Ok(b.emit_const(reg, ConstVal::Bool(v), f_bool(), sp())?.1)
}
fn ep(b: &mut ModuleBuilder, reg: RegionId, op: PrimOp, args: &[ValueId], fact: EdgeFact) -> VRes {
    Ok(b.emit_prim(reg, op, args, fact, sp())?.1)
}
fn count_kind(m: &ZirModule, pred: impl Fn(NodeKind) -> bool) -> usize {
    m.regions
        .iter_enumerated()
        .flat_map(|(_, r)| r.nodes.iter())
        .filter(|&&nid| m.nodes.get(nid).is_some_and(|n| pred(n.kind)))
        .count()
}

#[test]
fn empty_map_single_entry_total_and_cryptosafe_guard() -> Res {
    let mut interner = Interner::new();
    let _ = interner.intern("notFound");
    let sym_a = interner.intern("a");

    let mut b = ModuleBuilder::new();
    let (f_main, body, params) = b.begin_function(
        interner.intern("main"),
        &[p(f_bool()), p(f_int())],
        true,
        sp(),
    )?;
    let [p_cond, p_k] = [params[0], params[1]];
    let m_empty = ep(&mut b, body, PrimOp::MapMake, &[], f_unk())?;
    let g_empty = ep(&mut b, body, PrimOp::MapGet, &[m_empty, p_k], f_unk())?;
    let c_empty = ep(&mut b, body, PrimOp::MapContains, &[m_empty, p_k], f_bool())?;
    let g_empty_nm = ep(&mut b, body, PrimOp::MapGet, &[m_empty, p_k], f_int())?;

    let k1 = ca(
        &mut b,
        body,
        sym_a,
        EdgeFact::typed(ZirType::Atom(Some(sym_a))),
    )?;
    let v1 = ci(&mut b, body, 55)?;
    let m_one = ep(&mut b, body, PrimOp::MapMake, &[k1, v1], f_unk())?;
    let g_one = ep(&mut b, body, PrimOp::MapGet, &[m_one, p_k], f_int())?;

    let (g_else, ge_p) = b.create_region(RegionKind::GammaBranch, &[p(f_unk())])?;
    let ge_len = ep(&mut b, g_else, PrimOp::MapLen, &[ge_p[0]], f_int())?;
    b.set_region_results(g_else, &[ge_len])?;
    let (g_then, gt_p) = b.create_region(RegionKind::GammaBranch, &[p(f_unk())])?;
    let gt_len = ep(&mut b, g_then, PrimOp::MapLen, &[gt_p[0]], f_int())?;
    b.set_region_results(g_then, &[gt_len])?;
    let g_res = b
        .emit_gamma(body, p_cond, &[m_one], &[g_else, g_then], &[f_int()], sp())?
        .1[0];

    let (t_body, tp) = b.create_region(RegionKind::ThetaBody, &[p(f_unk()), p(f_int())])?;
    let t_cond = cb(&mut b, t_body, false)?;
    let t_len = ep(&mut b, t_body, PrimOp::MapLen, &[tp[0]], f_int())?;
    b.set_region_results(t_body, &[t_cond, tp[0], t_len])?;
    let t_res = b
        .emit_theta(body, t_body, &[m_one, p_k], &[f_unk(), f_int()], sp())?
        .1[1];
    b.set_region_results(body, &[g_empty, c_empty, g_empty_nm, g_one, g_res, t_res])?;

    let (f_crypto, cbody, cparams) =
        b.begin_function(interner.intern("secret_lookup"), &[p(f_int())], false, sp())?;
    let (ck, cv) = (ci(&mut b, cbody, 1)?, ci(&mut b, cbody, 9)?);
    let cm = ep(&mut b, cbody, PrimOp::MapMake, &[ck, cv], f_unk())?;
    let cg_dyn = ep(&mut b, cbody, PrimOp::MapGet, &[cm, cparams[0]], f_unk())?;
    let cc_dyn = ep(
        &mut b,
        cbody,
        PrimOp::MapContains,
        &[cm, cparams[0]],
        f_bool(),
    )?;
    let ck_q = ci(&mut b, cbody, 1)?;
    let cg_const = ep(&mut b, cbody, PrimOp::MapGet, &[cm, ck_q], f_int())?;
    b.set_region_results(cbody, &[cg_dyn, cc_dyn, cg_const])?;
    b.record_cryptosafe(f_crypto);
    b.set_entry(f_main);
    let mut module = b.finish();

    let rep = lower_const_maps(&mut module, &interner)?;
    assert_eq!(rep.const_ops_folded, 7);
    assert_eq!(rep.dynamic_ops_lowered, 0);
    let cn = &module.regions.get(cbody).ok_or("missing cbody")?.nodes;
    let has = |pred: fn(NodeKind) -> bool| {
        cn.iter()
            .any(|&n| module.nodes.get(n).is_some_and(|d| pred(d.kind)))
    };
    assert!(has(|k| k == NodeKind::Prim(PrimOp::MapGet)));
    assert!(has(|k| k == NodeKind::Prim(PrimOp::MapContains)));
    assert!(!has(|k| matches!(k, NodeKind::Gamma { .. })));
    Ok(())
}

#[test]
fn non_const_and_unsupported_key_maps_are_untouched() -> Res {
    let mut interner = Interner::new();
    let _ = interner.intern("notFound");
    let mut b = ModuleBuilder::new();
    let (f_main, body, params) = b.begin_function(
        interner.intern("main"),
        &[p(f_int()), p(f_unk())],
        true,
        sp(),
    )?;
    let ku = b
        .emit_const(body, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?
        .1;
    let (v1, k1, k2) = (
        ci(&mut b, body, 1)?,
        ci(&mut b, body, 1)?,
        ci(&mut b, body, 2)?,
    );
    let m_unit = ep(&mut b, body, PrimOp::MapMake, &[ku, v1], f_unk())?;
    let g_unit = ep(&mut b, body, PrimOp::MapGet, &[m_unit, params[1]], f_unk())?;
    let m_dyn = ep(&mut b, body, PrimOp::MapMake, &[k1, params[0]], f_unk())?;
    let l_dyn = ep(&mut b, body, PrimOp::MapLen, &[m_dyn], f_int())?;
    let c_unk = ep(
        &mut b,
        body,
        PrimOp::MapContains,
        &[params[1], k1],
        f_bool(),
    )?;
    let m_c = ep(&mut b, body, PrimOp::MapMake, &[k1, v1], f_unk())?;
    let g_miss = ep(&mut b, body, PrimOp::MapGet, &[m_c, k2], f_int())?;
    b.set_region_results(body, &[g_unit, l_dyn, c_unk, g_miss])?;
    b.set_entry(f_main);
    let mut module = b.finish();
    assert!(!lower_const_maps(&mut module, &interner)?.changed());
    Ok(())
}

#[test]
fn else_handle_forwarding_is_atom_and_missing_not_found_sym_paths() -> Res {
    let mut interner = Interner::new();
    let sym_a = interner.intern("a");
    let mut b = ModuleBuilder::new();
    let (f_main, body, params) = b.begin_function(
        interner.intern("main"),
        &[p(f_int()), p(f_unk())],
        true,
        sp(),
    )?;
    let (k1, v1, k2) = (
        ci(&mut b, body, 1)?,
        ci(&mut b, body, 10)?,
        ci(&mut b, body, 2)?,
    );
    let m_empty = ep(&mut b, body, PrimOp::MapMake, &[], f_unk())?;
    let g_empty = ep(&mut b, body, PrimOp::MapGet, &[m_empty, params[0]], f_unk())?;
    let m1 = ep(&mut b, body, PrimOp::MapMake, &[k1, v1], f_unk())?;
    let g_dyn = ep(&mut b, body, PrimOp::MapGet, &[m1, params[0]], f_unk())?;
    let g_cmiss = ep(&mut b, body, PrimOp::MapGet, &[m1, k2], f_unk())?;
    let ia_map = ep(&mut b, body, PrimOp::IsAnyAtom, &[m1], f_bool())?;
    let ia_unk = ep(&mut b, body, PrimOp::IsAnyAtom, &[params[1]], f_bool())?;

    let (eh_body, eh_p) = b.create_region(RegionKind::ElseBody, &[p(f_unk())])?;
    let eh_len = ep(&mut b, eh_body, PrimOp::MapLen, &[eh_p[0]], f_int())?;
    b.set_region_results(eh_body, &[eh_len])?;
    let (eh_arm, _) = b.create_region(RegionKind::ElseHandler, &[p(f_unk()), p(f_unk())])?;
    let arm_z = ci(&mut b, eh_arm, 0)?;
    b.set_region_results(eh_arm, &[arm_z])?;
    let arm = zed_zir::ElseArm {
        atom: sym_a,
        handler: eh_arm,
    };
    let eh_res = b
        .emit_else_handle(body, eh_body, &[arm], None, &[m1], &[f_int()], sp())?
        .1[0];

    let (t_body, tp) = b.create_region(RegionKind::ThetaBody, &[p(f_unk())])?;
    let t_cond = cb(&mut b, t_body, false)?;
    let t_len = ep(&mut b, t_body, PrimOp::MapLen, &[tp[0]], f_int())?;
    let t_next = ep(&mut b, t_body, PrimOp::MapMake, &[k1, t_len], f_unk())?;
    b.set_region_results(t_body, &[t_cond, t_next])?;
    let t_res = b.emit_theta(body, t_body, &[m1], &[f_unk()], sp())?.1[0];

    b.set_region_results(
        body,
        &[g_empty, g_dyn, g_cmiss, ia_map, ia_unk, eh_res, t_res],
    )?;
    b.set_entry(f_main);
    let mut module = b.finish();

    let rep = lower_const_maps(&mut module, &interner)?;
    assert_eq!(rep.const_ops_folded, 2);
    assert_eq!(rep.dynamic_ops_lowered, 0);
    Ok(())
}

#[test]
fn const_map_covers_helper_funcs_dup_keys_odd_inputs_theta_and_hops() -> Res {
    let mut interner = Interner::new();
    let sym_k1 = interner.intern("k1");
    let _ = interner.intern("notFound");
    let mut b = ModuleBuilder::new();

    let (f_helper, h_body, _) =
        b.begin_function(interner.intern("const_map_helper"), &[], false, sp())?;
    let hk1 = ca(&mut b, h_body, sym_k1, f_unk())?;
    let (hv1, hv2) = (ci(&mut b, h_body, 10)?, ci(&mut b, h_body, 42)?);
    let hmap = ep(
        &mut b,
        h_body,
        PrimOp::MapMake,
        &[hk1, hv1, hk1, hv2],
        f_unk(),
    )?;
    b.set_region_results(h_body, &[hmap])?;

    let (f_impure, imp_body, _) =
        b.begin_function(interner.intern("impure_zero_arg"), &[], false, sp())?;
    let iz = ci(&mut b, imp_body, 1)?;
    let iadd = ep(&mut b, imp_body, PrimOp::Add, &[iz, iz], f_int())?;
    b.set_region_results(imp_body, &[iadd])?;

    let (f_main, body, params) = b.begin_function(
        interner.intern("main"),
        &[p(f_unk()), p(f_int())],
        true,
        sp(),
    )?;
    let h_call = b
        .emit_apply(body, ApplyTarget::Direct(f_helper), &[], &[f_unk()], sp())?
        .1[0];
    let k1 = ca(&mut b, body, sym_k1, f_unk())?;
    let g_helper = ep(&mut b, body, PrimOp::MapGet, &[h_call, k1], f_int())?;

    let (ti_body, tip) = b.create_region(RegionKind::ThetaBody, &[p(f_unk())])?;
    let ti_cond = cb(&mut b, ti_body, false)?;
    let _ti_len = ep(&mut b, ti_body, PrimOp::MapLen, &[tip[0]], f_int())?;
    b.set_region_results(ti_body, &[ti_cond, tip[0]])?;
    let ti_res = b.emit_theta(body, ti_body, &[h_call], &[f_unk()], sp())?.1[0];

    let imp_val = b
        .emit_apply(body, ApplyTarget::Direct(f_impure), &[], &[f_int()], sp())?
        .1[0];
    let imp_get = ep(&mut b, body, PrimOp::MapGet, &[imp_val, params[1]], f_unk())?;
    let g_any = ep(
        &mut b,
        body,
        PrimOp::MapGet,
        &[h_call, params[0]],
        EdgeFact::typed(ZirType::Atom(None)),
    )?;

    let g_cond = cb(&mut b, body, true)?;
    let (mo_e, mo_ep) = b.create_region(RegionKind::GammaBranch, &[p(f_unk())])?;
    b.set_region_results(mo_e, &[mo_ep[0], mo_ep[0]])?;
    let (mo_t, mo_tp) = b.create_region(RegionKind::GammaBranch, &[p(f_unk())])?;
    b.set_region_results(mo_t, &[mo_tp[0], mo_tp[0]])?;
    let mo_outs = b
        .emit_gamma(
            body,
            g_cond,
            &[h_call],
            &[mo_e, mo_t],
            &[f_unk(), f_unk()],
            sp(),
        )?
        .1;
    let mo_len = ep(&mut b, body, PrimOp::MapLen, &[mo_outs[1]], f_int())?;

    let (lam_body, lam_p) = b.create_region(RegionKind::Lambda, &[p(f_unk())])?;
    let lam_len = ep(&mut b, lam_body, PrimOp::MapLen, &[lam_p[0]], f_int())?;
    b.set_region_results(lam_body, &[lam_len])?;
    let lam_val = b
        .emit_lambda(body, lam_body, 0, 1, &[h_call], f_unk(), sp())?
        .1;

    let (mut dreg, mut dmap, mut dcond, mut stack) = (body, h_call, g_cond, Vec::new());
    for _ in 0..33 {
        let (be, _) = b.create_region(RegionKind::GammaBranch, &[p(f_bool()), p(f_unk())])?;
        let bz = ci(&mut b, be, 0)?;
        b.set_region_results(be, &[bz])?;
        let (bt, btp) = b.create_region(RegionKind::GammaBranch, &[p(f_bool()), p(f_unk())])?;
        stack.push((dreg, dcond, dmap, be, bt));
        (dreg, dcond, dmap) = (bt, btp[0], btp[1]);
    }
    let mut deep_res = ep(&mut b, dreg, PrimOp::MapLen, &[dmap], f_int())?;
    while let Some((preg, pc, pm, be, bt)) = stack.pop() {
        b.set_region_results(bt, &[deep_res])?;
        deep_res = b
            .emit_gamma(preg, pc, &[pc, pm], &[be, bt], &[f_int()], sp())?
            .1[0];
    }

    b.set_region_results(
        body,
        &[g_helper, imp_get, ti_res, g_any, mo_len, lam_val, deep_res],
    )?;
    b.set_entry(f_main);
    let mut module = b.finish();

    let mut ob = ModuleBuilder::new();
    let (of, obody, _) = ob.begin_function(interner.intern("odd"), &[], true, sp())?;
    let (ok_nid, ok_v) = ob.emit_const(obody, ConstVal::Atom(sym_k1), f_unk(), sp())?;
    let (om_nid, om_v) = ob.emit_prim(obody, PrimOp::MapMake, &[ok_v], f_unk(), sp())?;
    ob.set_region_results(obody, &[om_v])?;
    ob.set_entry(of);
    let mut odd_mod = ob.finish();
    assert!(crate::const_map_lower_emit::extract_map_make_entries(&odd_mod, ok_nid).is_none());
    assert!(crate::const_map_lower_emit::extract_map_make_entries(&odd_mod, om_nid).is_none());
    assert!(
        crate::const_map_lower_emit::extract_map_make_entries(&odd_mod, zed_zir::NodeId(u32::MAX))
            .is_none()
    );
    crate::const_map_lower::replace_node_with_const(
        &mut odd_mod,
        zed_zir::NodeId(u32::MAX),
        zed_zir::ConstId(0),
    );
    assert!(lower_const_maps(&mut odd_mod, &interner).is_err());

    let rep = lower_const_maps(&mut module, &interner)?;
    assert!(rep.const_ops_folded >= 2);
    assert!(rep.dynamic_ops_lowered >= 1);
    Ok(())
}

#[test]
fn dense_int_range_contains_affine_get_and_map_set_lower_o1() -> Res {
    let mut interner = Interner::new();
    let _ = interner.intern("notFound");
    let mut b = ModuleBuilder::new();
    let (f_main, body, params) = b.begin_function(
        interner.intern("main"),
        &[p(f_int()), p(f_unk())],
        true,
        sp(),
    )?;
    let (k0, v0) = (ci(&mut b, body, 100)?, ci(&mut b, body, 0)?);
    let (k1, v1) = (ci(&mut b, body, 101)?, ci(&mut b, body, 1)?);
    let (k2, v2) = (ci(&mut b, body, 102)?, ci(&mut b, body, 2)?);
    let (k3, v3) = (ci(&mut b, body, 103)?, ci(&mut b, body, 3)?);
    let m0 = ep(
        &mut b,
        body,
        PrimOp::MapMake,
        &[k0, v0, k1, v1, k2, v2],
        f_unk(),
    )?;
    let m1 = ep(&mut b, body, PrimOp::MapSet, &[m0, k3, v3], f_unk())?;
    let c_int = ep(
        &mut b,
        body,
        PrimOp::MapContains,
        &[m1, params[0]],
        f_bool(),
    )?;
    let g_aff = ep(&mut b, body, PrimOp::MapGet, &[m1, params[0]], f_int())?;
    let c_unk = ep(
        &mut b,
        body,
        PrimOp::MapContains,
        &[m1, params[1]],
        f_bool(),
    )?;
    b.set_region_results(body, &[c_int, g_aff, c_unk])?;
    b.set_entry(f_main);
    let mut module = b.finish();

    let rep = lower_const_maps(&mut module, &interner)?;
    assert_eq!(rep.dynamic_ops_lowered, 3);
    assert_eq!(rep.dead_maps_eliminated, 2);
    assert_eq!(
        count_kind(&module, |k| k == NodeKind::Prim(PrimOp::MapMake)),
        0
    );
    assert_eq!(
        count_kind(&module, |k| k == NodeKind::Prim(PrimOp::MapSet)),
        0
    );
    assert_eq!(count_kind(&module, |k| k == NodeKind::Prim(PrimOp::Ge)), 1);
    assert_eq!(count_kind(&module, |k| k == NodeKind::Prim(PrimOp::Le)), 1);
    assert_eq!(count_kind(&module, |k| k == NodeKind::Prim(PrimOp::And)), 1);
    assert_eq!(count_kind(&module, |k| k == NodeKind::Prim(PrimOp::Add)), 1);
    Ok(())
}

#[test]
fn bimap_inverse_helper_folds_o1_and_collision_bails_out() -> Res {
    let mut interner = Interner::new();
    let _ = interner.intern("notFound");
    let [sa, sb, sc] = ["a", "b", "c"].map(|s| interner.intern(s));
    let mut b = ModuleBuilder::new();
    let (f_fwd, fb, _) = b.begin_function(interner.intern("FWD"), &[], false, sp())?;
    let ka = ca(&mut b, fb, sa, f_unk())?;
    let kb = ca(&mut b, fb, sb, f_unk())?;
    let kc = ca(&mut b, fb, sc, f_unk())?;
    let (v10, v11, v12) = (
        ci(&mut b, fb, 10)?,
        ci(&mut b, fb, 11)?,
        ci(&mut b, fb, 12)?,
    );
    let fm = ep(
        &mut b,
        fb,
        PrimOp::MapMake,
        &[ka, v10, kb, v11, kc, v12],
        f_unk(),
    )?;
    b.set_region_results(fb, &[fm])?;

    let (f_inv, ib, _) = b.begin_function(interner.intern("INV"), &[], false, sp())?;
    let cf = b
        .emit_apply(ib, ApplyTarget::Direct(f_fwd), &[], &[f_unk()], sp())?
        .1[0];
    let inv_m = ep(&mut b, ib, PrimOp::MapInverse, &[cf], f_unk())?;
    b.set_region_results(ib, &[inv_m])?;

    let (f_main, body, ps) =
        b.begin_function(interner.intern("main"), &[p(f_int())], true, sp())?;
    let ci_v = b
        .emit_apply(body, ApplyTarget::Direct(f_inv), &[], &[f_unk()], sp())?
        .1[0];
    let c_inv = ep(&mut b, body, PrimOp::MapContains, &[ci_v, ps[0]], f_bool())?;
    let g_inv = ep(&mut b, body, PrimOp::MapGet, &[ci_v, ps[0]], f_unk())?;
    let l_inv = ep(&mut b, body, PrimOp::MapLen, &[ci_v], f_int())?;

    let ma = ca(&mut b, body, sa, f_unk())?;
    let mb = ca(&mut b, body, sb, f_unk())?;
    let one = ci(&mut b, body, 1)?;
    let dup_m = ep(&mut b, body, PrimOp::MapMake, &[ma, one, mb, one], f_unk())?;
    let bad_inv = ep(&mut b, body, PrimOp::MapInverse, &[dup_m], f_unk())?;
    let bad_len = ep(&mut b, body, PrimOp::MapLen, &[bad_inv], f_int())?;
    b.set_region_results(body, &[c_inv, g_inv, l_inv, bad_len])?;
    b.set_entry(f_main);
    let mut module = b.finish();

    let rep = lower_const_maps(&mut module, &interner)?;
    assert_eq!((rep.const_ops_folded, rep.dynamic_ops_lowered), (1, 2));
    assert_eq!(count_kind(&module, |k| k == NodeKind::Prim(PrimOp::Ge)), 1);
    assert_eq!(count_kind(&module, |k| k == NodeKind::Prim(PrimOp::Le)), 1);
    assert_eq!(
        count_kind(&module, |k| k == NodeKind::Prim(PrimOp::MapLen)),
        1
    );
    Ok(())
}
