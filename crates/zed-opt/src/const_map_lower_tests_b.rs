//! Unit tests (part B) for `const_map_lower`: empty maps, single-entry auto-total
//! maps, `@cryptosafe` guards, unsupported/non-const maps, `ElseHandle` forwarding,
//! and missing `notFound` interning paths.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind,
    ZirType,
};

use crate::const_map_lower::lower_const_maps;

type Res = Result<(), Box<dyn Error>>;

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
    let m_empty = b.emit_prim(body, PrimOp::MapMake, &[], f_unk(), sp())?.1;
    let g_empty = b
        .emit_prim(body, PrimOp::MapGet, &[m_empty, p_k], f_unk(), sp())?
        .1;
    let c_empty = b
        .emit_prim(body, PrimOp::MapContains, &[m_empty, p_k], f_bool(), sp())?
        .1;
    let g_empty_nomiss = b
        .emit_prim(body, PrimOp::MapGet, &[m_empty, p_k], f_int(), sp())?
        .1;

    let k1 = b
        .emit_const(
            body,
            ConstVal::Atom(sym_a),
            EdgeFact::typed(ZirType::Atom(Some(sym_a))),
            sp(),
        )?
        .1;
    let v1 = b
        .emit_const(body, ConstVal::Int(Int::from(55)), f_int(), sp())?
        .1;
    let m_one = b
        .emit_prim(body, PrimOp::MapMake, &[k1, v1], f_unk(), sp())?
        .1;
    let g_one_total = b
        .emit_prim(body, PrimOp::MapGet, &[m_one, p_k], f_int(), sp())?
        .1;

    let (g_else, ge_p) = b.create_region(RegionKind::GammaBranch, &[p(f_unk())])?;
    let ge_len = b
        .emit_prim(g_else, PrimOp::MapLen, &[ge_p[0]], f_int(), sp())?
        .1;
    b.set_region_results(g_else, &[ge_len])?;
    let (g_then, gt_p) = b.create_region(RegionKind::GammaBranch, &[p(f_unk())])?;
    let gt_len = b
        .emit_prim(g_then, PrimOp::MapLen, &[gt_p[0]], f_int(), sp())?
        .1;
    b.set_region_results(g_then, &[gt_len])?;
    let g_res = b
        .emit_gamma(body, p_cond, &[m_one], &[g_else, g_then], &[f_int()], sp())?
        .1[0];

    let (t_body, tp) = b.create_region(RegionKind::ThetaBody, &[p(f_unk()), p(f_int())])?;
    let t_cond = b
        .emit_const(t_body, ConstVal::Bool(false), f_bool(), sp())?
        .1;
    let t_len = b
        .emit_prim(t_body, PrimOp::MapLen, &[tp[0]], f_int(), sp())?
        .1;
    b.set_region_results(t_body, &[t_cond, tp[0], t_len])?;
    let t_res = b
        .emit_theta(body, t_body, &[m_one, p_k], &[f_unk(), f_int()], sp())?
        .1[1];

    b.set_region_results(
        body,
        &[g_empty, c_empty, g_empty_nomiss, g_one_total, g_res, t_res],
    )?;

    let (f_crypto, cbody, cparams) =
        b.begin_function(interner.intern("secret_lookup"), &[p(f_int())], false, sp())?;
    let ck = b
        .emit_const(cbody, ConstVal::Int(Int::from(1)), f_int(), sp())?
        .1;
    let cv = b
        .emit_const(cbody, ConstVal::Int(Int::from(9)), f_int(), sp())?
        .1;
    let cm = b
        .emit_prim(cbody, PrimOp::MapMake, &[ck, cv], f_unk(), sp())?
        .1;
    let cg_dyn = b
        .emit_prim(cbody, PrimOp::MapGet, &[cm, cparams[0]], f_unk(), sp())?
        .1;
    let cc_dyn = b
        .emit_prim(
            cbody,
            PrimOp::MapContains,
            &[cm, cparams[0]],
            f_bool(),
            sp(),
        )?
        .1;
    let ck_q = b
        .emit_const(cbody, ConstVal::Int(Int::from(1)), f_int(), sp())?
        .1;
    let cg_const = b
        .emit_prim(cbody, PrimOp::MapGet, &[cm, ck_q], f_int(), sp())?
        .1;
    b.set_region_results(cbody, &[cg_dyn, cc_dyn, cg_const])?;
    b.record_cryptosafe(f_crypto);
    b.set_entry(f_main);

    let mut module = b.finish();

    let rep = lower_const_maps(&mut module, &interner)?;
    assert_eq!(rep.const_ops_folded, 7);
    assert_eq!(rep.dynamic_ops_lowered, 0);
    let c_nodes = &module.regions.get(cbody).ok_or("missing cbody")?.nodes;
    assert!(c_nodes.iter().any(|&n| {
        module
            .nodes
            .get(n)
            .is_some_and(|nd| nd.kind == NodeKind::Prim(PrimOp::MapGet))
    }));
    assert!(c_nodes.iter().any(|&n| {
        module
            .nodes
            .get(n)
            .is_some_and(|nd| nd.kind == NodeKind::Prim(PrimOp::MapContains))
    }));
    assert!(!c_nodes.iter().any(|&n| {
        module
            .nodes
            .get(n)
            .is_some_and(|nd| matches!(nd.kind, NodeKind::Gamma { .. }))
    }));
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
    let v1 = b
        .emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?
        .1;
    let m_unit = b
        .emit_prim(body, PrimOp::MapMake, &[ku, v1], f_unk(), sp())?
        .1;
    let g_unit = b
        .emit_prim(body, PrimOp::MapGet, &[m_unit, params[1]], f_unk(), sp())?
        .1;
    let k1 = b
        .emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?
        .1;
    let m_dyn = b
        .emit_prim(body, PrimOp::MapMake, &[k1, params[0]], f_unk(), sp())?
        .1;
    let l_dyn = b
        .emit_prim(body, PrimOp::MapLen, &[m_dyn], f_int(), sp())?
        .1;
    let c_unk = b
        .emit_prim(body, PrimOp::MapContains, &[params[1], k1], f_bool(), sp())?
        .1;
    let k2 = b
        .emit_const(body, ConstVal::Int(Int::from(2)), f_int(), sp())?
        .1;
    let m_c = b
        .emit_prim(body, PrimOp::MapMake, &[k1, v1], f_unk(), sp())?
        .1;
    let g_bad_miss = b
        .emit_prim(body, PrimOp::MapGet, &[m_c, k2], f_int(), sp())?
        .1;
    b.set_region_results(body, &[g_unit, l_dyn, c_unk, g_bad_miss])?;
    b.set_entry(f_main);
    let mut module = b.finish();

    let rep = lower_const_maps(&mut module, &interner)?;
    assert!(!rep.changed());
    Ok(())
}

#[test]
fn else_handle_forwarding_is_atom_and_missing_not_found_sym_paths() -> Res {
    // Interner without "notFound" interned: nullable MapGet skips cleanly, auto-total still folds.
    let mut interner = Interner::new();
    let sym_a = interner.intern("a");
    let mut b = ModuleBuilder::new();
    let (f_main, body, params) = b.begin_function(
        interner.intern("main"),
        &[p(f_int()), p(f_unk())],
        true,
        sp(),
    )?;
    let k1 = b
        .emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?
        .1;
    let v1 = b
        .emit_const(body, ConstVal::Int(Int::from(10)), f_int(), sp())?
        .1;
    let m_empty = b.emit_prim(body, PrimOp::MapMake, &[], f_unk(), sp())?.1;
    let g_empty_no_nf = b
        .emit_prim(body, PrimOp::MapGet, &[m_empty, params[0]], f_unk(), sp())?
        .1;
    let m1 = b
        .emit_prim(body, PrimOp::MapMake, &[k1, v1], f_unk(), sp())?
        .1;
    let g_dyn_no_nf = b
        .emit_prim(body, PrimOp::MapGet, &[m1, params[0]], f_unk(), sp())?
        .1;
    let k2 = b
        .emit_const(body, ConstVal::Int(Int::from(2)), f_int(), sp())?
        .1;
    let g_const_miss_no_nf = b
        .emit_prim(body, PrimOp::MapGet, &[m1, k2], f_unk(), sp())?
        .1;
    // IsAnyAtom on constant map (folds to false) vs unknown param (untouched)
    let ia_map = b
        .emit_prim(body, PrimOp::IsAnyAtom, &[m1], f_bool(), sp())?
        .1;
    let ia_unk = b
        .emit_prim(body, PrimOp::IsAnyAtom, &[params[1]], f_bool(), sp())?
        .1;
    // ElseHandle forwarding m1 into body
    let (eh_body, eh_p) = b.create_region(RegionKind::ElseBody, &[p(f_unk())])?;
    let eh_len = b
        .emit_prim(eh_body, PrimOp::MapLen, &[eh_p[0]], f_int(), sp())?
        .1;
    b.set_region_results(eh_body, &[eh_len])?;
    let (eh_arm, _) = b.create_region(RegionKind::ElseHandler, &[p(f_unk()), p(f_unk())])?;
    let arm_z = b
        .emit_const(eh_arm, ConstVal::Int(Int::from(0)), f_int(), sp())?
        .1;
    b.set_region_results(eh_arm, &[arm_z])?;
    let eh_res = b
        .emit_else_handle(
            body,
            eh_body,
            &[zed_zir::ElseArm {
                atom: sym_a,
                handler: eh_arm,
            }],
            None,
            &[m1],
            &[f_int()],
            sp(),
        )?
        .1[0];
    // Non-loop-invariant Theta parameter (mutated on backedge -> must NOT resolve as const map)
    let (t_body, tp) = b.create_region(RegionKind::ThetaBody, &[p(f_unk())])?;
    let t_cond = b
        .emit_const(t_body, ConstVal::Bool(false), f_bool(), sp())?
        .1;
    let t_len = b
        .emit_prim(t_body, PrimOp::MapLen, &[tp[0]], f_int(), sp())?
        .1;
    let t_next = b
        .emit_prim(t_body, PrimOp::MapMake, &[k1, t_len], f_unk(), sp())?
        .1;
    b.set_region_results(t_body, &[t_cond, t_next])?;
    let t_res = b.emit_theta(body, t_body, &[m1], &[f_unk()], sp())?.1[0];

    b.set_region_results(
        body,
        &[
            g_empty_no_nf,
            g_dyn_no_nf,
            g_const_miss_no_nf,
            ia_map,
            ia_unk,
            eh_res,
            t_res,
        ],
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

    // Zero-arg const-map helper function (`collect_const_map_funcs` + `ApplyTarget::Direct`).
    let (f_helper, h_body, _) =
        b.begin_function(interner.intern("const_map_helper"), &[], false, sp())?;
    let hk1 = b
        .emit_const(h_body, ConstVal::Atom(sym_k1), f_unk(), sp())?
        .1;
    let hv1 = b
        .emit_const(h_body, ConstVal::Int(Int::from(10)), f_int(), sp())?
        .1;
    let hv2 = b
        .emit_const(h_body, ConstVal::Int(Int::from(42)), f_int(), sp())?
        .1;
    // Duplicate key (`sym_k1` overwritten 10 -> 42) exercises `entries.iter_mut().find(...)`.
    let hmap = b
        .emit_prim(
            h_body,
            PrimOp::MapMake,
            &[hk1, hv1, hk1, hv2],
            f_unk(),
            sp(),
        )?
        .1;
    b.set_region_results(h_body, &[hmap])?;

    // Non-pure zero-arg function (skipped by `collect_const_map_funcs`).
    let (f_impure, imp_body, _) =
        b.begin_function(interner.intern("impure_zero_arg"), &[], false, sp())?;
    let iz = b
        .emit_const(imp_body, ConstVal::Int(Int::from(1)), f_int(), sp())?
        .1;
    let iadd = b
        .emit_prim(imp_body, PrimOp::Add, &[iz, iz], f_int(), sp())?
        .1;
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
    let k1 = b.emit_const(body, ConstVal::Atom(sym_k1), f_unk(), sp())?.1;
    // Direct helper call resolved through `collect_const_map_funcs` -> folded to `42`.
    let g_helper = b
        .emit_prim(body, PrimOp::MapGet, &[h_call, k1], f_int(), sp())?
        .1;
    // Loop-invariant Theta forwarding `h_call` (`breg.results[1 + idx] == Some(&vid)`).
    let (ti_body, tip) = b.create_region(RegionKind::ThetaBody, &[p(f_unk())])?;
    let ti_cond = b
        .emit_const(ti_body, ConstVal::Bool(false), f_bool(), sp())?
        .1;
    let ti_len = b
        .emit_prim(ti_body, PrimOp::MapLen, &[tip[0]], f_int(), sp())?
        .1;
    b.set_region_results(ti_body, &[ti_cond, tip[0]])?;
    let ti_res = b.emit_theta(body, ti_body, &[h_call], &[f_unk()], sp())?.1[0];
    let _ = ti_len;
    // `Apply` impure zero-arg helper (skipped by `collect_const_map_funcs`).
    let imp_val = b
        .emit_apply(body, ApplyTarget::Direct(f_impure), &[], &[f_int()], sp())?
        .1[0];
    let imp_get = b
        .emit_prim(body, PrimOp::MapGet, &[imp_val, params[1]], f_unk(), sp())?
        .1;
    // Dynamic key with `Atom(None)` result type exercises `type_can_hold_not_found`.
    let atom_any_f = EdgeFact::typed(ZirType::Atom(None));
    let g_any = b
        .emit_prim(body, PrimOp::MapGet, &[h_call, params[0]], atom_any_f, sp())?
        .1;

    // Multi-output Gamma (index 1) -> `ValueOrigin::NodeOutput { index: 1 }` arm in `resolve_const_map`.
    let g_cond = b.emit_const(body, ConstVal::Bool(true), f_bool(), sp())?.1;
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
    let mo_len = b
        .emit_prim(body, PrimOp::MapLen, &[mo_outs[1]], f_int(), sp())?
        .1;

    // Lambda capture -> non-Gamma/Theta/ElseHandle parent region arm in `resolve_const_map`.
    let (lam_body, lam_p) = b.create_region(RegionKind::Lambda, &[p(f_unk())])?;
    let lam_len = b
        .emit_prim(lam_body, PrimOp::MapLen, &[lam_p[0]], f_int(), sp())?
        .1;
    b.set_region_results(lam_body, &[lam_len])?;
    let lam_val = b
        .emit_lambda(body, lam_body, 0, 1, &[h_call], f_unk(), sp())?
        .1;

    // 33 nested Gammas exceed `MAX_PARAM_TRACE_HOPS` (32) cleanly.
    let mut deep_reg = body;
    let mut deep_map = h_call;
    let mut deep_cond = g_cond;
    let mut stack = Vec::new();
    for _ in 0..33 {
        let (be, _bep) = b.create_region(RegionKind::GammaBranch, &[p(f_bool()), p(f_unk())])?;
        let bz = b
            .emit_const(be, ConstVal::Int(Int::from(0)), f_int(), sp())?
            .1;
        b.set_region_results(be, &[bz])?;
        let (bt, btp) = b.create_region(RegionKind::GammaBranch, &[p(f_bool()), p(f_unk())])?;
        stack.push((deep_reg, deep_cond, deep_map, be, bt));
        deep_reg = bt;
        deep_cond = btp[0];
        deep_map = btp[1];
    }
    let mut deep_res = b
        .emit_prim(deep_reg, PrimOp::MapLen, &[deep_map], f_int(), sp())?
        .1;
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
    // Direct unit checks for `extract_map_make_entries`, `replace_node_with_const`, and invalid-module rejection.
    let mut ob = ModuleBuilder::new();
    let (of, obody, _) = ob.begin_function(interner.intern("odd"), &[], true, sp())?;
    let (ok_nid, ok_v) = ob.emit_const(obody, ConstVal::Atom(sym_k1), f_unk(), sp())?;
    let (om_nid, om_v) = ob.emit_prim(obody, PrimOp::MapMake, &[ok_v], f_unk(), sp())?;
    ob.set_region_results(obody, &[om_v])?;
    ob.set_entry(of);
    let mut odd_mod = ob.finish();
    assert!(crate::const_map_lower::extract_map_make_entries(&odd_mod, ok_nid).is_none());
    assert!(crate::const_map_lower::extract_map_make_entries(&odd_mod, om_nid).is_none());
    assert!(
        crate::const_map_lower::extract_map_make_entries(&odd_mod, zed_zir::NodeId(u32::MAX))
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
