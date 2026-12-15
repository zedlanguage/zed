//! Unit tests (part B) for `const_map_lower`: empty maps, single-entry auto-total
//! maps, `@cryptosafe` guards, unsupported/non-const maps, `ElseHandle` forwarding,
//! and missing `notFound` interning paths.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ZirType,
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
