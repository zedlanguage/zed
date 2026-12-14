//! Unit tests for pre-codegen `leaf_inline` restitution-preservation guard.

#![forbid(unsafe_code)]

use super::*;
use crate::leaf_inline::{inline_small_leaf_calls, maybe_inline_leaf_calls};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, ElseArm, FuncId, IntInterval, ModuleBuilder, ParamSpec,
    plan_module_rc, validate_module, verify_rc_balance,
};

type TRes<T = ()> = Result<T, Box<dyn std::error::Error>>;

fn map_ty() -> ZirType {
    ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))
}

fn arr_ty() -> ZirType {
    ZirType::Array(Box::new(ZirType::Int))
}

fn small_int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        0.into(),
        64.into(),
    )))
}

fn fallible_map_fact(nf: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Union(vec![map_ty(), ZirType::Atom(Some(nf))]))
}

fn call1(
    b: &mut ModuleBuilder,
    r: RegionId,
    f: FuncId,
    args: &[ValueId],
    out: EdgeFact,
) -> TRes<(NodeId, Vec<ValueId>)> {
    Ok(b.emit_apply(r, ApplyTarget::Direct(f), args, &[out], Span::synthetic())?)
}

fn prim1(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    args: &[ValueId],
    out: EdgeFact,
) -> TRes<ValueId> {
    Ok(b.emit_prim(r, op, args, out, Span::synthetic())?.1)
}

fn emit_checked_map_callee(
    b: &mut ModuleBuilder,
    it: &mut Interner,
    nf: SymId,
) -> TRes<(FuncId, RegionId)> {
    let sp = Span::synthetic();
    let (m_ps, i_ps) = (
        ParamSpec::new(EdgeFact::typed(map_ty())),
        ParamSpec::new(small_int_fact()),
    );
    let (fid, body, ps) = b.begin_function(
        it.intern("update_checked"),
        &[m_ps, i_ps.clone(), i_ps],
        false,
        sp,
    )?;
    let has_k = prim1(
        b,
        body,
        PrimOp::MapContains,
        &ps[..2],
        EdgeFact::typed(ZirType::Bool),
    )?;
    let (b_miss, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_nf) = b.emit_const(
        b_miss,
        ConstVal::Atom(nf),
        EdgeFact::typed(ZirType::Atom(Some(nf))),
        sp,
    )?;
    b.set_region_results(b_miss, &[c_nf])?;
    let (b_hit, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let m2 = prim1(b, b_hit, PrimOp::MapSet, &ps, EdgeFact::typed(map_ty()))?;
    b.set_region_results(b_hit, &[m2])?;
    let (_, g_out) = b.emit_gamma(
        body,
        has_k,
        &[],
        &[b_miss, b_hit],
        &[fallible_map_fact(nf)],
        sp,
    )?;
    b.set_region_results(body, &g_out)?;
    Ok((fid, body))
}

fn emit_dummy_2br_gamma(b: &mut ModuleBuilder, r: RegionId, sel: ValueId, ret: ValueId) -> TRes {
    let sp = Span::synthetic();
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b0, &[ret])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b1, &[ret])?;
    let _ = b.emit_gamma(r, sel, &[], &[b0, b1], &[EdgeFact::typed(map_ty())], sp)?;
    Ok(())
}

#[test]
fn codegen_restitute_guard_covers_all_type_passthrough_and_criteria_branches() -> TRes {
    let mut it = Interner::new();
    let (nf, oob, emp) = (
        it.intern("notFound"),
        it.intern("outOfBounds"),
        it.intern("empty"),
    );
    assert!(zir_type_may_carry_atom(&ZirType::Atom(Some(nf))));
    assert!(zir_type_may_carry_atom(&ZirType::Atom(None)));
    assert!(zir_type_may_carry_atom(&ZirType::Unknown));
    assert!(zir_type_may_carry_atom(&ZirType::Union(vec![
        ZirType::Int,
        ZirType::Union(vec![ZirType::Bool, ZirType::Atom(Some(nf))]),
    ])));
    assert!(!zir_type_may_carry_atom(&ZirType::F64));
    assert!(!zir_type_may_carry_atom(&ZirType::Union(vec![
        ZirType::Int,
        ZirType::Bool,
    ])));

    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (f_chk, r_chk) = emit_checked_map_callee(&mut b, &mut it, nf)?;
    let (m_ps, i_ps, a_ps, b_ps) = (
        ParamSpec::new(EdgeFact::typed(map_ty())),
        ParamSpec::new(small_int_fact()),
        ParamSpec::new(EdgeFact::typed(arr_ty())),
        ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
    );
    let out_f = fallible_map_fact(nf);
    let (_, r_wrap, wp) = b.begin_function(
        it.intern("wrap_update"),
        &[m_ps.clone(), i_ps.clone(), i_ps.clone()],
        false,
        sp,
    )?;
    let (_, wo) = call1(&mut b, r_wrap, f_chk, &wp, out_f.clone())?;
    b.set_region_results(r_wrap, &wo)?;

    let a_out = EdgeFact::typed(ZirType::Union(vec![arr_ty(), ZirType::Atom(Some(oob))]));
    let (f_aset, r_aset, asp) = b.begin_function(
        it.intern("wrap_aset"),
        &[a_ps.clone(), i_ps.clone(), i_ps.clone()],
        false,
        sp,
    )?;
    let aso = prim1(&mut b, r_aset, PrimOp::ArraySet, &asp, a_out.clone())?;
    b.set_region_results(r_aset, &[aso])?;

    let pop_out = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Tuple(vec![arr_ty(), ZirType::Int]),
        ZirType::Atom(Some(emp)),
    ]));
    let (_, r_apop, app) = b.begin_function(
        it.intern("wrap_apop"),
        std::slice::from_ref(&a_ps),
        false,
        sp,
    )?;
    let apo = prim1(&mut b, r_apop, PrimOp::ArrayPop, &app, pop_out)?;
    b.set_region_results(r_apop, &[apo])?;

    let (_, r_id, idp) =
        b.begin_function(it.intern("id_arr"), std::slice::from_ref(&a_ps), false, sp)?;
    b.set_region_results(r_id, &idp)?;
    let (_, r_two, twp) = b.begin_function(
        it.intern("two_res"),
        &[a_ps.clone(), a_ps.clone()],
        false,
        sp,
    )?;
    b.set_region_results(r_two, &twp)?;

    let (f_main, r_main, mp) = b.begin_function(
        it.intern("caller"),
        &[
            m_ps.clone(),
            i_ps.clone(),
            i_ps,
            a_ps,
            b_ps,
            ParamSpec::new(out_f.clone()),
            m_ps,
        ],
        true,
        sp,
    )?;
    // 1. Shape 1 ElseBody preserving `update_checked(m, k, v) else #notFound -> m`.
    let (eb_chk, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (n_eb_chk, ebo) = call1(&mut b, eb_chk, f_chk, &mp[..3], out_f.clone())?;
    b.set_region_results(eb_chk, &ebo)?;
    let (eh_chk, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(nf))))],
    )?;
    b.set_region_results(eh_chk, &[mp[0]])?;
    let arm_nf = [ElseArm {
        atom: nf,
        handler: eh_chk,
    }];
    let (_, m_res1) = b.emit_else_handle(
        r_main,
        eb_chk,
        &arm_nf,
        None,
        &[],
        &[EdgeFact::typed(map_ty())],
        sp,
    )?;

    // 2. Shape 1 ElseBody inlining thin `ArraySet` wrapper (`wrap_aset(xs, k, v) else #outOfBounds -> xs`).
    let (eb_aset, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, as_call) = call1(&mut b, eb_aset, f_aset, &[mp[3], mp[1], mp[2]], a_out)?;
    b.set_region_results(eb_aset, &as_call)?;
    let (eh_aset, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob))))],
    )?;
    b.set_region_results(eh_aset, &[mp[3]])?;
    let arm_oob = [ElseArm {
        atom: oob,
        handler: eh_aset,
    }];
    let _ = b.emit_else_handle(
        r_main,
        eb_aset,
        &arm_oob,
        None,
        &[],
        &[EdgeFact::typed(arr_ty())],
        sp,
    )?;

    // 3. Shape 1 ElseBody inlining local-temp `MapMake` call.
    let (eb_tmp, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let local_m = prim1(
        &mut b,
        eb_tmp,
        PrimOp::MapMake,
        &[],
        EdgeFact::typed(map_ty()),
    )?;
    let (n_eb_tmp, tmp_out) = call1(
        &mut b,
        eb_tmp,
        f_chk,
        &[local_m, mp[1], mp[2]],
        out_f.clone(),
    )?;
    b.set_region_results(eb_tmp, &tmp_out)?;
    let (eh_tmp, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(nf))))],
    )?;
    b.set_region_results(eh_tmp, &m_res1)?;
    let arm_tmp = [ElseArm {
        atom: nf,
        handler: eh_tmp,
    }];
    let _ = b.emit_else_handle(
        r_main,
        eb_tmp,
        &arm_tmp,
        None,
        &[],
        &[EdgeFact::typed(map_ty())],
        sp,
    )?;

    // 4. Shape 2 Gamma tag-guards (`Not(AtomIs)` and `IsAnyAtom`) + negative selectors + non-atom out.
    let b_fact = EdgeFact::typed(ZirType::Bool);
    let (n_g_not, g_not_out) = call1(
        &mut b,
        r_main,
        f_chk,
        &[m_res1[0], mp[1], mp[2]],
        out_f.clone(),
    )?;
    let is_nf = prim1(
        &mut b,
        r_main,
        PrimOp::AtomIs(nf),
        &g_not_out,
        b_fact.clone(),
    )?;
    let not_nf = prim1(&mut b, r_main, PrimOp::Not, &[is_nf], b_fact.clone())?;
    emit_dummy_2br_gamma(&mut b, r_main, not_nf, m_res1[0])?;

    let (n_g_any, g_any_out) = call1(&mut b, r_main, f_chk, &[mp[6], mp[1], mp[2]], out_f)?;
    let any_at = prim1(
        &mut b,
        r_main,
        PrimOp::IsAnyAtom,
        &g_any_out,
        b_fact.clone(),
    )?;
    let (gb_any_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb_any_ok, &g_any_out)?;
    let (gb_any_err, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb_any_err, &[mp[6]])?;
    let _ = b.emit_gamma(
        r_main,
        any_at,
        &[],
        &[gb_any_ok, gb_any_err],
        &[EdgeFact::typed(map_ty())],
        sp,
    )?;

    emit_dummy_2br_gamma(&mut b, r_main, mp[4], m_res1[0])?;
    let eq_sel = prim1(&mut b, r_main, PrimOp::Eq, &mp[1..3], b_fact.clone())?;
    emit_dummy_2br_gamma(&mut b, r_main, eq_sel, m_res1[0])?;
    let param_at = prim1(&mut b, r_main, PrimOp::AtomIs(nf), &[mp[5]], b_fact.clone())?;
    emit_dummy_2br_gamma(&mut b, r_main, param_at, m_res1[0])?;

    let (n_g_non_atom, non_atom_out) = call1(
        &mut b,
        r_main,
        f_chk,
        &[mp[5], mp[1], mp[2]],
        EdgeFact::typed(map_ty()),
    )?;
    let non_atom_test = prim1(
        &mut b,
        r_main,
        PrimOp::IsAnyAtom,
        &non_atom_out,
        b_fact.clone(),
    )?;
    emit_dummy_2br_gamma(&mut b, r_main, non_atom_test, m_res1[0])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb1, &m_res1)?;
    let _ = b.emit_gamma(
        r_main,
        non_atom_test,
        &[],
        &[gb1],
        &[EdgeFact::typed(map_ty())],
        sp,
    )?;

    b.set_region_results(r_main, &m_res1)?;
    b.set_entry(f_main);
    let m = b.finish();
    validate_module(&m)?;

    assert!(!is_restitutable_passthrough_callee(&m, r_chk));
    assert!(is_restitutable_passthrough_callee(&m, r_wrap));
    assert!(is_restitutable_passthrough_callee(&m, r_aset));
    assert!(is_restitutable_passthrough_callee(&m, r_apop));
    assert!(!is_restitutable_passthrough_callee(&m, r_id));
    assert!(!is_restitutable_passthrough_callee(&m, r_two));
    assert!(!is_restitutable_passthrough_callee(&m, RegionId(999)));
    assert!(!is_shape1_else_body_root(&m, RegionId(999), n_eb_chk));

    let eb_srcs = FastHashSet::default();
    assert!(breaks_call_restitution(
        &m,
        eb_chk,
        n_eb_chk,
        r_chk,
        &mp[..3],
        &ebo,
        &eb_srcs
    ));
    assert!(!breaks_call_restitution(
        &m,
        eb_chk,
        n_eb_chk,
        r_chk,
        &mp[..3],
        &[],
        &eb_srcs
    ));
    assert!(!breaks_call_restitution(
        &m,
        eb_chk,
        n_eb_chk,
        r_chk,
        &mp[1..3],
        &ebo,
        &eb_srcs
    ));

    let mut subst = FastHashMap::default();
    subst.insert(local_m, mp[0]);
    assert!(breaks_call_restitution_with_subst(
        &m, eb_tmp, n_eb_tmp, r_chk, &eb_srcs, &subst
    ));

    let main_nodes = &m.regions.get(r_main).ok_or("r_main")?.nodes;
    let main_srcs = collect_region_gamma_guard_sources(&m, r_main, main_nodes);
    assert!(main_srcs.contains(&n_g_not) && main_srcs.contains(&n_g_any));
    // `n_g_not` passes local NodeOutput `m_res1[0]`, whereas `n_g_any` passes RegionParam `mp[6]`!
    assert!(!breaks_call_restitution(
        &m,
        r_main,
        n_g_not,
        r_chk,
        &[m_res1[0], mp[1], mp[2]],
        &g_not_out,
        &main_srcs
    ));
    assert!(breaks_call_restitution(
        &m,
        r_main,
        n_g_any,
        r_chk,
        &[mp[6], mp[1], mp[2]],
        &g_any_out,
        &main_srcs
    ));
    assert!(!breaks_call_restitution(
        &m,
        r_main,
        n_g_non_atom,
        r_chk,
        &[mp[5], mp[1], mp[2]],
        &non_atom_out,
        &main_srcs
    ));

    assert!(!breaks_call_restitution_with_subst(
        &m,
        r_main,
        n_g_non_atom,
        r_chk,
        &eb_srcs,
        &subst
    ));
    let mut cyc = FastHashMap::default();
    cyc.insert(mp[0], mp[0]);
    assert_eq!(resolve_subst(&cyc, mp[0]), mp[0]);
    let mut chain = FastHashMap::default();
    chain.insert(mp[0], mp[1]);
    chain.insert(mp[1], mp[2]);
    assert_eq!(resolve_subst(&chain, mp[0]), mp[2]);
    let mut m_sub = m.clone();
    apply_subst_in_regions(&mut m_sub, &[RegionId(999)], &chain);
    assert!(!zir_type_may_carry_atom(&ZirType::Union(vec![
        ZirType::Int,
        ZirType::Union(vec![ZirType::Bool]),
    ])));
    assert!(!is_shape1_else_body_root(&m, r_two, n_eb_chk));
    let mut m_bad = m.clone();
    if let Some(reg) = m_bad.regions.get_mut(eb_chk) {
        reg.results.clear();
    }
    assert!(!is_shape1_else_body_root(&m_bad, eb_chk, n_eb_chk));
    assert!(!is_restitutable_passthrough_callee(&m_bad, eb_chk));
    if let Some(reg) = m_bad.regions.get_mut(eb_chk) {
        reg.results.push(ValueId(9999));
    }
    assert!(!is_restitutable_passthrough_callee(&m_bad, eb_chk));
    assert!(!is_shape1_else_body_root(&m_bad, eb_chk, n_eb_chk));

    // Pre-codegen `inline_small_leaf_calls` + `maybe_inline_leaf_calls` preserve Shape 1 & Shape 2.
    let mut inlined = m.clone();
    // Inlined: `wrap_update`, `eb_aset`, `eb_tmp`, `n_g_not`, `n_g_non_atom` (5);
    // preserved: `n_eb_chk` (Shape 1) and `n_g_any` (Shape 2).
    assert_eq!(inline_small_leaf_calls(&mut inlined), 5);
    let mut active_zir = None;
    let mut active_rc = None;
    maybe_inline_leaf_calls(true, &m, &mut active_zir, &mut active_rc)?;
    let final_zir = active_zir.ok_or("expected active_zir")?;
    let final_rc = active_rc.ok_or("expected active_rc")?;
    verify_rc_balance(&final_zir, &final_rc)?;
    let orig_rc = plan_module_rc(&m)?;
    assert_eq!(final_rc.restitute_count(), 3);
    assert!(final_rc.restitute_count() >= orig_rc.restitute_count());
    Ok(())
}
