//! Unit tests for `inline_restitute_guard.rs` covering Shape 1 (`ElseBody`),
//! Shape 2 (`Gamma` tag-guard), argument locality, atom outputs, and pass-throughs.

use super::*;
use crate::inline_leaf::inline_small_leaf_calls;
use crate::inline_small::{InlineSmallConfig, inline_small_helpers};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, ElseArm, IntInterval, ModuleBuilder, ParamSpec, validate_module,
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
        100.into(),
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
        &[ps[0], ps[1]],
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
    let m2 = prim1(
        b,
        b_hit,
        PrimOp::MapSet,
        &[ps[0], ps[1], ps[2]],
        EdgeFact::typed(map_ty()),
    )?;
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

#[test]
fn type_atom_and_passthrough_classifiers_cover_all_variants() -> TRes {
    let mut it = Interner::new();
    let (nf, emp) = (it.intern("notFound"), it.intern("empty"));
    assert!(zir_type_may_carry_atom(&ZirType::Atom(Some(nf))));
    assert!(zir_type_may_carry_atom(&ZirType::Atom(None)));
    assert!(zir_type_may_carry_atom(&ZirType::Unknown));
    assert!(zir_type_may_carry_atom(&ZirType::Union(vec![
        ZirType::Int,
        ZirType::Union(vec![ZirType::Bool, ZirType::Atom(Some(nf))]),
    ])));
    assert!(!zir_type_may_carry_atom(&ZirType::F64));
    assert!(!zir_type_may_carry_atom(&map_ty()));
    assert!(!zir_type_may_carry_atom(&ZirType::Union(vec![
        ZirType::Int,
        ZirType::F64,
    ])));

    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (f_chk, r_chk) = emit_checked_map_callee(&mut b, &mut it, nf)?;
    let (m_ps, i_ps, a_ps) = (
        ParamSpec::new(EdgeFact::typed(map_ty())),
        ParamSpec::new(small_int_fact()),
        ParamSpec::new(EdgeFact::typed(arr_ty())),
    );
    let (_, r_wrap, wp) = b.begin_function(
        it.intern("wrap_update"),
        &[m_ps, i_ps.clone(), i_ps.clone()],
        false,
        sp,
    )?;
    let (_, wo) = call1(&mut b, r_wrap, f_chk, &wp, fallible_map_fact(nf))?;
    b.set_region_results(r_wrap, &wo)?;

    let a_out = EdgeFact::typed(ZirType::Union(vec![arr_ty(), ZirType::Atom(Some(nf))]));
    let (_, r_aset, asp) = b.begin_function(
        it.intern("wrap_aset"),
        &[a_ps.clone(), i_ps.clone(), i_ps],
        false,
        sp,
    )?;
    let aso = prim1(&mut b, r_aset, PrimOp::ArraySet, &asp, a_out)?;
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
    let (_, r_two, twp) =
        b.begin_function(it.intern("two_res"), &[a_ps.clone(), a_ps], false, sp)?;
    b.set_region_results(r_two, &twp)?;

    let m = b.finish();
    validate_module(&m)?;
    assert!(!is_restitutable_passthrough_callee(&m, r_chk));
    assert!(is_restitutable_passthrough_callee(&m, r_wrap));
    assert!(is_restitutable_passthrough_callee(&m, r_aset));
    assert!(is_restitutable_passthrough_callee(&m, r_apop));
    assert!(!is_restitutable_passthrough_callee(&m, r_id));
    assert!(!is_restitutable_passthrough_callee(&m, r_two));
    assert!(!is_restitutable_passthrough_callee(&m, RegionId(999)));
    Ok(())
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

fn emit_else1(b: &mut ModuleBuilder, r: RegionId, eb: RegionId, nf: SymId, ret: ValueId) -> TRes {
    let sp = Span::synthetic();
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(nf))))],
    )?;
    b.set_region_results(eh, &[ret])?;
    let arm = ElseArm {
        atom: nf,
        handler: eh,
    };
    let _ = b.emit_else_handle(r, eb, &[arm], None, &[], &[EdgeFact::typed(map_ty())], sp)?;
    Ok(())
}

#[test]
fn shape1_shape2_and_all_four_criteria_positive_and_negative_branches() -> TRes {
    let mut it = Interner::new();
    let nf = it.intern("notFound");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (f_chk, r_chk) = emit_checked_map_callee(&mut b, &mut it, nf)?;
    let (m_ps, i_ps, b_ps) = (
        ParamSpec::new(EdgeFact::typed(map_ty())),
        ParamSpec::new(small_int_fact()),
        ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
    );
    let out_f = fallible_map_fact(nf);
    let (_, r_wrap, wp) = b.begin_function(
        it.intern("wrap"),
        &[m_ps.clone(), i_ps.clone(), i_ps.clone()],
        false,
        sp,
    )?;
    let (_, wo) = call1(&mut b, r_wrap, f_chk, &wp, out_f.clone())?;
    b.set_region_results(r_wrap, &wo)?;

    let (f_scal, r_scal, sp_p) = b.begin_function(
        it.intern("map_has"),
        &[m_ps.clone(), i_ps.clone()],
        false,
        sp,
    )?;
    let ho = prim1(
        &mut b,
        r_scal,
        PrimOp::MapContains,
        &sp_p,
        EdgeFact::typed(ZirType::Bool),
    )?;
    b.set_region_results(r_scal, &[ho])?;

    let (f_main, r_main, mp) = b.begin_function(
        it.intern("caller"),
        &[
            m_ps,
            i_ps.clone(),
            i_ps,
            b_ps,
            ParamSpec::new(out_f.clone()),
        ],
        true,
        sp,
    )?;
    let (eb1, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (n_pre, _) = call1(
        &mut b,
        eb1,
        f_scal,
        &mp[..2],
        EdgeFact::typed(ZirType::Bool),
    )?;
    let (n_eb_root, eb_out) = call1(&mut b, eb1, f_chk, &mp[..3], out_f.clone())?;
    b.set_region_results(eb1, &eb_out)?;
    emit_else1(&mut b, r_main, eb1, nf, mp[0])?;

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
    emit_else1(&mut b, r_main, eb_tmp, nf, mp[0])?;

    let b_fact = EdgeFact::typed(ZirType::Bool);
    let (n_g_chk, g_chk_out) = call1(&mut b, r_main, f_chk, &mp[..3], out_f.clone())?;
    let is_nf = prim1(
        &mut b,
        r_main,
        PrimOp::AtomIs(nf),
        &g_chk_out,
        b_fact.clone(),
    )?;
    let not_nf = prim1(&mut b, r_main, PrimOp::Not, &[is_nf], b_fact.clone())?;
    emit_dummy_2br_gamma(&mut b, r_main, not_nf, mp[0])?;

    let (n_g_any, g_any_out) = call1(&mut b, r_main, f_chk, &mp[..3], out_f)?;
    let any_at = prim1(
        &mut b,
        r_main,
        PrimOp::IsAnyAtom,
        &g_any_out,
        b_fact.clone(),
    )?;
    emit_dummy_2br_gamma(&mut b, r_main, any_at, mp[0])?;

    // Negative Gamma selectors: param bool, PrimOp::Eq, AtomIs(param), 1-branch Gamma, non-atom out.
    emit_dummy_2br_gamma(&mut b, r_main, mp[3], mp[0])?;
    let eq_sel = prim1(&mut b, r_main, PrimOp::Eq, &mp[1..3], b_fact.clone())?;
    emit_dummy_2br_gamma(&mut b, r_main, eq_sel, mp[0])?;
    let param_at = prim1(&mut b, r_main, PrimOp::AtomIs(nf), &[mp[4]], b_fact.clone())?;
    emit_dummy_2br_gamma(&mut b, r_main, param_at, mp[0])?;

    let (n_plain, plain_out) = call1(&mut b, r_main, f_chk, &mp[..3], EdgeFact::typed(map_ty()))?;
    let fake_any = prim1(
        &mut b,
        r_main,
        PrimOp::IsAnyAtom,
        &plain_out,
        b_fact.clone(),
    )?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb1, &[mp[0]])?;
    let _ = b.emit_gamma(
        r_main,
        fake_any,
        &[],
        &[gb1],
        &[EdgeFact::typed(map_ty())],
        sp,
    )?;

    let (n_g_non_atom, non_atom_out) =
        call1(&mut b, r_main, f_chk, &mp[..3], EdgeFact::typed(map_ty()))?;
    let non_atom_test = prim1(&mut b, r_main, PrimOp::IsAnyAtom, &non_atom_out, b_fact)?;
    emit_dummy_2br_gamma(&mut b, r_main, non_atom_test, mp[0])?;

    b.set_region_results(r_main, &[mp[0]])?;
    b.set_entry(f_main);
    let m = b.finish();
    validate_module(&m)?;

    let eb1_srcs =
        collect_region_gamma_guard_sources(&m, eb1, &m.regions.get(eb1).ok_or("eb1")?.nodes);
    let chk = |r, n, cb, ins: &[ValueId], outs: &[ValueId], gs| {
        breaks_call_restitution(&m, r, n, cb, ins, outs, gs)
    };
    assert!(chk(eb1, n_eb_root, r_chk, &mp[..3], &eb_out, &eb1_srcs));
    assert!(!chk(eb1, n_eb_root, r_wrap, &mp[..3], &eb_out, &eb1_srcs));
    assert!(!chk(eb1, n_pre, r_scal, &mp[..2], &eb_out, &eb1_srcs));
    assert!(!chk(eb1, n_eb_root, r_chk, &mp[..3], &[], &eb1_srcs));
    assert!(!chk(eb1, n_eb_root, r_chk, &mp[1..3], &eb_out, &eb1_srcs));
    assert!(!is_shape1_else_body_root(&m, RegionId(999), n_eb_root));

    let empty_subst = FastHashMap::default();
    assert!(!breaks_call_restitution_with_subst(
        &m,
        eb_tmp,
        n_eb_tmp,
        f_chk,
        &eb1_srcs,
        &empty_subst
    ));
    let mut subst = FastHashMap::default();
    subst.insert(local_m, mp[0]);
    assert!(breaks_call_restitution_with_subst(
        &m, eb_tmp, n_eb_tmp, f_chk, &eb1_srcs, &subst
    ));
    assert!(!breaks_call_restitution_with_subst(
        &m,
        eb_tmp,
        n_eb_tmp,
        FuncId(999),
        &eb1_srcs,
        &subst
    ));

    let main_nodes = &m.regions.get(r_main).ok_or("r_main")?.nodes;
    let main_srcs = collect_region_gamma_guard_sources(&m, r_main, main_nodes);
    assert!(main_srcs.contains(&n_g_chk) && main_srcs.contains(&n_g_any));
    assert!(!main_srcs.contains(&n_plain) && main_srcs.contains(&n_g_non_atom));
    assert!(chk(
        r_main,
        n_g_chk,
        r_chk,
        &mp[..3],
        &g_chk_out,
        &main_srcs
    ));
    assert!(chk(
        r_main,
        n_g_any,
        r_chk,
        &mp[..3],
        &g_any_out,
        &main_srcs
    ));
    assert!(!chk(
        r_main,
        n_plain,
        r_chk,
        &mp[..3],
        &plain_out,
        &main_srcs
    ));
    assert!(!chk(
        r_main,
        n_g_non_atom,
        r_chk,
        &mp[..3],
        &non_atom_out,
        &main_srcs
    ));
    assert!(!breaks_call_restitution_with_subst(
        &m,
        r_main,
        n_plain,
        f_chk,
        &main_srcs,
        &empty_subst
    ));

    assert!(!zir_type_may_carry_atom(&ZirType::Union(vec![
        ZirType::Int,
        ZirType::Union(vec![ZirType::Bool]),
    ])));
    assert!(!is_restitutable_passthrough_callee(&m, RegionId(999)));
    let mut m_bad = m.clone();
    if let Some(reg) = m_bad.regions.get_mut(eb1) {
        reg.results.clear();
    }
    assert!(!is_shape1_else_body_root(&m_bad, eb1, n_eb_root));
    assert!(!is_restitutable_passthrough_callee(&m_bad, eb1));
    if let Some(reg) = m_bad.regions.get_mut(eb1) {
        reg.results.push(ValueId(9999));
    }
    assert!(!is_restitutable_passthrough_callee(&m_bad, eb1));
    assert!(!is_shape1_else_body_root(&m_bad, eb1, n_eb_root));

    // Exercise both `true` (skip) and `false` (inline) guard branches in `inline_small` and `inline_leaf`.
    let mut m_small = m.clone();
    let st = inline_small_helpers(&mut m_small, &InlineSmallConfig::default());
    assert_eq!(st.inlined_calls, 5);
    validate_module(&m_small)?;
    let mut m_leaf = m;
    let rep = inline_small_leaf_calls(&mut m_leaf);
    assert_eq!(rep.calls_inlined, 5);
    validate_module(&m_leaf)?;
    Ok(())
}

#[test]
fn rec_fuse_analyze_rec_trmc_pure_and_stage2_rejects() -> Result<(), Box<dyn std::error::Error>> {
    use crate::rec_fuse::analyze::AnalyzeIdx;
    use crate::rec_fuse::analyze_rec::{detect_trmc_list, detect_trmc_stage2};
    use zed_intern::SymId;
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget as AT, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind as RK,
        ZirType,
    };
    let (fi, fb, fa, s) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::Atom(Some(SymId(9)))),
        Span::synthetic(),
    );
    let ps = || ParamSpec::new(fi.clone());
    for extra in [false, true] {
        let mut b = ModuleBuilder::new();
        let (f, r, p) = b.begin_function(SymId(21), &[ps(), ps()], true, s)?;
        let (_, nc) = b.emit_const(r, ConstVal::Atom(SymId(9)), fa.clone(), s)?;
        let (_, eq) = b.emit_prim(r, PrimOp::Eq, &[p[0], nc], fb.clone(), s)?;
        let rp = if extra { vec![ps()] } else { vec![] };
        let (eb, _) = b.create_region(RK::GammaBranch, &rp)?;
        let (_, bc) = b.emit_const(eb, ConstVal::Atom(SymId(9)), fa.clone(), s)?;
        b.set_region_results(eb, &[bc])?;
        let (rb, _) = b.create_region(RK::GammaBranch, &rp)?;
        let (_, rc) = b.emit_apply(
            rb,
            AT::Direct(f),
            &[p[0], p[1]],
            std::slice::from_ref(&fi),
            s,
        )?;
        let (_, tm) = b.emit_prim(rb, PrimOp::TupleMake, &[p[0], rc[0]], fi.clone(), s)?;
        b.set_region_results(rb, &[tm])?;
        let fwds = if extra { vec![p[1]] } else { vec![] };
        let (_, g) = b.emit_gamma(r, eq, &fwds, &[rb, eb], std::slice::from_ref(&fi), s)?;
        b.set_region_results(r, &[g[0]])?;
        let m = b.finish();
        let idx = AnalyzeIdx::build(&m)?;
        let trmc = detect_trmc_list(&m, &idx, f).expect("pure trmc detected");
        assert!(detect_trmc_stage2(&m, &idx, trmc).is_none());
    }
    Ok(())
}
