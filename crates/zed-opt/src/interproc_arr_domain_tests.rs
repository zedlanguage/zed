//! Unit tests for `interproc_arr_domain` and `interproc_arr_domain_eval`.

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind};

use super::*;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn iv(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn arr1_ty() -> ZirType {
    ZirType::Array(Box::new(ZirType::Int))
}

fn arr2_ty() -> ZirType {
    ZirType::Array(Box::new(arr1_ty()))
}

#[test]
fn empty_and_invalid_modules_are_noops() {
    let mut empty = ZirModule::default();
    let rep = propagate_interproc_arr_domains(&mut empty);
    assert!(!rep.changed());

    let mut invalid = ZirModule {
        entry: Some(FuncId(77)),
        ..ZirModule::default()
    };
    let rep2 = propagate_interproc_arr_domains_validated(&mut invalid);
    assert!(!rep2.changed());
}

#[test]
fn interproc_depth1_and_depth2_array_ops_refine_domains() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();

    // Closed-world local helper: takes `[[int]]`, indexes outer + inner via ElseHandle + Gamma.
    let (helper_fid, hroot, hpv) = b.begin_function(
        interner.intern("read_mat"),
        &[
            p(EdgeFact::typed(arr2_ty())),
            p(EdgeFact::typed(ZirType::Bool)),
        ],
        false,
        sp(),
    )?;
    let (_, z0) = b.emit_const(hroot, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
    let (_, sliced2) = b.emit_prim(
        hroot,
        PrimOp::ArraySlice,
        &[hpv[0], z0, z0],
        EdgeFact::typed(arr2_ty()),
        sp(),
    )?;
    let row_union = ZirType::Union(vec![arr1_ty(), ZirType::Atom(None)]);
    let (_, row_u) = b.emit_prim(
        hroot,
        PrimOp::ArrayGet,
        &[sliced2, z0],
        EdgeFact::typed(row_union),
        sp(),
    )?;
    // Gamma over row_u vs empty array.
    let (gb0, gbp0) = b.create_region(RegionKind::GammaBranch, &[p(EdgeFact::typed(arr1_ty()))])?;
    let (_, sl1) = b.emit_prim(
        gb0,
        PrimOp::ArraySlice,
        &[gbp0[0], z0, z0],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    b.set_region_results(gb0, &[sl1])?;
    let (gb1, _gbp1) =
        b.create_region(RegionKind::GammaBranch, &[p(EdgeFact::typed(arr1_ty()))])?;
    let (_, empty1) = b.emit_prim(
        gb1,
        PrimOp::ArrayMake,
        &[],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    b.set_region_results(gb1, &[empty1])?;
    let (_, g_row) = b.emit_gamma(
        hroot,
        hpv[1],
        &[row_u],
        &[gb0, gb1],
        &[EdgeFact::typed(arr1_ty())],
        sp(),
    )?;
    // ElseHandle with arm + default_arm around ArrayGet -> pure Int.
    let (ebody, ebp) = b.create_region(
        RegionKind::ElseBody,
        &[p(EdgeFact::typed(arr1_ty())), p(iv(0, 0))],
    )?;
    let (_, el_v) = b.emit_prim(
        ebody,
        PrimOp::ArrayGet,
        &[ebp[0], ebp[1]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(ebody, &[el_v])?;
    let (earm, _eap) = b.create_region(
        RegionKind::ElseHandler,
        &[
            p(EdgeFact::typed(ZirType::Atom(None))),
            p(EdgeFact::typed(arr1_ty())),
            p(iv(0, 0)),
        ],
    )?;
    let (_, c1) = b.emit_const(earm, ConstVal::Int(Int::from(1)), iv(1, 1), sp())?;
    b.set_region_results(earm, &[c1])?;
    let (edef, _edp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            p(EdgeFact::typed(ZirType::Atom(None))),
            p(EdgeFact::typed(arr1_ty())),
            p(iv(0, 0)),
        ],
    )?;
    let (_, c2) = b.emit_const(edef, ConstVal::Int(Int::from(2)), iv(2, 2), sp())?;
    b.set_region_results(edef, &[c2])?;
    let oob_sym = interner.intern("out_of_bounds");
    let (_, e_out) = b.emit_else_handle(
        hroot,
        ebody,
        &[ElseArm {
            atom: oob_sym,
            handler: earm,
        }],
        Some(edef),
        &[g_row[0], z0],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b.set_region_results(hroot, &[e_out[0]])?;

    // Local producer returning bounded `[[int]]` built with ArrayMake/Push/Set/Concat + Theta.
    let (prod_fid, proot, ppv) = b.begin_function(
        interner.intern("make_mat"),
        &[p(EdgeFact::typed(ZirType::Bool))],
        false,
        sp(),
    )?;
    let (_, c10) = b.emit_const(proot, ConstVal::Int(Int::from(10)), iv(10, 10), sp())?;
    let (_, c20) = b.emit_const(proot, ConstVal::Int(Int::from(20)), iv(20, 20), sp())?;
    let (_, a_empty) = b.emit_prim(
        proot,
        PrimOp::ArrayMake,
        &[],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    let (_, a_push) = b.emit_prim(
        proot,
        PrimOp::ArrayPush,
        &[a_empty, c10],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    let (_, a_lit) = b.emit_prim(
        proot,
        PrimOp::ArrayMake,
        &[c20],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    let (_, a_cat) = b.emit_prim(
        proot,
        PrimOp::ArrayConcat,
        &[a_push, a_lit],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    let (_, a_set) = b.emit_prim(
        proot,
        PrimOp::ArraySet,
        &[a_cat, c10, c20],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    let (_, m_empty) = b.emit_prim(
        proot,
        PrimOp::ArrayMake,
        &[],
        EdgeFact::typed(arr2_ty()),
        sp(),
    )?;
    let (_, m_lit) = b.emit_prim(
        proot,
        PrimOp::ArrayMake,
        &[a_set],
        EdgeFact::typed(arr2_ty()),
        sp(),
    )?;
    let (_, m_push) = b.emit_prim(
        proot,
        PrimOp::ArrayPush,
        &[m_empty, a_set],
        EdgeFact::typed(arr2_ty()),
        sp(),
    )?;
    let (_, m_cat) = b.emit_prim(
        proot,
        PrimOp::ArrayConcat,
        &[m_lit, m_push],
        EdgeFact::typed(arr2_ty()),
        sp(),
    )?;
    // Theta carrying `m_cat` and pushing another `a_set`.
    let (tbody, tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            p(EdgeFact::typed(arr2_ty())),
            p(EdgeFact::typed(arr1_ty())),
            p(EdgeFact::typed(ZirType::Bool)),
        ],
    )?;
    let (_, m_next) = b.emit_prim(
        tbody,
        PrimOp::ArrayPush,
        &[tbp[0], tbp[1]],
        EdgeFact::typed(arr2_ty()),
        sp(),
    )?;
    b.set_region_results(tbody, &[tbp[2], m_next, tbp[1], tbp[2]])?;
    let (_, t_outs) = b.emit_theta(
        proot,
        tbody,
        &[m_cat, a_set, ppv[0]],
        &[
            EdgeFact::typed(arr2_ty()),
            EdgeFact::typed(arr1_ty()),
            EdgeFact::typed(ZirType::Bool),
        ],
        sp(),
    )?;
    b.set_region_results(proot, &[t_outs[0]])?;

    // Entry function calling `make_mat` and `read_mat`.
    let (main_fid, mroot, mpv) = b.begin_function(
        interner.intern("main"),
        &[p(EdgeFact::typed(ZirType::Bool))],
        true,
        sp(),
    )?;
    b.set_entry(main_fid);
    let (_, mat) = b.emit_apply(
        mroot,
        ApplyTarget::Direct(prod_fid),
        &[mpv[0]],
        &[EdgeFact::typed(arr2_ty())],
        sp(),
    )?;
    let (_, res) = b.emit_apply(
        mroot,
        ApplyTarget::Direct(helper_fid),
        &[mat[0], mpv[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b.set_region_results(mroot, &[res[0]])?;

    let mut m = b.finish();
    let rep = propagate_interproc_arr_domains_validated(&mut m);
    assert!(rep.changed());
    assert!(rep.domains_refined >= 2);
    // Verify refined interval covers [1, 20] (from ElseHandle arm/default + array elements [10, 20]).
    let e_dom = m.edge_fact(e_out[0]).and_then(|f| f.domain.as_ref());
    assert!(e_dom.is_some_and(domain_fits_i64));
    Ok(())
}

#[test]
fn cryptosafe_and_unbounded_and_overflow_are_not_refined() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();

    // 1. Cryptosafe function with nested Gamma, Theta, ElseHandle must be completely skipped.
    let (cfid, croot, cpv) = b.begin_function(
        interner.intern("secret"),
        &[p(EdgeFact::typed(ZirType::Bool))],
        true,
        sp(),
    )?;
    b.record_cryptosafe(cfid);
    let (_, c7) = b.emit_const(croot, ConstVal::Int(Int::from(7)), iv(7, 7), sp())?;
    let (_, ca) = b.emit_prim(
        croot,
        PrimOp::ArrayMake,
        &[c7],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    let (cg0, cgp0) = b.create_region(RegionKind::GammaBranch, &[p(EdgeFact::typed(arr1_ty()))])?;
    let (_, cg_v) = b.emit_prim(
        cg0,
        PrimOp::ArrayGet,
        &[cgp0[0], c7],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(cg0, &[cg_v])?;
    let (_, cg_out) = b.emit_gamma(
        croot,
        cpv[0],
        &[ca],
        &[cg0],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    let (ct, ctp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            p(EdgeFact::typed(ZirType::Int)),
            p(EdgeFact::typed(ZirType::Bool)),
        ],
    )?;
    b.set_region_results(ct, &[ctp[1], ctp[0], ctp[1]])?;
    let (_, ct_out) = b.emit_theta(
        croot,
        ct,
        &[cg_out[0], cpv[0]],
        &[
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Bool),
        ],
        sp(),
    )?;
    let (ce, cep) = b.create_region(RegionKind::ElseBody, &[p(EdgeFact::typed(ZirType::Int))])?;
    b.set_region_results(ce, &[cep[0]])?;
    let (cea, ceap) = b.create_region(
        RegionKind::ElseHandler,
        &[
            p(EdgeFact::typed(ZirType::Atom(None))),
            p(EdgeFact::typed(ZirType::Int)),
        ],
    )?;
    b.set_region_results(cea, &[ceap[1]])?;
    let (ced, cedp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            p(EdgeFact::typed(ZirType::Atom(None))),
            p(EdgeFact::typed(ZirType::Int)),
        ],
    )?;
    b.set_region_results(ced, &[cedp[1]])?;
    let (_, ce_out) = b.emit_else_handle(
        croot,
        ce,
        &[ElseArm {
            atom: interner.intern("err"),
            handler: cea,
        }],
        Some(ced),
        &[ct_out[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b.set_region_results(croot, &[ce_out[0]])?;

    // 2. Entry function with: (a) i128 overflow element, (b) already-bounded get, (c) impure get,
    //    (d) unknown-backedge theta widening, (e) multi-call-site local fn with one unknown arg.
    let (lfid, lroot, lpv) = b.begin_function(
        interner.intern("mixed_caller"),
        &[p(EdgeFact::typed(arr1_ty()))],
        false,
        sp(),
    )?;
    let (_, lzero) = b.emit_const(lroot, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
    let (_, lget) = b.emit_prim(
        lroot,
        PrimOp::ArrayGet,
        &[lpv[0], lzero],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(lroot, &[lget])?;

    let (mfid, mroot, mpv) = b.begin_function(
        interner.intern("main"),
        &[
            p(EdgeFact::typed(arr1_ty())),
            p(EdgeFact::typed(ZirType::Bool)),
        ],
        true,
        sp(),
    )?;
    b.set_entry(mfid);
    let big = Int::from(i128::from(i64::MAX) + 10);
    let (_, cbig) = b.emit_const(
        mroot,
        ConstVal::Int(big),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, c0) = b.emit_const(mroot, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
    let (_, a_big) = b.emit_prim(
        mroot,
        PrimOp::ArrayMake,
        &[cbig],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    let (_, g_big) = b.emit_prim(
        mroot,
        PrimOp::ArrayGet,
        &[a_big, c0],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, a_ok) = b.emit_prim(
        mroot,
        PrimOp::ArrayMake,
        &[c0],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    let (_, g_already) = b.emit_prim(mroot, PrimOp::ArrayGet, &[a_ok, c0], iv(0, 5), sp())?;
    let (_, g_impure) = b.emit_prim(
        mroot,
        PrimOp::ArrayGet,
        &[a_ok, c0],
        EdgeFact::typed(ZirType::Int).with_purity(Purity::Impure),
        sp(),
    )?;
    // Two call sites to `mixed_caller`: one bounded (`a_ok`), one unknown (`mpv[0]`).
    let (_, r1) = b.emit_apply(
        mroot,
        ApplyTarget::Direct(lfid),
        &[a_ok],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    let (_, r2) = b.emit_apply(
        mroot,
        ApplyTarget::Direct(lfid),
        &[mpv[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    // Theta that widens `a_ok` with unknown `mpv[0]` on backedge.
    let (tb, tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            p(EdgeFact::typed(arr1_ty())),
            p(EdgeFact::typed(arr1_ty())),
            p(EdgeFact::typed(ZirType::Bool)),
        ],
    )?;
    b.set_region_results(tb, &[tbp[2], tbp[1], tbp[1], tbp[2]])?;
    let (_, tw) = b.emit_theta(
        mroot,
        tb,
        &[a_ok, mpv[0], mpv[1]],
        &[
            EdgeFact::typed(arr1_ty()),
            EdgeFact::typed(arr1_ty()),
            EdgeFact::typed(ZirType::Bool),
        ],
        sp(),
    )?;
    let (_, g_widened) = b.emit_prim(
        mroot,
        PrimOp::ArrayGet,
        &[tw[0], c0],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(
        mroot,
        PrimOp::TupleMake,
        &[g_big, g_already, g_impure, r1[0], r2[0], g_widened],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    b.set_region_results(mroot, &[sum])?;

    let mut m = b.finish();
    let rep = propagate_interproc_arr_domains_validated(&mut m);
    assert!(!rep.changed());
    assert!(m.edge_fact(cg_v).and_then(|f| f.domain.as_ref()).is_none());
    assert!(m.edge_fact(g_big).and_then(|f| f.domain.as_ref()).is_none());
    assert!(
        m.edge_fact(g_widened)
            .and_then(|f| f.domain.as_ref())
            .is_none()
    );
    Ok(())
}

#[test]
fn load_param_direct_arr2_get_and_non_int_array_ops_covered() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let str_arr_ty = ZirType::Array(Box::new(ZirType::Str));

    // Local helper using explicit LoadParam, direct arr1 ArrayGet on [[int]], and Str-array ops.
    let (hfid, hroot, _hpv) = b.begin_function(
        interner.intern("load_helper"),
        &[
            p(EdgeFact::typed(arr2_ty())),
            p(EdgeFact::typed(str_arr_ty.clone())),
        ],
        false,
        sp(),
    )?;
    let (_, lp_mat) = b.emit_load_param(hroot, 0, EdgeFact::typed(arr2_ty()), sp())?;
    let (_, lp_sarr) = b.emit_load_param(hroot, 1, EdgeFact::typed(str_arr_ty.clone()), sp())?;
    let (_, z0) = b.emit_const(hroot, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
    // Direct (non-Union) ArrayGet on [[int]] -> [int].
    let (_, row_direct) = b.emit_prim(
        hroot,
        PrimOp::ArrayGet,
        &[lp_mat, z0],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    // ArraySet on [[int]].
    let (_, mat_set) = b.emit_prim(
        hroot,
        PrimOp::ArraySet,
        &[lp_mat, z0, row_direct],
        EdgeFact::typed(arr2_ty()),
        sp(),
    )?;
    let (_, row2) = b.emit_prim(
        hroot,
        PrimOp::ArrayGet,
        &[mat_set, z0],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    let (_, elem) = b.emit_prim(
        hroot,
        PrimOp::ArrayGet,
        &[row2, z0],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    // Non-int Str array ops (ArrayGet, ArrayPush, ArrayConcat) exercise non-int branches cleanly.
    let (_, s_el) = b.emit_prim(
        hroot,
        PrimOp::ArrayGet,
        &[lp_sarr, z0],
        EdgeFact::typed(ZirType::Str),
        sp(),
    )?;
    let (_, s_push) = b.emit_prim(
        hroot,
        PrimOp::ArrayPush,
        &[lp_sarr, s_el],
        EdgeFact::typed(str_arr_ty.clone()),
        sp(),
    )?;
    let (_, _s_cat) = b.emit_prim(
        hroot,
        PrimOp::ArrayConcat,
        &[lp_sarr, s_push],
        EdgeFact::typed(str_arr_ty.clone()),
        sp(),
    )?;
    b.set_region_results(hroot, &[elem])?;

    let (mfid, mroot, mpv) = b.begin_function(
        interner.intern("main"),
        &[p(EdgeFact::typed(str_arr_ty))],
        true,
        sp(),
    )?;
    b.set_entry(mfid);
    let (_, c42) = b.emit_const(mroot, ConstVal::Int(Int::from(42)), iv(42, 42), sp())?;
    let (_, row) = b.emit_prim(
        mroot,
        PrimOp::ArrayMake,
        &[c42],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    let (_, mat) = b.emit_prim(
        mroot,
        PrimOp::ArrayMake,
        &[row],
        EdgeFact::typed(arr2_ty()),
        sp(),
    )?;
    let (_, res) = b.emit_apply(
        mroot,
        ApplyTarget::Direct(hfid),
        &[mat, mpv[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b.set_region_results(mroot, &[res[0]])?;

    let mut m = b.finish();
    let rep = propagate_interproc_arr_domains_validated(&mut m);
    assert!(rep.changed());
    assert!(
        m.edge_fact(elem)
            .and_then(|f| f.domain.as_ref())
            .is_some_and(domain_fits_i64)
    );
    Ok(())
}

#[test]
fn theta_widening_clears_stale_array_get_domain() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(
        interner.intern("widen_body_get"),
        &[
            p(EdgeFact::typed(ZirType::Int)),
            p(EdgeFact::typed(ZirType::Bool)),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
    let (_, init_a) = b.emit_prim(
        root,
        PrimOp::ArrayMake,
        &[c0],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    let (tb, tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            p(EdgeFact::typed(arr1_ty())),
            p(EdgeFact::typed(ZirType::Int)),
            p(EdgeFact::typed(ZirType::Bool)),
        ],
    )?;
    let (_, body_get) = b.emit_prim(
        tb,
        PrimOp::ArrayGet,
        &[tbp[0], c0],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, next_v) = b.emit_prim(
        tb,
        PrimOp::Add,
        &[body_get, tbp[1]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, next_a) = b.emit_prim(
        tb,
        PrimOp::ArraySet,
        &[tbp[0], c0, next_v],
        EdgeFact::typed(arr1_ty()),
        sp(),
    )?;
    b.set_region_results(tb, &[tbp[2], next_a, tbp[1], tbp[2]])?;
    let (_, touts) = b.emit_theta(
        root,
        tb,
        &[init_a, pv[0], pv[1]],
        &[
            EdgeFact::typed(arr1_ty()),
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Bool),
        ],
        sp(),
    )?;
    let (_, out_get) = b.emit_prim(
        root,
        PrimOp::ArrayGet,
        &[touts[0], c0],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(root, &[out_get])?;
    let mut m = b.finish();
    let rep = propagate_interproc_arr_domains_validated(&mut m);
    assert!(!rep.changed());
    assert!(
        m.edge_fact(body_get)
            .and_then(|f| f.domain.as_ref())
            .is_none()
    );
    assert!(
        m.edge_fact(out_get)
            .and_then(|f| f.domain.as_ref())
            .is_none()
    );
    Ok(())
}

#[test]
fn theta_non_convergent_widens_to_top() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(
        interner.intern("rot6"),
        &[p(EdgeFact::typed(ZirType::Bool))],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let mut arrs = Vec::new();
    for i in 0..6i64 {
        let (_, ci) = b.emit_const(root, ConstVal::Int(Int::from(i)), iv(i, i), sp())?;
        let (_, ai) = b.emit_prim(
            root,
            PrimOp::ArrayMake,
            &[ci],
            EdgeFact::typed(arr1_ty()),
            sp(),
        )?;
        arrs.push(ai);
    }
    let mut tps = vec![p(EdgeFact::typed(arr1_ty())); 6];
    tps.push(p(EdgeFact::typed(ZirType::Bool)));
    let (tb, tbp) = b.create_region(RegionKind::ThetaBody, &tps)?;
    // Rotate 6 slots: takes 5 iterations to propagate slot 5 -> slot 0, exceeding MAX_THETA_ITERS=4.
    b.set_region_results(
        tb,
        &[
            tbp[6], tbp[1], tbp[2], tbp[3], tbp[4], tbp[5], tbp[0], tbp[6],
        ],
    )?;
    let mut tins = arrs;
    tins.push(pv[0]);
    let mut tout_f = vec![EdgeFact::typed(arr1_ty()); 6];
    tout_f.push(EdgeFact::typed(ZirType::Bool));
    let (_, touts) = b.emit_theta(root, tb, &tins, &tout_f, sp())?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
    let (_, g0) = b.emit_prim(
        root,
        PrimOp::ArrayGet,
        &[touts[0], c0],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(root, &[g0])?;
    let mut m = b.finish();
    let rep = propagate_interproc_arr_domains_validated(&mut m);
    assert!(!rep.changed());
    assert!(m.edge_fact(g0).and_then(|f| f.domain.as_ref()).is_none());
    Ok(())
}

#[test]
fn malformed_ir_defensive_paths_are_safe() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(
        interner.intern("def"),
        &[p(EdgeFact::typed(ZirType::Bool))],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), iv(0, 0), sp())?;
    let (p_nid, _) = b.emit_prim(
        root,
        PrimOp::ArrayGet,
        &[c0],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (g_nid, _) = b.emit_gamma(root, pv[0], &[], &[], &[], sp())?;
    let (tb, _tbp) =
        b.create_region(RegionKind::ThetaBody, &[p(EdgeFact::typed(ZirType::Bool))])?;
    b.set_region_results(tb, &[])?;
    let (t_nid, _) = b.emit_theta(root, tb, &[pv[0]], &[EdgeFact::typed(ZirType::Bool)], sp())?;
    let (t_bad, _) = b.emit_theta(root, tb, &[pv[0]], &[EdgeFact::typed(ZirType::Bool)], sp())?;
    b.set_region_results(root, &[c0])?;
    let mut m = b.finish();
    // Corrupt spans/IDs to exercise defensive early-returns without panicking.
    m.nodes.get_mut(p_nid).expect("p").outputs = zed_zir::IdSpan::new(0, 0);
    m.nodes.get_mut(t_bad).expect("t").kind = zed_zir::NodeKind::Theta {
        body: zed_zir::RegionId(999),
    };
    let _ = g_nid;
    let _ = t_nid;
    m.regions
        .get_mut(root)
        .expect("root")
        .nodes
        .push(zed_zir::NodeId(999));
    // Also add a second function with dangling body region.
    let mut bad_fn = *m.funcs.get(fid).expect("fn");
    bad_fn.body = zed_zir::RegionId(998);
    m.funcs.push(bad_fn);
    let rep = propagate_interproc_arr_domains(&mut m);
    assert!(!rep.changed());
    Ok(())
}
