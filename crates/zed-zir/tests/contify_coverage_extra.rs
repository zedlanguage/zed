//! Additional adversarial coverage tests for closing refinement, nested
//! EnterGroup-to-EnterGroup exits, invalid-IR rejection, uncalled cycles,
//! parameter-merge escapes, and asymmetric LCA depth orders.

mod common;

use std::error::Error;

use common::{EvalVal, assert_contify_contract};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, ContifyDecision, ContifySkipReason, EdgeFact, FuncId, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, analyze_contification, contify_module,
    contify_module_in_place,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn invalid_module_rejected_by_all_three_entry_points() {
    let mut bad = ZirModule::new();
    bad.entry = Some(FuncId(99));
    assert!(analyze_contification(&bad).is_err());
    assert!(contify_module(&bad).is_err());
    assert!(contify_module_in_place(&mut bad).is_err());
}

#[test]
fn nested_enter_group_calling_outer_group_and_union_collapse_and_asymmetric_lca() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let union_int_f = EdgeFact::typed(ZirType::Union(vec![ZirType::Int]));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    // `outer_k(u: Int)` hosted at `r0` (called from shallow `br_s` AND directly from inside `br_d`'s
    // inner `EnterGroup` hosted for `inner_k`, exercising `WrapStep::Enter` inside `emit_exit_for_group_call`
    // AND `depth[a] < depth[b]` LCA!). Also `k_u1(Int)` + `k_u2(Union([Int]))` collapses `Union([Int])`!
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("nested_enter_to_outer"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (ok_r, okp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c10) = b.emit_const(ok_r, ConstVal::Int(Int::from(10)), int_f.clone(), syn)?;
    let (_, ok_out) = b.emit_prim(ok_r, PrimOp::Add, &[okp[0], c10], int_f.clone(), syn)?;
    b.set_region_results(ok_r, &[ok_out])?;
    let (_, ok_v) = b.emit_lambda(r0, ok_r, 1, 1, &[], fn_f.clone(), syn)?;

    let (ku_r, kup) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(union_int_f)])?;
    let (_, c20) = b.emit_const(ku_r, ConstVal::Int(Int::from(20)), int_f.clone(), syn)?;
    let (_, ku_out) = b.emit_prim(ku_r, PrimOp::Add, &[kup[0], c20], int_f.clone(), syn)?;
    b.set_region_results(ku_r, &[ku_out])?;
    let (_, ku_v) = b.emit_lambda(r0, ku_r, 1, 1, &[], fn_f.clone(), syn)?;

    // Shallow arm (depth 1): calls `outer_k` and `ku_v`
    let (br_s, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (s0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cs0) = b.emit_apply(
        s0,
        ApplyTarget::Indirect,
        &[ok_v, ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(s0, &cs0)?;
    let (s1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cs1) = b.emit_apply(
        s1,
        ApplyTarget::Indirect,
        &[ku_v, ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(s1, &cs1)?;
    let (_, gs) = b.emit_gamma(
        br_s,
        ps[1],
        &[],
        &[s0, s1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br_s, &gs)?;

    // Deep arm (depth 1 -> 2 -> 3): hosts `inner_k`, AND one branch inside `br_d` calls `outer_k` directly!
    let (br_d, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ik_r, ikp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c2) = b.emit_const(ik_r, ConstVal::Int(Int::from(2)), int_f.clone(), syn)?;
    let (_, ik_out) = b.emit_prim(ik_r, PrimOp::Mul, &[ikp[0], c2], int_f.clone(), syn)?;
    b.set_region_results(ik_r, &[ik_out])?;
    let (_, ik_v) = b.emit_lambda(br_d, ik_r, 1, 1, &[], fn_f, syn)?;

    let (d0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (d0a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cd0a) = b.emit_apply(
        d0a,
        ApplyTarget::Indirect,
        &[ik_v, ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d0a, &cd0a)?;
    let (d0b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cd0b) = b.emit_apply(
        d0b,
        ApplyTarget::Indirect,
        &[ok_v, ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d0b, &cd0b)?;
    let (_, gd0) = b.emit_gamma(
        d0,
        ps[1],
        &[],
        &[d0a, d0b],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d0, &gd0)?;

    let (d1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (d1a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cd1a) = b.emit_apply(
        d1a,
        ApplyTarget::Indirect,
        &[ik_v, ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d1a, &cd1a)?;
    let (d1b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cd1b) = b.emit_apply(
        d1b,
        ApplyTarget::Indirect,
        &[ku_v, ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d1b, &cd1b)?;
    let (_, gd1) = b.emit_gamma(
        d1,
        ps[1],
        &[],
        &[d1a, d1b],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d1, &gd1)?;

    let (_, gd) = b.emit_gamma(
        br_d,
        ps[0],
        &[],
        &[d0, d1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br_d, &gd)?;

    let (_, top_g) = b.emit_gamma(r0, ps[0], &[], &[br_s, br_d], &[int_f], syn)?;
    b.set_region_results(r0, &top_g)?;
    let module = b.finish();

    let (_, stats) = assert_contify_contract(
        &module,
        &interner,
        0,
        &[
            vec![EvalVal::Bool(false), EvalVal::Bool(false), EvalVal::Int(5)],
            vec![EvalVal::Bool(false), EvalVal::Bool(true), EvalVal::Int(5)],
            vec![EvalVal::Bool(true), EvalVal::Bool(false), EvalVal::Int(5)],
            vec![EvalVal::Bool(true), EvalVal::Bool(true), EvalVal::Int(5)],
        ],
    )?;
    assert_eq!(stats.lambdas_contified, 3);
    assert_eq!(stats.join_points_lowered, 3);
    Ok(())
}

#[test]
fn escape_refinement_param_merge_uncalled_cycle_and_unowned_caller() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("refinement_cases"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // (1) Escaping closure `esc` capturing `cap_k` -> `propagate_escape` marks `cap_k` escaped!
    let (ck_r, ckp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(ck_r, &[ckp[0]])?;
    let (ck_n, ck_v) = b.emit_lambda(r0, ck_r, 1, 1, &[], unk_f.clone(), syn)?;

    let (esc_r, ep) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(unk_f.clone())],
    )?;
    let (_, ec) = b.emit_apply(
        esc_r,
        ApplyTarget::Indirect,
        &[ep[1], ep[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(esc_r, &ec)?;
    let (esc_n, esc_v) = b.emit_lambda(r0, esc_r, 1, 1, &[ck_v], unk_f.clone(), syn)?;
    let (_, _) = b.emit_prim(r0, PrimOp::TupleMake, &[esc_v], unk_f.clone(), syn)?;

    // (2) Two distinct lambdas `m1`, `m2` merged into param 0 of `recv` (`Lambda(m1) + Lambda(m2) -> Many`)!
    let (m1_r, m1p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(m1_r, &[m1p[0]])?;
    let (m1_n, m1_v) = b.emit_lambda(r0, m1_r, 1, 1, &[], unk_f.clone(), syn)?;
    let (m2_r, m2p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(m2_r, &[m2p[0]])?;
    let (m2_n, m2_v) = b.emit_lambda(r0, m2_r, 1, 1, &[], unk_f.clone(), syn)?;
    let (rcv_r, rcvp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, rcv_c) = b.emit_apply(
        rcv_r,
        ApplyTarget::Indirect,
        &[rcvp[0], rcvp[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(rcv_r, &rcv_c)?;
    let (_, rcv_v) = b.emit_lambda(r0, rcv_r, 2, 1, &[], unk_f.clone(), syn)?;

    // (3) Unsaturated call passing a lambda as an argument (`propagate_indirect_apply` escape arm!)
    let (a3_r, a3p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(a3_r, &[a3p[0]])?;
    let (a3_n, a3_v) = b.emit_lambda(r0, a3_r, 1, 1, &[], unk_f.clone(), syn)?;
    let (bad2_r, bad2p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    b.set_region_results(bad2_r, &[bad2p[1]])?;
    let (_, bad2_v) = b.emit_lambda(r0, bad2_r, 2, 1, &[], unk_f.clone(), syn)?;
    let (ub0, ubp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk_f.clone())])?;
    let (_, _) = b.emit_apply(
        ub0,
        ApplyTarget::Indirect,
        &[ubp0[0], a3_v],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(ub0, &[ps[1]])?;
    let (ub1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk_f.clone())])?;
    b.set_region_results(ub1, &[ps[1]])?;
    let (_, _) = b.emit_gamma(
        r0,
        ps[0],
        &[bad2_v],
        &[ub0, ub1],
        std::slice::from_ref(&int_f),
        syn,
    )?;

    // (4) Helper function with a non-tail indirect call to local lambda `ul` (`NonTailCall`).
    let (_, helper_r, up) = b.begin_function(
        interner.intern("non_tail_helper"),
        &[ParamSpec::new(int_f.clone())],
        false,
        syn,
    )?;
    let (ul_r, ulp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(ul_r, &[ulp[0]])?;
    let (ul_n, ul_v) = b.emit_lambda(helper_r, ul_r, 1, 1, &[], unk_f.clone(), syn)?;
    let (_, uc) = b.emit_apply(
        helper_r,
        ApplyTarget::Indirect,
        &[ul_v, up[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    let (_, u_add) = b.emit_prim(helper_r, PrimOp::Add, &[uc[0], up[0]], int_f.clone(), syn)?;
    b.set_region_results(helper_r, &[u_add])?;

    // (5) Non-tail call `u_arg(a4)` where `u_arg` is a non-contified lambda, triggering `propagate_closing_refinement`!
    let (a4_r, a4p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(a4_r, &[a4p[0]])?;
    let (a4_n, a4_v) = b.emit_lambda(r0, a4_r, 1, 1, &[], unk_f.clone(), syn)?;
    let (ua_r, uap) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, uac) = b.emit_apply(
        ua_r,
        ApplyTarget::Indirect,
        &[uap[0], uap[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(ua_r, &uac)?;
    let (_, ua_v) = b.emit_lambda(r0, ua_r, 2, 1, &[], unk_f.clone(), syn)?;
    let (_, _) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[ua_v, a4_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;

    // (6) `Gamma` with `m1` and `m2` passed to `rcv_v` in tail branches!
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_m1) = b.emit_apply(
        gb0,
        ApplyTarget::Indirect,
        &[rcv_v, m1_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(gb0, &c_m1)?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_m2) = b.emit_apply(
        gb1,
        ApplyTarget::Indirect,
        &[rcv_v, m2_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(gb1, &c_m2)?;
    let (_, g_end) = b.emit_gamma(r0, ps[0], &[], &[gb0, gb1], &[int_f], syn)?;
    b.set_region_results(r0, &g_end)?;
    let module = b.finish();

    let plan = analyze_contification(&module)?;
    assert_eq!(
        plan.decision(ck_n),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan.decision(esc_n),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan.decision(m1_n),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan.decision(m2_n),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan.decision(a3_n),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan.decision(a4_n),
        Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
    );
    assert_eq!(
        plan.decision(ul_n),
        Some(ContifyDecision::Kept(ContifySkipReason::NonTailCall))
    );
    let _ = unk_f;
    Ok(())
}
