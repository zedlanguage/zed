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
    ApplyTarget, ConstVal, ContifyDecision, ContifySkipReason, EdgeFact, ModuleBuilder, ParamSpec,
    PortOp, PrimOp, RegionKind, ZirType, analyze_contification, contify_module,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn uncalled_cycle_unknown_callee_arg_post_tail_use_and_lca_dom_order() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let port_sym = interner.intern("p");
    let state_f = EdgeFact::typed(ZirType::State(port_sym));

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("dom_and_tail_edges"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(state_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // (1) Uncalled lambda `dead_u(p)` calls `p(arg_lam)` (`ValFlow::None` callee) while
    //     `arg_lam` is tail-called once -> exercises `mark_unknown_callee_args_escaped` (`Escapes`!).
    let (arg_lam_r, alp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(arg_lam_r, &[alp[0]])?;
    let (arg_lam_n, arg_lam_v) = b.emit_lambda(r0, arg_lam_r, 1, 1, &[], fn_f.clone(), syn)?;

    let (dead_u_r, dup) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(fn_f.clone())],
    )?;
    let (_, du_c) = b.emit_apply(
        dead_u_r,
        ApplyTarget::Indirect,
        &[dup[0], dup[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(dead_u_r, &du_c)?;
    let (dead_u_n, _) = b.emit_lambda(r0, dead_u_r, 1, 1, &[arg_lam_v], unk_f.clone(), syn)?;

    // (2) Tail branch calling `arg_lam(ps[1])` so `arg_lam` enters dom with `skip_reason == None`.
    let (br_arg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ac) = b.emit_apply(
        br_arg,
        ApplyTarget::Indirect,
        &[arg_lam_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br_arg, &ac)?;

    // (3) Lambda `used_after` whose tail result is ALSO read by another node (`used_by_non_return`!)
    let (ua_r, uap) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(ua_r, &[uap[0]])?;
    let (ua_n, ua_v) = b.emit_lambda(r0, ua_r, 1, 1, &[], fn_f.clone(), syn)?;

    let (br_used, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, uac) = b.emit_apply(
        br_used,
        ApplyTarget::Indirect,
        &[ua_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    let (_, _extra_read) =
        b.emit_prim(br_used, PrimOp::Add, &[uac[0], ps[1]], int_f.clone(), syn)?;
    b.set_region_results(br_used, &uac)?;

    // (4) Lambda `port_after` followed by an effectful `PortCall` (disqualifies tail node!).
    let (pa_r, pap) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(pa_r, &[pap[0]])?;
    let (pa_n, pa_v) = b.emit_lambda(r0, pa_r, 1, 1, &[], fn_f.clone(), syn)?;

    let (br_port, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, pac) = b.emit_apply(
        br_port,
        ApplyTarget::Indirect,
        &[pa_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    let (_, _) = b.emit_port_call(
        br_port,
        port_sym,
        PortOp::Push,
        &[ps[2], ps[1]],
        &[state_f],
        syn,
    )?;
    b.set_region_results(br_port, &pac)?;

    // (5) Join lambda `k_dom` called FIRST inside nested `br_sub` (depth 2) and SECOND inside
    //     parent `br_parent`'s helper/sibling so `lca(br_sub, br_parent)` hits `dominates(b, a)`!
    let (kd_r, kdp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c1) = b.emit_const(kd_r, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, ks) = b.emit_prim(kd_r, PrimOp::Add, &[kdp[0], c1], int_f.clone(), syn)?;
    b.set_region_results(kd_r, &[ks])?;
    let (kd_n, kd_v) = b.emit_lambda(r0, kd_r, 1, 1, &[], fn_f.clone(), syn)?;

    let (br_parent, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (hlp_r, hp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(fn_f)],
    )?;
    let (_, hc) = b.emit_apply(
        hlp_r,
        ApplyTarget::Indirect,
        &[hp[1], hp[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(hlp_r, &hc)?;
    let (_, hlp_v) = b.emit_lambda(br_parent, hlp_r, 1, 1, &[kd_v], unk_f, syn)?;

    let (p0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, p0c) = b.emit_apply(
        p0,
        ApplyTarget::Indirect,
        &[hlp_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(p0, &p0c)?;
    let (p1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, p1c) = b.emit_apply(
        p1,
        ApplyTarget::Indirect,
        &[kd_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(p1, &p1c)?;
    let (_, gp) = b.emit_gamma(
        br_parent,
        ps[0],
        &[],
        &[p0, p1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br_parent, &gp)?;

    let (_, sel) = b.emit_const(r0, ConstVal::Int(Int::from(3)), int_f.clone(), syn)?;
    let (_, top_g) = b.emit_gamma(
        r0,
        sel,
        &[],
        &[br_arg, br_used, br_port, br_parent],
        &[int_f],
        syn,
    )?;
    b.set_region_results(r0, &top_g)?;
    let module = b.finish();

    let plan = analyze_contification(&module)?;
    assert_eq!(
        plan.decision(dead_u_n),
        Some(ContifyDecision::Kept(ContifySkipReason::Uncalled))
    );
    assert_eq!(
        plan.decision(arg_lam_n),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan.decision(ua_n),
        Some(ContifyDecision::Kept(ContifySkipReason::NonTailCall))
    );
    assert_eq!(
        plan.decision(pa_n),
        Some(ContifyDecision::Kept(ContifySkipReason::NonTailCall))
    );
    assert!(
        plan.decision(kd_n)
            .is_some_and(ContifyDecision::is_contified)
    );
    let (after, stats) = contify_module(&module)?;
    assert_eq!(stats.lambdas_contified, 2);
    zed_zir::validate_module(&after)?;
    Ok(())
}

#[test]
fn soundness_single_call_host_theta_backedge_gamma_out_and_return_escape() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = EdgeFact::typed(ZirType::Int);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    // (A) SingleCall lambda `outer(c, x)` whose body hosts a 2-call GammaJoin `inner(y)` —
    //     exercises `deliver_to_parent_tail` skipping `FinishFrame::RestoreUndo`.
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("single_call_hosting_join"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);
    let (outer_r, op) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (inner_r, ip) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c10) = b.emit_const(inner_r, ConstVal::Int(Int::from(10)), int_f.clone(), syn)?;
    let (_, isum) = b.emit_prim(inner_r, PrimOp::Add, &[ip[0], c10], int_f.clone(), syn)?;
    b.set_region_results(inner_r, &[isum])?;
    let (_, inner_v) = b.emit_lambda(outer_r, inner_r, 1, 1, &[], fn_f.clone(), syn)?;
    let (ib0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(ib0, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, i0s) = b.emit_prim(ib0, PrimOp::Add, &[op[1], c1], int_f.clone(), syn)?;
    let (_, ic0) = b.emit_apply(
        ib0,
        ApplyTarget::Indirect,
        &[inner_v, i0s],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(ib0, &ic0)?;
    let (ib1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c2) = b.emit_const(ib1, ConstVal::Int(Int::from(2)), int_f.clone(), syn)?;
    let (_, i1s) = b.emit_prim(ib1, PrimOp::Mul, &[op[1], c2], int_f.clone(), syn)?;
    let (_, ic1) = b.emit_apply(
        ib1,
        ApplyTarget::Indirect,
        &[inner_v, i1s],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(ib1, &ic1)?;
    let (_, og) = b.emit_gamma(
        outer_r,
        op[0],
        &[],
        &[ib0, ib1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(outer_r, &og)?;
    let (_, outer_v) = b.emit_lambda(r0, outer_r, 2, 1, &[], EdgeFact::unknown(), syn)?;
    let (_, call) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[outer_v, ps[0], ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(r0, &call)?;
    let mod_a = b.finish();
    let cases_a = [
        vec![EvalVal::Bool(false), EvalVal::Int(5)],
        vec![EvalVal::Bool(true), EvalVal::Int(5)],
    ];
    let (after_a, _) = assert_contify_contract(&mod_a, &interner, 0, &cases_a)?;
    assert_eq!(
        common::eval_entry(&after_a, &cases_a[0])?,
        vec![EvalVal::Int(16)]
    );
    assert_eq!(
        common::eval_entry(&after_a, &cases_a[1])?,
        vec![EvalVal::Int(20)]
    );

    // (B) Soundness: Gamma output + Theta back-edge overwriting lambda slot + Return escaping lambda.
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("soundness_flow"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(fn_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b2.set_entry(f2);
    // k_ret returned via NodeKind::Return -> must escape!
    let (kr_r, krp) = b2.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b2.set_region_results(kr_r, &[krp[0]])?;
    let (kr_n, kr_v) = b2.emit_lambda(r2, kr_r, 1, 1, &[], fn_f.clone(), syn)?;
    let (rbr0, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let _ = b2.emit_return(rbr0, &[kr_v], syn)?;
    b2.set_region_results(rbr0, &[kr_v])?;
    let (rbr1, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    b2.set_region_results(rbr1, &[p2[1]])?;
    let (_, g_fn) = b2.emit_gamma(
        r2,
        p2[0],
        &[],
        &[rbr0, rbr1],
        std::slice::from_ref(&fn_f),
        syn,
    )?;
    // k_mix passed alongside Gamma output `g_fn[0]` into `dispatch(f, x)` -> k_mix must escape!
    let (km_r, kmp) = b2.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b2.set_region_results(km_r, &[kmp[0]])?;
    let (km_n, km_v) = b2.emit_lambda(r2, km_r, 1, 1, &[], fn_f.clone(), syn)?;
    // Theta initializes slot 0 with `k_theta` and overwrites with `p2[1]` on back-edge -> must escape!
    let (kt_r, ktp) = b2.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b2.set_region_results(kt_r, &[ktp[0]])?;
    let (kt_n, kt_v) = b2.emit_lambda(r2, kt_r, 1, 1, &[], fn_f.clone(), syn)?;
    let (tb, tp) = b2.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fn_f.clone())])?;
    let (_, t_done) = b2.emit_const(tb, ConstVal::Bool(false), bool_f, syn)?;
    let (_, _) = b2.emit_apply(
        tb,
        ApplyTarget::Indirect,
        &[tp[0], p2[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b2.set_region_results(tb, &[t_done, p2[1]])?;
    let (_, _) = b2.emit_theta(r2, tb, &[kt_v], std::slice::from_ref(&fn_f), syn)?;

    let (disp_r, dp) = b2.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(fn_f), ParamSpec::new(int_f.clone())],
    )?;
    let (_, dc) = b2.emit_apply(
        disp_r,
        ApplyTarget::Indirect,
        &[dp[0], dp[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b2.set_region_results(disp_r, &dc)?;
    let (_, disp_v) = b2.emit_lambda(r2, disp_r, 2, 1, &[], EdgeFact::unknown(), syn)?;
    let (m0, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, mc0) = b2.emit_apply(
        m0,
        ApplyTarget::Indirect,
        &[disp_v, km_v, p2[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b2.set_region_results(m0, &mc0)?;
    let (m1, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, mc1) = b2.emit_apply(
        m1,
        ApplyTarget::Indirect,
        &[disp_v, g_fn[0], p2[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b2.set_region_results(m1, &mc1)?;
    let (_, res) = b2.emit_gamma(r2, p2[0], &[], &[m0, m1], &[int_f], syn)?;
    b2.set_region_results(r2, &res)?;
    let mod_b = b2.finish();
    let plan_b = analyze_contification(&mod_b)?;
    assert_eq!(
        plan_b.decision(kr_n),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan_b.decision(km_n),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan_b.decision(kt_n),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    let (after_b, _) = contify_module(&mod_b)?;
    zed_zir::validate_module(&after_b)?;
    Ok(())
}
