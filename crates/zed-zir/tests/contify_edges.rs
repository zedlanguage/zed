//! Edge-case, nested-group composition, heterogeneous-slot, preserved-control,
//! and scope-conflict soundness tests for `contify-zir`.

mod common;

use std::error::Error;

use common::{EvalVal, assert_contify_contract, count_kind};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, ContifyDecision, ContifySkipReason, EdgeFact, ElseArm, ModuleBuilder,
    NodeKind, ParamSpec, PortOp, PrimOp, RegionKind, ZirType, analyze_contification,
    contify_module, plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn nested_join_inside_join_and_single_call_forwarding_into_join() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    // `outer_k(u) = u + 100` hosted at `r0`.
    // In `c1 == false`: calls `outer_k(x - 1)`.
    // In `c1 == true`: defines `inner_k(v) [outer_k] = outer_k(v * 2)` hosted at `br1` (2 arms)
    // and `helper(w) [inner_k] = inner_k(w + 5)` (`SingleCall` inlined into `c2 == true`).
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("nested_joins"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(bool_f),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (ok_r, okp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c100) = b.emit_const(ok_r, ConstVal::Int(Int::from(100)), int_f.clone(), syn)?;
    let (_, ok_res) = b.emit_prim(ok_r, PrimOp::Add, &[okp[0], c100], int_f.clone(), syn)?;
    b.set_region_results(ok_r, &[ok_res])?;
    let (_, ok_v) = b.emit_lambda(r0, ok_r, 1, 1, &[], fn_f.clone(), syn)?;

    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(br0, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, xm1) = b.emit_prim(br0, PrimOp::Sub, &[ps[2], c1], int_f.clone(), syn)?;
    let (_, c_ok0) = b.emit_apply(
        br0,
        ApplyTarget::Indirect,
        &[ok_v, xm1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br0, &c_ok0)?;

    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ik_r, ikp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(fn_f.clone())],
    )?;
    let (_, c2) = b.emit_const(ik_r, ConstVal::Int(Int::from(2)), int_f.clone(), syn)?;
    let (_, v2) = b.emit_prim(ik_r, PrimOp::Mul, &[ikp[0], c2], int_f.clone(), syn)?;
    let (_, ik_call) = b.emit_apply(
        ik_r,
        ApplyTarget::Indirect,
        &[ikp[1], v2],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(ik_r, &ik_call)?;
    let (_, ik_v) = b.emit_lambda(br1, ik_r, 1, 1, &[ok_v], fn_f.clone(), syn)?;

    let (hlp_r, hp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(fn_f.clone())],
    )?;
    let (_, c5) = b.emit_const(hlp_r, ConstVal::Int(Int::from(5)), int_f.clone(), syn)?;
    let (_, w5) = b.emit_prim(hlp_r, PrimOp::Add, &[hp[0], c5], int_f.clone(), syn)?;
    let (_, hc) = b.emit_apply(
        hlp_r,
        ApplyTarget::Indirect,
        &[hp[1], w5],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(hlp_r, &hc)?;
    let (_, hlp_v) = b.emit_lambda(br1, hlp_r, 1, 1, &[ik_v], fn_f, syn)?;

    let (in0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_ik0) = b.emit_apply(
        in0,
        ApplyTarget::Indirect,
        &[ik_v, ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(in0, &c_ik0)?;
    let (in1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_hlp) = b.emit_apply(
        in1,
        ApplyTarget::Indirect,
        &[hlp_v, ps[2]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(in1, &c_hlp)?;
    let (_, g_in) = b.emit_gamma(
        br1,
        ps[1],
        &[],
        &[in0, in1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br1, &g_in)?;

    let (_, g_out) = b.emit_gamma(r0, ps[0], &[], &[br0, br1], &[int_f], syn)?;
    b.set_region_results(r0, &g_out)?;
    let module = b.finish();

    let (_, stats) = assert_contify_contract(
        &module,
        &interner,
        0,
        &[
            vec![EvalVal::Bool(false), EvalVal::Bool(false), EvalVal::Int(10)],
            vec![EvalVal::Bool(true), EvalVal::Bool(false), EvalVal::Int(10)],
            vec![EvalVal::Bool(true), EvalVal::Bool(true), EvalVal::Int(10)],
        ],
    )?;
    assert_eq!(stats.lambdas_contified, 3);
    assert_eq!(stats.single_call_inlined, 1);
    assert_eq!(stats.join_points_lowered, 2);
    Ok(())
}

#[test]
fn preserved_closure_hosts_inner_contified_lambda_plus_direct_theta_port_else() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let port_sym = interner.intern("stdout");
    let state_f = EdgeFact::typed(ZirType::State(port_sym));
    let err_sym = interner.intern("fail");
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(err_sym)));

    let mut b = ModuleBuilder::new();
    let (helper_fid, h_r, h_p) = b.begin_function(
        interner.intern("helper_fn"),
        &[ParamSpec::new(int_f.clone())],
        false,
        syn,
    )?;
    b.set_region_results(h_r, &[h_p[0]])?;

    let (fid, r0, ps) = b.begin_function(
        interner.intern("mixed_constructs"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(state_f.clone()),
            ParamSpec::new(str_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // Non-tail Theta preserved intact alongside a contified lambda.
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, stop) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), syn)?;
    b.set_region_results(tb, &[stop, tp[0]])?;
    let (_, th_out) = b.emit_theta(r0, tb, &[ps[0]], std::slice::from_ref(&int_f), syn)?;

    // Direct call + PortCall + non-tail ElseHandle + non-tail Gamma all preserved.
    let (_, d_out) = b.emit_apply(
        r0,
        ApplyTarget::Direct(helper_fid),
        &th_out,
        std::slice::from_ref(&int_f),
        syn,
    )?;
    let (_, _p_out) = b.emit_port_call(
        r0,
        port_sym,
        PortOp::Push,
        &[ps[2], ps[3]],
        std::slice::from_ref(&state_f),
        syn,
    )?;

    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(eb, &[ep[0]])?;
    let (eh, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(atom_f), ParamSpec::new(int_f.clone())],
    )?;
    b.set_region_results(eh, &[ehp[1]])?;
    let (_, e_out) = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: eh,
        }],
        None,
        &d_out,
        std::slice::from_ref(&int_f),
        syn,
    )?;

    // Escaping outer lambda that internally defines and tail-calls a local contifiable lambda!
    let (esc_r, esc_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (in_r, in_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c7) = b.emit_const(in_r, ConstVal::Int(Int::from(7)), int_f.clone(), syn)?;
    let (_, sum) = b.emit_prim(in_r, PrimOp::Add, &[in_p[0], c7], int_f.clone(), syn)?;
    b.set_region_results(in_r, &[sum])?;
    let (in_lam_n, in_lam_v) = b.emit_lambda(esc_r, in_r, 1, 1, &[], fn_f.clone(), syn)?;
    let (_, in_call) = b.emit_apply(
        esc_r,
        ApplyTarget::Indirect,
        &[in_lam_v, esc_p[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(esc_r, &in_call)?;
    let (esc_lam_n, esc_lam_v) = b.emit_lambda(r0, esc_r, 1, 1, &[], fn_f, syn)?;

    // Also non-tail call to esc_lam_v (keeping esc_lam_v as closure while inner lambda contifies!).
    let (_, _nt) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[esc_lam_v, e_out[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    let (_, lp_keep) = b.emit_load_param(r0, 0, int_f.clone(), syn)?;
    let (_, final_v) = b.emit_prim(r0, PrimOp::Add, &[lp_keep, e_out[0]], int_f, syn)?;
    b.set_region_results(r0, &[final_v])?;
    let module = b.finish();

    let plan = analyze_contification(&module)?;
    assert_eq!(
        plan.decision(esc_lam_n),
        Some(ContifyDecision::Kept(ContifySkipReason::NonTailCall))
    );
    assert!(
        plan.decision(in_lam_n)
            .is_some_and(ContifyDecision::is_contified)
    );
    let (after, stats) = contify_module(&module)?;
    assert_eq!(stats.lambdas_contified, 1);
    assert_eq!(stats.lambdas_kept, 1);
    assert_eq!(
        count_kind(&after, |k| matches!(k, NodeKind::Lambda { .. })),
        1
    );
    validate_module(&after)?;
    let rc_plan = plan_module_rc(&after)?;
    verify_rc_balance(&after, &rc_plan)?;
    Ok(())
}
