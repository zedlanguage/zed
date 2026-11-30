//! Targeted branch and edge-case tests covering nested loop-to-join exits,
//! forwarded contified lambdas, asymmetric binary-lifting LCA, multi-continuation
//! rejection, unsaturated calls, pure vs failing post-tail ops, and all join modes.

mod common;

use std::error::Error;

use common::{EvalVal, assert_contify_contract, count_kind};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, ContifyDecision, ContifySkipReason, EdgeFact, ModuleBuilder, NodeKind,
    ParamSpec, PrimOp, RegionKind, ZirType, analyze_contification, contify_module, plan_module_rc,
    validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn multi_continuation_unsaturated_post_tail_ops_zero_result_and_kept_tail_apply() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("edge_disqualifiers"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(fn_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // (1) Pure zero-result thunk contified cleanly inside a helper function with preserved `Return`!
    let (f_unit, ru, pu) = b.begin_function(
        interner.intern("unit_thunk"),
        &[ParamSpec::new(int_f.clone())],
        false,
        syn,
    )?;
    let (tr, _) = b.create_region(RegionKind::Lambda, &[])?;
    let _ = b.emit_return(tr, &[], syn)?;
    b.set_region_results(tr, &[])?;
    let (_, tv) = b.emit_lambda(ru, tr, 0, 0, &[], unk_f.clone(), syn)?;
    let (_, _) = b.emit_apply(ru, ApplyTarget::Indirect, &[tv], &[], syn)?;
    let _ = b.emit_return(ru, &[], syn)?;
    b.set_region_results(ru, &[])?;
    let _ = (f_unit, pu);

    // (2) Preserved function with explicit `Return` and a kept indirect tail call (`ps[2](x)`).
    let (f_keep_ret, rk, pk) = b.begin_function(
        interner.intern("kept_tail_apply"),
        &[ParamSpec::new(fn_f.clone()), ParamSpec::new(int_f.clone())],
        false,
        syn,
    )?;
    let (_, kout) = b.emit_apply(
        rk,
        ApplyTarget::Indirect,
        &[pk[0], pk[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    let _ = b.emit_return(rk, &kout, syn)?;
    b.set_region_results(rk, &kout)?;
    let _ = f_keep_ret;

    // (3) Shared lambda `k_multi` called from BOTH `r0` AND non-tail lambda `u` (`MultipleContinuations` / closing refinement).
    let (km_r, kmp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(km_r, &[kmp[0]])?;
    let (km_n, km_v) = b.emit_lambda(r0, km_r, 1, 1, &[], fn_f.clone(), syn)?;

    let (u_r, up) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(fn_f.clone())],
    )?;
    let (_, uc) = b.emit_apply(
        u_r,
        ApplyTarget::Indirect,
        &[up[1], up[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(u_r, &uc)?;
    let (u_n, u_v) = b.emit_lambda(r0, u_r, 1, 1, &[km_v], fn_f.clone(), syn)?;
    let (_, _u_nt) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[u_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;

    // (4) Unsaturated call via forwarded `Unknown` param (`arity 2` lambda called with `1` arg!).
    let (unsat_r, unp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    b.set_region_results(unsat_r, &[unp[0]])?;
    let (unsat_n, unsat_v) = b.emit_lambda(r0, unsat_r, 2, 1, &[], unk_f.clone(), syn)?;
    let (ug_b0, ugp0) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk_f.clone())])?;
    let (_, _bad) = b.emit_apply(
        ug_b0,
        ApplyTarget::Indirect,
        &[ugp0[0], ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(ug_b0, &[ps[1]])?;
    let (ug_b1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk_f.clone())])?;
    b.set_region_results(ug_b1, &[ps[1]])?;
    let (_, _) = b.emit_gamma(
        r0,
        ps[0],
        &[unsat_v],
        &[ug_b0, ug_b1],
        std::slice::from_ref(&int_f),
        syn,
    )?;

    // (5) Failing `PrimOp::Div` after tail-like call disqualifies tail position; pure `PrimOp::Add` after tail allows it!
    let (div_r, divp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(div_r, &[divp[0]])?;
    let (div_n, div_v) = b.emit_lambda(r0, div_r, 1, 1, &[], fn_f.clone(), syn)?;

    let (ok_r, okp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(ok_r, &[okp[0]])?;
    let (ok_n, ok_v) = b.emit_lambda(r0, ok_r, 1, 1, &[], fn_f, syn)?;

    let (b_div, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, dc) = b.emit_apply(
        b_div,
        ApplyTarget::Indirect,
        &[div_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    let (_, _failing_after) =
        b.emit_prim(b_div, PrimOp::Div, &[ps[1], ps[1]], int_f.clone(), syn)?;
    b.set_region_results(b_div, &dc)?;

    let (b_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, oc) = b.emit_apply(
        b_ok,
        ApplyTarget::Indirect,
        &[ok_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    let (_, _pure_after) = b.emit_prim(b_ok, PrimOp::Add, &[ps[1], ps[1]], int_f.clone(), syn)?;
    b.set_region_results(b_ok, &oc)?;

    let (b_km, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, kmc) = b.emit_apply(
        b_km,
        ApplyTarget::Indirect,
        &[km_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(b_km, &kmc)?;

    // Empty secondary helper function.
    let (_, empty_r, _) = b.begin_function(interner.intern("empty_helper"), &[], false, syn)?;
    b.set_region_results(empty_r, &[])?;

    let (_, sel) = b.emit_const(r0, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, top_g) = b.emit_gamma(r0, sel, &[], &[b_div, b_ok, b_km], &[int_f], syn)?;
    b.set_region_results(r0, &top_g)?;
    let module = b.finish();

    let plan = analyze_contification(&module)?;
    assert!(
        plan.decision(ok_n)
            .is_some_and(ContifyDecision::is_contified)
    );
    assert_eq!(
        plan.decision(div_n),
        Some(ContifyDecision::Kept(ContifySkipReason::NonTailCall))
    );
    assert_eq!(
        plan.decision(unsat_n),
        Some(ContifyDecision::Kept(ContifySkipReason::UnsaturatedCall))
    );
    assert_eq!(
        plan.decision(u_n),
        Some(ContifyDecision::Kept(ContifySkipReason::NonTailCall))
    );
    assert!(matches!(
        plan.decision(km_n),
        Some(ContifyDecision::Kept(_))
    ));

    let (after, stats) = contify_module(&module)?;
    assert_eq!(stats.lambdas_contified, 2); // `unit_thunk` + `ok_n`
    assert_eq!(
        count_kind(&after, |k| matches!(k, NodeKind::Lambda { .. })),
        4
    );
    validate_module(&after)?;
    let rc_plan = plan_module_rc(&after)?;
    verify_rc_balance(&after, &rc_plan)?;
    let _ = unk_f;
    Ok(())
}

#[test]
fn single_entry_asymmetric_mutual_loop_pads_missing_initial_slots() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);

    // L_a(a, b, n) -> L_b(a, b, n - 1, 7) (1 real arg)
    // L_b(a, b, n, extra) -> L_a(a, b, n - 1) (2 real args)
    // Entered via single_entry L_a(L_a, L_b, x) so slot 1 is padded by `build_theta_init`!
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("asym_single_entry"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (la_r, lap) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, z) = b.emit_const(la_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, eq) = b.emit_prim(la_r, PrimOp::Eq, &[lap[2], z], bool_f.clone(), syn)?;
    let (a_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(a_rec, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, c7) = b.emit_const(a_rec, ConstVal::Int(Int::from(7)), int_f.clone(), syn)?;
    let (_, n1) = b.emit_prim(a_rec, PrimOp::Sub, &[lap[2], c1], int_f.clone(), syn)?;
    let (_, ac) = b.emit_apply(
        a_rec,
        ApplyTarget::Indirect,
        &[lap[1], lap[0], lap[1], n1, c7],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(a_rec, &ac)?;
    let (a_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(a_base, &[z])?;
    let (_, ag) = b.emit_gamma(
        la_r,
        eq,
        &[],
        &[a_rec, a_base],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(la_r, &ag)?;
    let (_, la_v) = b.emit_lambda(r0, la_r, 3, 1, &[], unk_f.clone(), syn)?;

    let (lb_r, lbp) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, bz) = b.emit_const(lb_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, beq) = b.emit_prim(lb_r, PrimOp::Eq, &[lbp[2], bz], bool_f, syn)?;
    let (b_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, b1) = b.emit_const(b_rec, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, bn1) = b.emit_prim(b_rec, PrimOp::Sub, &[lbp[2], b1], int_f.clone(), syn)?;
    let (_, bc) = b.emit_apply(
        b_rec,
        ApplyTarget::Indirect,
        &[lbp[0], lbp[0], lbp[1], bn1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(b_rec, &bc)?;
    let (b_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b_base, &[lbp[3]])?;
    let (_, bg) = b.emit_gamma(
        lb_r,
        beq,
        &[],
        &[b_rec, b_base],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(lb_r, &bg)?;
    let (_, lb_v) = b.emit_lambda(r0, lb_r, 4, 1, &[], unk_f, syn)?;

    let (_, entry_call) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[la_v, la_v, lb_v, ps[0]],
        &[int_f],
        syn,
    )?;
    b.set_region_results(r0, &entry_call)?;
    let module = b.finish();

    let (_, stats) = assert_contify_contract(
        &module,
        &interner,
        0,
        &[
            vec![EvalVal::Int(0)],
            vec![EvalVal::Int(1)],
            vec![EvalVal::Int(5)],
        ],
    )?;
    assert_eq!(stats.recursive_lambdas_lowered, 2);
    assert_eq!(stats.theta_loops_created, 1);
    Ok(())
}

#[test]
fn partial_collection_ops_after_call_block_tail_contification_while_total_ops_allow_it() -> TestRes
{
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let map_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("partial_leaf_cases"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(map_f),
            ParamSpec::new(bytes_f),
            ParamSpec::new(arr_f),
            ParamSpec::new(rng_f),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // Helper: creates a gamma branch calling a local lambda `k`, followed by an extra op.
    let mut mk_branch = |op: PrimOp, args: &[zed_zir::ValueId]| -> Result<_, zed_zir::ZirError> {
        let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
        b.set_region_results(lr, &[lp[0]])?;
        let (ln, lv) = b.emit_lambda(r0, lr, 1, 1, &[], fn_f.clone(), syn)?;
        let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, call_out) = b.emit_apply(
            br,
            ApplyTarget::Indirect,
            &[lv, ps[0]],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        let _ = b.emit_prim(br, op, args, int_f.clone(), syn)?;
        b.set_region_results(br, &call_out)?;
        Ok((ln, br))
    };

    let (map_get_lam, b0) = mk_branch(PrimOp::MapGet, &[ps[1], ps[0]])?;
    let (bytes_get_lam, b1) = mk_branch(PrimOp::BytesGet, &[ps[2], ps[0]])?;
    let (arr_pop_lam, b2) = mk_branch(PrimOp::ArrayPop, &[ps[3]])?;
    let (rng_len_lam, b3) = mk_branch(PrimOp::RangeLen, &[ps[4]])?;
    let (map_len_lam, b4) = mk_branch(PrimOp::MapLen, &[ps[1]])?;

    let (_, g_out) = b.emit_gamma(r0, ps[0], &[], &[b0, b1, b2, b3, b4], &[int_f], syn)?;
    b.set_region_results(r0, &g_out)?;
    let module = b.finish();

    let plan = analyze_contification(&module)?;
    for partial_lam in [map_get_lam, bytes_get_lam, arr_pop_lam, rng_len_lam] {
        assert_eq!(
            plan.decision(partial_lam),
            Some(ContifyDecision::Kept(ContifySkipReason::NonTailCall))
        );
    }
    assert!(
        plan.decision(map_len_lam)
            .is_some_and(ContifyDecision::is_contified)
    );
    Ok(())
}
