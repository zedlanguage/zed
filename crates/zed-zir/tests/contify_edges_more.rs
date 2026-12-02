//! Edge-case, nested-group composition, heterogeneous-slot, preserved-control,
//! and scope-conflict soundness tests for `contify-zir`.

mod common;

use std::error::Error;

use common::count_kind;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, ContifyDecision, ContifySkipReason, EdgeFact, ModuleBuilder, NodeKind,
    ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, analyze_contification, contify_module,
    plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn heterogeneous_mutual_slots_sentinels_and_all_entry_loop_with_no_direct_exit() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let rat_f = EdgeFact::typed(ZirType::Rat);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let port_sym = interner.intern("p");
    let state_f = EdgeFact::typed(ZirType::State(port_sym));

    // Exercises sentinel emission across all scalar/heap/heterogeneous types AND
    // multi-entry ThetaLoop with `!has_direct_exit` (both branches enter loop!).
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("hetero_loop"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f32_f.clone()),
            ParamSpec::new(rat_f.clone()),
            ParamSpec::new(unit_f.clone()),
            ParamSpec::new(state_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // L_a takes (a_fn, b_fn, n: Int, f64, f32, rat, unit, state) -> Str
    // L_b takes (a_fn, b_fn, s: Str) -> Str  (fewer & heterogeneous slots!)
    let (la_r, lap) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(f64_f),
            ParamSpec::new(f32_f),
            ParamSpec::new(rat_f),
            ParamSpec::new(unit_f),
            ParamSpec::new(state_f.clone()),
        ],
    )?;
    let (_, z) = b.emit_const(la_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, done) = b.emit_prim(la_r, PrimOp::Eq, &[lap[2], z], bool_f.clone(), syn)?;
    let (la_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, s_lit) = b.emit_const(
        la_rec,
        ConstVal::Str("ping".to_string()),
        str_f.clone(),
        syn,
    )?;
    let (_, la_call) = b.emit_apply(
        la_rec,
        ApplyTarget::Indirect,
        &[lap[1], lap[0], lap[1], s_lit, lap[7]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(la_rec, &la_call)?;
    let (la_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, s_done) = b.emit_const(
        la_base,
        ConstVal::Str("done".to_string()),
        str_f.clone(),
        syn,
    )?;
    b.set_region_results(la_base, &[s_done])?;
    let (_, la_g) = b.emit_gamma(
        la_r,
        done,
        &[],
        &[la_rec, la_base],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(la_r, &la_g)?;
    let (_, la_v) = b.emit_lambda(r0, la_r, 8, 1, &[], unk_f.clone(), syn)?;

    let (lb_r, lbp) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(state_f),
        ],
    )?;
    let (_, lb_done) = b.emit_const(lb_r, ConstVal::Bool(true), bool_f, syn)?;
    let (lb_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z0) = b.emit_const(lb_rec, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, cf64) = b.emit_const(
        lb_rec,
        ConstVal::F64(CanonF64::new(1.0)),
        EdgeFact::typed(ZirType::F64),
        syn,
    )?;
    let (_, cf32) = b.emit_const(
        lb_rec,
        ConstVal::F32(CanonF32::new(1.0)),
        EdgeFact::typed(ZirType::F32),
        syn,
    )?;
    let (_, crat) = b.emit_const(
        lb_rec,
        ConstVal::Rat(Rat::zero()),
        EdgeFact::typed(ZirType::Rat),
        syn,
    )?;
    let (_, cu) = b.emit_const(lb_rec, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), syn)?;
    let (_, lb_call) = b.emit_apply(
        lb_rec,
        ApplyTarget::Indirect,
        &[lbp[0], lbp[0], lbp[1], z0, cf64, cf32, crat, cu, lbp[3]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(lb_rec, &lb_call)?;
    let (lb_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(lb_base, &[lbp[2]])?;
    let (_, lb_g) = b.emit_gamma(
        lb_r,
        lb_done,
        &[],
        &[lb_rec, lb_base],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(lb_r, &lb_g)?;
    let (_, lb_v) = b.emit_lambda(r0, lb_r, 4, 1, &[], unk_f, syn)?;

    // Both branches of Gamma enter the loop (`!has_direct_exit`)!
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_apply(
        br0,
        ApplyTarget::Indirect,
        &[la_v, la_v, lb_v, ps[1], ps[3], ps[4], ps[5], ps[6], ps[7]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(br0, &c0)?;

    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_apply(
        br1,
        ApplyTarget::Indirect,
        &[lb_v, la_v, lb_v, ps[2], ps[7]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(br1, &c1)?;

    let (_, gam) = b.emit_gamma(r0, ps[0], &[], &[br0, br1], &[str_f], syn)?;
    b.set_region_results(r0, &gam)?;
    let module = b.finish();

    let (after, stats) = contify_module(&module)?;
    assert_eq!(stats.recursive_lambdas_lowered, 2);
    assert_eq!(stats.theta_loops_created, 1);
    assert_eq!(
        count_kind(&after, |k| matches!(k, NodeKind::Lambda { .. })),
        0
    );
    validate_module(&after)?;
    let rc_plan = plan_module_rc(&after)?;
    verify_rc_balance(&after, &rc_plan)?;
    let _ = int_f;
    Ok(())
}

#[test]
fn scope_conflict_and_empty_module_are_handled_soundly() -> TestRes {
    // 1. Empty module (0 lambdas) fast path.
    let empty = ZirModule::new();
    let empty_plan = analyze_contification(&empty)?;
    assert_eq!(empty_plan.lambda_count(), 0);
    assert_eq!(empty_plan.contifiable_count(), 0);
    assert_eq!(empty_plan.decision(zed_zir::NodeId(0)), None);
    let (_, empty_stats) = contify_module(&empty)?;
    assert_eq!(empty_stats.lambdas_inspected, 0);

    // 2. Scope conflict: `outer(self_o, x)` defines `inner(self_i, y) [self_o, x]`
    //    where `inner` tail-calls `outer` back while capturing `outer`'s param `x`.
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("scope_conflict"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (out_r, op) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (in_r, ip) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, iz) = b.emit_const(in_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, ieq) = b.emit_prim(in_r, PrimOp::Eq, &[ip[1], iz], bool_f.clone(), syn)?;
    let (i_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, i1) = b.emit_const(i_rec, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, iy1) = b.emit_prim(i_rec, PrimOp::Sub, &[ip[1], i1], int_f.clone(), syn)?;
    let (_, ic) = b.emit_apply(
        i_rec,
        ApplyTarget::Indirect,
        &[ip[0], ip[0], iy1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(i_rec, &ic)?;
    let (i_back, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ix1) = b.emit_prim(i_back, PrimOp::Sub, &[ip[3], iz], int_f.clone(), syn)?;
    let (_, ob) = b.emit_apply(
        i_back,
        ApplyTarget::Indirect,
        &[ip[2], ip[2], ix1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(i_back, &ob)?;
    let (_, ig) = b.emit_gamma(
        in_r,
        ieq,
        &[],
        &[i_rec, i_back],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(in_r, &ig)?;
    let (in_lam_n, in_lam_v) =
        b.emit_lambda(out_r, in_r, 2, 1, &[op[0], op[1]], unk_f.clone(), syn)?;

    let (_, oz) = b.emit_const(out_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, oeq) = b.emit_prim(out_r, PrimOp::Eq, &[op[1], oz], bool_f, syn)?;
    let (o_call_in, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cin) = b.emit_apply(
        o_call_in,
        ApplyTarget::Indirect,
        &[in_lam_v, in_lam_v, op[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(o_call_in, &cin)?;
    let (o_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(o_base, &[oz])?;
    let (_, og) = b.emit_gamma(
        out_r,
        oeq,
        &[],
        &[o_call_in, o_base],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(out_r, &og)?;
    let (out_lam_n, out_lam_v) = b.emit_lambda(r0, out_r, 2, 1, &[], unk_f, syn)?;

    let (_, top) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[out_lam_v, out_lam_v, ps[0]],
        &[int_f],
        syn,
    )?;
    b.set_region_results(r0, &top)?;
    let module = b.finish();

    let plan = analyze_contification(&module)?;
    assert_eq!(
        plan.decision(in_lam_n),
        Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
    );
    assert_eq!(
        plan.decision(out_lam_n),
        Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
    );
    let (after, stats) = contify_module(&module)?;
    assert_eq!(stats.lambdas_contified, 0);
    validate_module(&after)?;
    Ok(())
}
