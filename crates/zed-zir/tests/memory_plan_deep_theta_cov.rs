//! Soundness and coverage tests for bounded nested-`Theta` widening in
//! `zed_zir::memory_plan` and `ElseHandle` default-arm alias propagation in
//! `zed_zir::rc_alias`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, StaticCard, ZirType, plan_module_rc, plan_static_memory,
};

type TestRes = Result<(), Box<dyn Error>>;

fn i64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(100),
    )))
}

fn arr_i64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

#[test]
fn deep_nested_theta_widening_stays_linear_and_sound() -> TestRes {
    let mut it = Interner::new();
    let f_main = it.intern("deep_theta_nested");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, _) = mb.begin_function(f_main, &[], true, sp)?;
    mb.set_entry(fid);
    let (_, c0) = mb.emit_const(r0, ConstVal::Int(Int::from(0)), i64_fact(), sp)?;
    let (_, a0) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c0], arr_i64_fact(), sp)?;

    // Build 12 nested Theta loops carrying both an RC-managed array and an unboxed int;
    // depths >= 3 trigger pre-widening so analysis stays strictly O(V) instead of O(2^d).
    let depth = 12usize;
    let mut cur_reg = r0;
    let mut cur_arr = a0;
    let mut cur_i = c0;
    let mut frames = Vec::with_capacity(depth);
    for _ in 0..depth {
        let (body, bps) = mb.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(arr_i64_fact()), ParamSpec::new(i64_fact())],
        )?;
        frames.push((cur_reg, body, cur_arr, cur_i, bps[0], bps[1]));
        cur_reg = body;
        cur_arr = bps[0];
        cur_i = bps[1];
    }

    let (_, cond_inner) = mb.emit_const(
        cur_reg,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, pushed_inner) = mb.emit_prim(
        cur_reg,
        PrimOp::ArrayPush,
        &[cur_arr, cur_i],
        arr_i64_fact(),
        sp,
    )?;
    mb.set_region_results(cur_reg, &[cond_inner, pushed_inner, cur_i])?;

    let mut final_arr = a0;
    while let Some((parent, body, init_a, init_i, _ba, _bi)) = frames.pop() {
        let (_, outs) = mb.emit_theta(
            parent,
            body,
            &[init_a, init_i],
            &[arr_i64_fact(), i64_fact()],
            sp,
        )?;
        if parent == r0 {
            final_arr = outs[0];
        } else {
            let (_, cond) = mb.emit_const(
                parent,
                ConstVal::Bool(false),
                EdgeFact::typed(ZirType::Bool),
                sp,
            )?;
            mb.set_region_results(parent, &[cond, outs[0], outs[1]])?;
        }
    }
    mb.set_region_results(r0, &[final_arr])?;
    let m = mb.finish();

    let rc = plan_module_rc(&m)?;
    let plan = plan_static_memory(&m, &rc)?;
    assert_eq!(plan.card(final_arr), StaticCard::Dynamic);
    Ok(())
}

#[test]
fn theta_two_step_cascade_hits_iter2_widening_and_else_default_arm_alias() -> TestRes {
    // 2-step loop-carried cascade: p1 demotes on iter 0 (via shared tuple), p0 receives p1 on iter 1,
    // forcing iter == 2 widening to StaticCard::Dynamic soundly.
    let mut it = Interner::new();
    let f_main = it.intern("theta_cascade_and_else");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, rps) = mb.begin_function(f_main, &[ParamSpec::new(arr_i64_fact())], true, sp)?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, u0) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_i64_fact(), sp)?;
    let (_, u1) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_i64_fact(), sp)?;

    let (body, bps) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(arr_i64_fact()),
            ParamSpec::new(arr_i64_fact()),
        ],
    )?;
    let (_, cond) = mb.emit_const(
        body,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    // next_p0 = bps[1] (carries p1's card one iteration later), next_p1 = rps[0] (Dynamic outer param)
    mb.set_region_results(body, &[cond, bps[1], rps[0]])?;
    let (_, touts) = mb.emit_theta(r0, body, &[u0, u1], &[arr_i64_fact(), arr_i64_fact()], sp)?;

    // Also exercise ElseHandle with both an explicit ElseArm and a default_arm for rc_alias.
    let a_tag = it.intern("boom");
    let (ebody, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    let (_, ec) = mb.emit_const(ebody, ConstVal::Int(Int::from(2)), i64_fact(), sp)?;
    let (_, ea) = mb.emit_prim(ebody, PrimOp::ArrayMake, &[ec], arr_i64_fact(), sp)?;
    mb.set_region_results(ebody, &[ea])?;
    let (earm, _) = mb.create_region(RegionKind::ElseHandler, &[ParamSpec::new(i64_fact())])?;
    let (_, eac) = mb.emit_const(earm, ConstVal::Int(Int::from(3)), i64_fact(), sp)?;
    let (_, eaa) = mb.emit_prim(earm, PrimOp::ArrayMake, &[eac], arr_i64_fact(), sp)?;
    mb.set_region_results(earm, &[eaa])?;
    let (edef, _) = mb.create_region(RegionKind::ElseHandler, &[ParamSpec::new(i64_fact())])?;
    let (_, edc) = mb.emit_const(edef, ConstVal::Int(Int::from(4)), i64_fact(), sp)?;
    let (_, eda) = mb.emit_prim(edef, PrimOp::ArrayMake, &[edc], arr_i64_fact(), sp)?;
    mb.set_region_results(edef, &[eda])?;
    let (_, eouts) = mb.emit_else_handle(
        r0,
        ebody,
        &[ElseArm {
            atom: a_tag,
            handler: earm,
        }],
        Some(edef),
        &[],
        &[arr_i64_fact()],
        sp,
    )?;
    let _ = touts;
    mb.set_region_results(r0, &[eouts[0]])?;
    let m = mb.finish();

    let rc = plan_module_rc(&m)?;
    let plan = plan_static_memory(&m, &rc)?;
    assert_eq!(plan.card(touts[0]), StaticCard::Dynamic);
    assert_eq!(plan.card(touts[1]), StaticCard::Dynamic);
    assert_eq!(plan.card(eouts[0]), StaticCard::Unique);
    Ok(())
}
