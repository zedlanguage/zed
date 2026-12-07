//! Regression tests verifying `exec_stencil_2d_jit` rejects body-bound 1D
//! stencil kernels instead of silently applying the fixed `[1, 2, 1]` vertical
//! combine without a reference evaluator.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    LoopDependenceSpec, LoopGenError, OptLevel, ZirLoopBodyRef, classify_loop_body_exec_plan,
    classify_loop_exec_plan, compile_loop_kernel_jit, eval_stencil_2d_ref, exec_stencil_2d_jit,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::StencilDep1D;
use zed_span::Span;
use zed_zir::{
    DomainSummary, EdgeFact, FrameWindowPlan, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionId, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec,
    ThetaStepCountSpec, ThetaStopKind, ThetaStopSpec, ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn bounded_int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(-1_000_000),
        Int::from(1_000_000),
    )))
}

fn stencil_theta_and_frames(
    interner: &Interner,
) -> Result<(ThetaLoopPlan, FrameWindowPlan), Box<dyn Error>> {
    let gen_vars = vec![ThetaGenVarSpec {
        slot: 0,
        ty: ZirType::Int,
        local: false,
        carry_forward: false,
        max_lookback: 1,
        retention: ThetaRetentionSpec::FixedRing(1),
        may_carry_skipped_sentinel: false,
        debug_name: None,
    }];
    let stops = vec![ThetaStopSpec {
        kind: ThetaStopKind::WhileBefore,
        is_presburger: true,
        can_bubble_atom: false,
        reads_primed: false,
    }];
    let theta = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        gen_vars,
        vec![],
        stops,
        vec![],
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 4,
            has_upper_bound: true,
        },
        None,
        ThetaKeyOnlySplit::default(),
        true,
        None,
        sp(),
        interner,
    );
    let frames = FrameWindowPlan::from_theta_plan(&theta, &[], interner)?;
    Ok((theta, frames))
}

fn build_stencil_body_module(
    interner: &mut Interner,
) -> Result<(ZirModule, RegionId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let f = bounded_int_fact();
    let params = vec![ParamSpec::new(f.clone()); 3];
    let (_, rid, p) = b.begin_function(interner.intern("st_body"), &params, true, sp())?;
    let (_, sum_lc) = b.emit_prim(rid, PrimOp::Add, &[p[0], p[1]], f.clone(), sp())?;
    let (_, sum_all) = b.emit_prim(rid, PrimOp::Add, &[sum_lc, p[2]], f, sp())?;
    b.set_region_results(rid, &[sum_all])?;
    Ok((b.finish(), rid))
}

#[test]
fn exec_stencil_2d_jit_rejects_body_bound_stencil_and_accepts_bodyless_121() -> TestRes {
    let mut interner = Interner::new();
    let (theta, frames) = stencil_theta_and_frames(&interner)?;
    let dep = LoopDependenceSpec::Stencil1D {
        width: 4,
        deps: vec![
            StencilDep1D { dt: 1, dx: -1 },
            StencilDep1D { dt: 1, dx: 1 },
        ],
        weights: [1, 2, 1],
        divisor: 1,
        fail_threshold: None,
    };

    // Body-bound stencil kernel (even with weights=[1, 2, 1], divisor=1) must fail closed.
    let (body_mod, body_rid) = build_stencil_body_module(&mut interner)?;
    let body_plan = classify_loop_body_exec_plan(
        ZirLoopBodyRef {
            module: &body_mod,
            region: body_rid,
        },
        &theta,
        &frames,
        None,
        None,
        &dep,
        &interner,
    )?;
    assert!(body_plan.body.is_some());
    let body_kernel = compile_loop_kernel_jit(&body_plan, OptLevel::Fast)?;
    let init: Vec<i64> = (0..16).map(|i| i * 2).collect();
    assert!(matches!(
        exec_stencil_2d_jit(&body_kernel, None, 4, 4, &init, 1),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    // Control 1: body-less non-[1, 2, 1] kernel is still rejected.
    let bad_w_plan = classify_loop_exec_plan(
        &theta,
        &frames,
        None,
        None,
        &LoopDependenceSpec::Stencil1D {
            width: 4,
            deps: vec![
                StencilDep1D { dt: 1, dx: -1 },
                StencilDep1D { dt: 1, dx: 1 },
            ],
            weights: [1, 1, 1],
            divisor: 1,
            fail_threshold: None,
        },
        &interner,
    )?;
    let bad_w_kernel = compile_loop_kernel_jit(&bad_w_plan, OptLevel::Fast)?;
    assert!(matches!(
        exec_stencil_2d_jit(&bad_w_kernel, None, 4, 4, &init, 1),
        Err(LoopGenError::InvalidSpec { .. })
    ));

    // Control 2: body-less [1, 2, 1] / 1 kernel succeeds and matches reference.
    let ok_plan = classify_loop_exec_plan(&theta, &frames, None, None, &dep, &interner)?;
    let ok_kernel = compile_loop_kernel_jit(&ok_plan, OptLevel::Fast)?;
    let got = exec_stencil_2d_jit(&ok_kernel, None, 4, 4, &init, 2)?;
    let want = eval_stencil_2d_ref(4, 4, &init, 2)?;
    assert_eq!(got, want);
    Ok(())
}
