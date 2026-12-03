//! Ring-R4 Round-1 remediation tests for `zed-zir::frames`:
//! 1. `FrameWindowPlan::from_theta_plan` derives `sentinel_depth` from earliest
//!    reachable lookback (`min_steps = 10, max_lookback = 2 -> sentinel_depth == 2`),
//!    never conflating total loop run length with entry-step lookback.
//! 2. `validate_frame_window_plan` rejects `FrameBoundsProof::StaticallyProved`
//!    whenever `has_break_checkpoints` can truncate committed steps, whenever
//!    `min_step_at_site` exceeds guaranteed minimum steps, and evaluators reject
//!    insufficient preloaded boundary sentinels identically.
//! 3. `break;` checkpoint parity aligns `total_committed`, `frames_len` (`sim::len`),
//!    and the final broken frame at `::len - 1` carrying pre-step generation values
//!    (`design/03-04 §4.3`) across `eval_frame_plan_ref` and `eval_lowered_frame_zir`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FrameAccessKind, FrameAccessSite, FrameBoundsProof, FrameEvalInput,
    FrameEvalVal, FramePlanError, FrameVarWindowSpec, FrameWindowPlan, ModuleBuilder, PrimOp,
    RegionKind, ThetaCheckpointSlot, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind,
    ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ThetaStopKind, ThetaStopSpec, ZirType,
    eval_frame_plan_ref, eval_lowered_frame_zir, infer_bounds_proof, lower_frame_window_to_zir,
    validate_frame_window_plan,
};

type TestResult = Result<(), Box<dyn Error>>;

fn build_theta(
    step_count: ThetaStepCountSpec,
    max_lookback: u32,
    retention: ThetaRetentionSpec,
    has_break: bool,
    interner: &mut Interner,
) -> ThetaLoopPlan {
    let v_sym = interner.intern("v");
    let checkpoints = if has_break {
        vec![ThetaCheckpointSlot {
            level: 1,
            break_count: 1,
            new_step_locals: vec![],
            depends_on_levels: vec![],
            reads_primed: false,
        }]
    } else {
        vec![]
    };
    ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback,
            retention,
            may_carry_skipped_sentinel: false,
            debug_name: Some(v_sym),
        }],
        vec![],
        vec![ThetaStopSpec {
            kind: ThetaStopKind::WhileBefore,
            is_presburger: true,
            can_bubble_atom: false,
            reads_primed: false,
        }],
        checkpoints,
        step_count,
        None,
        ThetaKeyOnlySplit::default(),
        true,
        None,
        Span::synthetic(),
        interner,
    )
}

#[test]
fn from_theta_plan_infers_sentinel_depth_from_earliest_lookback_not_min_steps() -> TestResult {
    let mut interner = Interner::new();
    let sp = Span::synthetic();

    for sc in [
        ThetaStepCountSpec::ExactConst(10),
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 10,
            has_upper_bound: true,
        },
        ThetaStepCountSpec::DomainLen { min_steps: 10 },
    ] {
        let theta = build_theta(
            sc,
            2,
            ThetaRetentionSpec::FixedRing(3),
            false,
            &mut interner,
        );

        // Default loop-entry lookback (empty requested_sites) reads t - 2 at t = 0 -> depth 2.
        let entry_plan = FrameWindowPlan::from_theta_plan(&theta, &[], &interner)?;
        assert_eq!(entry_plan.vars[0].sentinel_depth, 2);

        // Explicit t = 0 lookback dist=2 on a 10-step loop MUST still infer sentinel_depth == 2.
        let site0_plan = FrameWindowPlan::from_theta_plan(
            &theta,
            &[(0, FrameAccessKind::RelativeLookback { dist: 2 }, 0, sp)],
            &interner,
        )?;
        assert_eq!(site0_plan.vars[0].sentinel_depth, 2);
        assert_eq!(
            site0_plan.access_sites[0].bounds,
            FrameBoundsProof::StaticallyProved
        );

        // Peeled 1 step (earliest read at t = 1) requires 2 - 1 = 1 boundary sentinel.
        let site1_plan = FrameWindowPlan::from_theta_plan(
            &theta,
            &[(0, FrameAccessKind::RelativeLookback { dist: 2 }, 1, sp)],
            &interner,
        )?;
        assert_eq!(site1_plan.vars[0].sentinel_depth, 1);

        // Post-loop read at min_step = 10 requires 0 boundary sentinels.
        let post_plan = FrameWindowPlan::from_theta_plan(
            &theta,
            &[(0, FrameAccessKind::RelativeLookback { dist: 2 }, 10, sp)],
            &interner,
        )?;
        assert_eq!(post_plan.vars[0].sentinel_depth, 0);
    }
    Ok(())
}

#[test]
fn validator_rejects_unsound_static_elision_and_evaluators_check_sentinels() -> TestResult {
    let mut interner = Interner::new();
    let sp = Span::synthetic();

    let mk_var = |retention, max_lookback, sentinel_depth| FrameVarWindowSpec {
        slot: 0,
        ty: ZirType::Int,
        local: false,
        max_lookback,
        retention,
        sentinel_depth,
        may_carry_skipped_sentinel: false,
        debug_name: None,
    };

    // 1. StaticallyProved AbsoluteIndex with has_break_checkpoints = true MUST fail closed.
    let brk_abs = FrameWindowPlan::new(
        vec![mk_var(ThetaRetentionSpec::FullHistory, 0, 0)],
        ThetaStepCountSpec::ExactConst(6),
        None,
        true,
        vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::AbsoluteIndex { gen_index: 0 },
            bounds: FrameBoundsProof::StaticallyProved,
            min_step_at_site: 0,
            span: sp,
        }],
        sp,
        &interner,
    );
    assert!(matches!(
        brk_abs,
        Err(FramePlanError::UnsoundGuardElision { .. })
    ));

    // 2. StaticallyProved RelativeLookback with min_step_at_site > 0 across break checkpoints MUST fail.
    let brk_rel = FrameWindowPlan::new(
        vec![mk_var(ThetaRetentionSpec::FixedRing(3), 2, 0)],
        ThetaStepCountSpec::ExactConst(6),
        None,
        true,
        vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::RelativeLookback { dist: 1 },
            bounds: FrameBoundsProof::StaticallyProved,
            min_step_at_site: 1,
            span: sp,
        }],
        sp,
        &interner,
    );
    assert!(matches!(
        brk_rel,
        Err(FramePlanError::UnsoundGuardElision { .. })
    ));

    // 3. Inflated min_step_at_site > step_count.min_steps() across ALL non-ExactConst specs MUST fail.
    for sc in [
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 2,
            has_upper_bound: true,
        },
        ThetaStepCountSpec::DomainLen { min_steps: 2 },
        ThetaStepCountSpec::RuntimeTested { min_steps: 2 },
    ] {
        let inflated = FrameWindowPlan::new(
            vec![mk_var(ThetaRetentionSpec::FixedRing(3), 2, 0)],
            sc,
            None,
            false,
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::RelativeLookback { dist: 2 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 3,
                span: sp,
            }],
            sp,
            &interner,
        );
        assert!(
            matches!(inflated, Err(FramePlanError::UnsoundGuardElision { .. })),
            "expected UnsoundGuardElision for {sc:?}, got {inflated:?}"
        );
        assert_eq!(
            infer_bounds_proof(
                ThetaRetentionSpec::FixedRing(3),
                sc,
                0,
                3,
                FrameAccessKind::RelativeLookback { dist: 2 },
            ),
            FrameBoundsProof::RuntimeGuarded
        );
    }

    // 4. Insufficient preloaded sentinels (< sentinel_depth) MUST fail in BOTH ref and ZIR evaluators.
    let valid_sent_plan = FrameWindowPlan::new(
        vec![mk_var(ThetaRetentionSpec::FixedRing(3), 2, 2)],
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 0,
            has_upper_bound: true,
        },
        None,
        true,
        vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::RelativeLookback { dist: 2 },
            bounds: FrameBoundsProof::StaticallyProved,
            min_step_at_site: 0,
            span: sp,
        }],
        sp,
        &interner,
    )?;
    validate_frame_window_plan(&valid_sent_plan, &interner)?;
    let (module, lowered) = lower_frame_window_to_zir(&valid_sent_plan, &mut interner)?;

    for bad_sents in [vec![], vec![vec![]], vec![vec![-10]]] {
        let bad_in = FrameEvalInput {
            n_steps: 0,
            init_seed: 10,
            break_at: None,
            sentinels: bad_sents,
            slice_k: 2,
        };
        assert!(matches!(
            eval_frame_plan_ref(&valid_sent_plan, &bad_in),
            Err(FramePlanError::Eval { .. })
        ));
        assert!(matches!(
            eval_lowered_frame_zir(&module, &lowered, &valid_sent_plan, &bad_in),
            Err(FramePlanError::Eval { .. })
        ));
    }

    // Also check n_steps below guaranteed min_steps when !has_break_checkpoints fails in both.
    let min3_plan = FrameWindowPlan::new(
        vec![mk_var(ThetaRetentionSpec::FixedRing(2), 1, 0)],
        ThetaStepCountSpec::RuntimeTested { min_steps: 3 },
        None,
        false,
        vec![],
        sp,
        &interner,
    )?;
    let (m3, l3) = lower_frame_window_to_zir(&min3_plan, &mut interner)?;
    let short_in = FrameEvalInput {
        n_steps: 2,
        init_seed: 1,
        break_at: None,
        sentinels: vec![vec![]],
        slice_k: 1,
    };
    assert!(matches!(
        eval_frame_plan_ref(&min3_plan, &short_in),
        Err(FramePlanError::Eval { .. })
    ));
    assert!(matches!(
        eval_lowered_frame_zir(&m3, &l3, &min3_plan, &short_in),
        Err(FramePlanError::Eval { .. })
    ));
    Ok(())
}

#[test]
fn break_final_frame_preserves_pre_step_gen_vars_and_matches_frames_len() -> TestResult {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let theta = build_theta(
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 5,
            has_upper_bound: true,
        },
        2,
        ThetaRetentionSpec::FullHistory,
        true,
        &mut interner,
    );
    let sites = [
        (0, FrameAccessKind::AbsoluteIndex { gen_index: 0 }, 5, sp),
        (0, FrameAccessKind::AbsoluteIndex { gen_index: 3 }, 5, sp),
        (0, FrameAccessKind::RelativeLookback { dist: 1 }, 5, sp),
        (0, FrameAccessKind::RelativeLookback { dist: 2 }, 0, sp),
    ];
    let plan = FrameWindowPlan::from_theta_plan(&theta, &sites, &interner)?;
    // Inflated min_step=5 clamped to 0 across break checkpoints -> RuntimeGuarded except sentinel-backed site 3.
    assert_eq!(plan.access_sites[0].min_step_at_site, 0);
    assert_eq!(
        plan.access_sites[0].bounds,
        FrameBoundsProof::RuntimeGuarded
    );
    assert_eq!(
        plan.access_sites[3].bounds,
        FrameBoundsProof::StaticallyProved
    );

    let (module, lowered) = lower_frame_window_to_zir(&plan, &mut interner)?;

    // Break at t = 0: total_committed == 0, frames_len == 1, frames[0] holds initial seed 10!
    let in_brk0 = FrameEvalInput {
        n_steps: 5,
        init_seed: 10,
        break_at: Some(0),
        sentinels: vec![vec![-20, -10]],
        slice_k: 4,
    };
    let ref0 = eval_frame_plan_ref(&plan, &in_brk0)?;
    let zir0 = eval_lowered_frame_zir(&module, &lowered, &plan, &in_brk0)?;
    assert_eq!(ref0, zir0);
    assert_eq!(ref0.total_committed, 0);
    assert_eq!(ref0.frames_len, 1);
    assert_eq!(ref0.retained_histories[0], vec![10]);
    assert_eq!(ref0.access_results[0], FrameEvalVal::Int(10));
    assert_eq!(ref0.access_results[1], FrameEvalVal::OutOfBounds);
    assert_eq!(ref0.access_results[2], FrameEvalVal::Int(10));
    assert_eq!(ref0.access_results[3], FrameEvalVal::Int(-10));

    // Break at t = 3: steps 0, 1, 2 commit [12, 15, 19]; broken frame 3 commits pre-step 19!
    let in_brk3 = FrameEvalInput {
        n_steps: 5,
        init_seed: 10,
        break_at: Some(3),
        sentinels: vec![vec![-20, -10]],
        slice_k: 4,
    };
    let ref3 = eval_frame_plan_ref(&plan, &in_brk3)?;
    let zir3 = eval_lowered_frame_zir(&module, &lowered, &plan, &in_brk3)?;
    assert_eq!(ref3, zir3);
    assert_eq!(ref3.total_committed, 3);
    assert_eq!(ref3.frames_len, 4);
    assert_eq!(ref3.retained_histories[0], vec![12, 15, 19, 19]);
    assert_eq!(ref3.access_results[1], FrameEvalVal::Int(19));
    assert_eq!(ref3.access_results[2], FrameEvalVal::Int(19));

    // Synthetic 4-tuple step_fn with bad frames_len slot fails closed.
    let mut mb = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let any_f = EdgeFact::typed(ZirType::Unknown);
    let (r, _) = mb.create_region(RegionKind::Function, &[])?;
    let c0 = mb
        .emit_const(r, ConstVal::Int(zed_num::Int::from(0)), int_f, sp)?
        .1;
    let cb = mb.emit_const(r, ConstVal::Bool(true), bool_f, sp)?.1;
    let arr = mb
        .emit_prim(r, PrimOp::ArrayMake, &[], any_f.clone(), sp)?
        .1;
    let tup = mb
        .emit_prim(r, PrimOp::TupleMake, &[c0, cb, arr, arr], any_f, sp)?
        .1;
    mb.set_region_results(r, &[tup])?;
    let bad_fn = mb.add_function(interner.intern("bad4"), r, true, sp)?;
    let bad_mod = mb.finish();
    let mut bad_low = lowered;
    bad_low.step_fn = bad_fn;
    assert!(eval_lowered_frame_zir(&bad_mod, &bad_low, &plan, &in_brk3).is_err());
    Ok(())
}
