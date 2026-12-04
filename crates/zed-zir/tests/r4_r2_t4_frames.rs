#![forbid(unsafe_code)]
//! Regressions for `zed-zir::frames` exact-step upper-bound parity, uncapped
//! `Theta` VM execution (`> 16_384` steps), and `O(V + S)` frame-plan synthesis.

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    FrameAccessKind, FrameAccessSite, FrameBoundsProof, FrameEvalInput, FrameEvalVal,
    FramePlanError, FrameVarWindowSpec, FrameWindowPlan, ThetaGenVarSpec, ThetaKeyOnlySplit,
    ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ZirType,
    eval_frame_plan_ref, eval_lowered_frame_zir, lower_frame_window_to_zir,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn exact_step_upper_bound_rejects_consistently_and_accepts_exact_count() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let plan = FrameWindowPlan::new(
        vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 1,
            retention: ThetaRetentionSpec::FixedRing(1),
            sentinel_depth: 0,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        ThetaStepCountSpec::ExactConst(2),
        None,
        false,
        vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::AbsoluteIndex { gen_index: 1 },
            bounds: FrameBoundsProof::StaticallyProved,
            min_step_at_site: 2,
            span: sp,
        }],
        sp,
        &interner,
    )?;
    let (module, lowered) = lower_frame_window_to_zir(&plan, &mut interner)?;

    // Out-of-contract `n_steps = 3 > ExactConst(2)`: BOTH ref & lowered reject identically!
    let over_in = FrameEvalInput {
        n_steps: 3,
        init_seed: 1,
        break_at: None,
        sentinels: vec![vec![]],
        slice_k: 1,
    };
    let ref_over = eval_frame_plan_ref(&plan, &over_in);
    let low_over = eval_lowered_frame_zir(&module, &lowered, &plan, &over_in);
    assert!(matches!(ref_over, Err(FramePlanError::Eval { .. })));
    assert_eq!(ref_over, low_over);

    // Exact-contract `n_steps = 2`: BOTH return `Int(6)` with exact full-result parity!
    let exact_in = FrameEvalInput {
        n_steps: 2,
        init_seed: 1,
        break_at: None,
        sentinels: vec![vec![]],
        slice_k: 1,
    };
    let r_ref = eval_frame_plan_ref(&plan, &exact_in)?;
    let r_low = eval_lowered_frame_zir(&module, &lowered, &plan, &exact_in)?;
    assert_eq!(r_ref, r_low);
    assert_eq!(r_ref.access_results, vec![FrameEvalVal::Int(6)]);
    Ok(())
}

#[test]
fn uncapped_frame_vm_executes_16500_steps_with_exact_ref_parity() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    for step_count in [
        ThetaStepCountSpec::RuntimeTested { min_steps: 0 },
        ThetaStepCountSpec::ExactConst(16_500),
    ] {
        let plan = FrameWindowPlan::new(
            vec![FrameVarWindowSpec {
                slot: 0,
                ty: ZirType::Int,
                local: false,
                max_lookback: 1,
                retention: ThetaRetentionSpec::FixedRing(2),
                sentinel_depth: 0,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            }],
            step_count,
            None,
            false,
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::RelativeLookback { dist: 1 },
                bounds: if matches!(step_count, ThetaStepCountSpec::ExactConst(_)) {
                    FrameBoundsProof::StaticallyProved
                } else {
                    FrameBoundsProof::RuntimeGuarded
                },
                min_step_at_site: step_count.min_steps(),
                span: sp,
            }],
            sp,
            &interner,
        )?;
        let (module, lowered) = lower_frame_window_to_zir(&plan, &mut interner)?;
        let input = FrameEvalInput {
            n_steps: 16_500,
            init_seed: 1,
            break_at: None,
            sentinels: vec![vec![]],
            slice_k: 1,
        };
        let r_ref = eval_frame_plan_ref(&plan, &input)?;
        let r_low = eval_lowered_frame_zir(&module, &lowered, &plan, &input)?;
        assert_eq!(r_ref, r_low);
        assert_eq!(r_ref.total_committed, 16_500);
        assert_eq!(r_ref.access_results, vec![FrameEvalVal::Int(136_149_751)]);
    }
    Ok(())
}

#[test]
fn from_theta_plan_preindex_preserves_all_access_kinds_and_rejects_oob_slot() -> TestRes {
    let interner = Interner::new();
    let sp = Span::synthetic();
    let theta = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![
            ThetaGenVarSpec {
                slot: 0,
                ty: ZirType::Int,
                local: false,
                carry_forward: false,
                max_lookback: 0,
                retention: ThetaRetentionSpec::InPlaceZero,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
            ThetaGenVarSpec {
                slot: 1,
                ty: ZirType::Int,
                local: false,
                carry_forward: false,
                max_lookback: 4,
                retention: ThetaRetentionSpec::FixedRing(4),
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
            ThetaGenVarSpec {
                slot: 2,
                ty: ZirType::Int,
                local: false,
                carry_forward: false,
                max_lookback: 5,
                retention: ThetaRetentionSpec::BoundedHistory(5),
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
        ],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::ExactConst(8),
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        sp,
        &interner,
    );

    // Empty requested_sites defaults sentinel_depth to max_lookback.
    let empty_plan = FrameWindowPlan::from_theta_plan(&theta, &[], &interner)?;
    assert_eq!(empty_plan.vars[0].sentinel_depth, 0);
    assert_eq!(empty_plan.vars[1].sentinel_depth, 4);
    assert_eq!(empty_plan.vars[2].sentinel_depth, 5);

    // Mixed RelativeLookback, SliceLastK, DynamicLookback, AbsoluteIndex per slot.
    let sites = [
        (1, FrameAccessKind::RelativeLookback { dist: 3 }, 1, sp),
        (1, FrameAccessKind::SliceLastK { k: 4 }, 1, sp),
        (2, FrameAccessKind::DynamicLookback { max_window: 5 }, 2, sp),
        (2, FrameAccessKind::AbsoluteIndex { gen_index: 6 }, 8, sp),
    ];
    let plan = FrameWindowPlan::from_theta_plan(&theta, &sites, &interner)?;
    assert_eq!(plan.vars[0].sentinel_depth, 0);
    assert_eq!(plan.vars[1].sentinel_depth, 3);
    assert_eq!(plan.vars[2].sentinel_depth, 3);

    // Out-of-range site slot must still fail closed with OutOfRangeAccessSlot.
    let bad_sites = [(99, FrameAccessKind::RelativeLookback { dist: 1 }, 0, sp)];
    assert!(matches!(
        FrameWindowPlan::from_theta_plan(&theta, &bad_sites, &interner),
        Err(FramePlanError::OutOfRangeAccessSlot {
            site_idx: 0,
            var_slot: 99,
            var_count: 3,
        })
    ));
    Ok(())
}
