//! Comprehensive positive, fail-closed negative, codec, α-hash, lowering, and
//! parity tests for `R5-03/ddg-zir-ir` items `F-14` (`SliceLastK` & `DynamicLookback`)
//! and `F-15` (dynamic RVSDG-keyed `PatchPlan` / `SplicePlan`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    DynamicPatchSpec, EdgeFact, FrameAccessKind, FrameAccessSite, FrameBoundsProof, FrameEvalInput,
    FrameEvalVal, FramePlanError, FrameVarWindowSpec, FrameWindowPlan, FuncId, ModuleBuilder,
    ParamSpec, PatchDomainPrune, PatchEditSpec, PatchKeyPresence, PatchOpKind, PatchPlan,
    PatchPlanError, PatchTargetKind, PrimOp, SplicePlan, ThetaRetentionSpec, ThetaStepCountSpec,
    ValueId, ZirModule, ZirType, decode_frame_window_plan, decode_patch_plan, decode_splice_plan,
    encode_frame_window_plan, encode_patch_plan, encode_splice_plan, eval_frame_plan_ref,
    eval_lowered_frame_zir, infer_bounds_proof, lower_frame_window_to_zir, lower_patch_plan_to_zir,
    lower_splice_plan_to_zir, validate_frame_window_plan, validate_patch_plan,
    validate_splice_plan,
};

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn f14_slice_last_k_and_dynamic_lookback_validation_and_parity() -> TestResult {
    let mut int = Interner::new();
    let sp = Span::synthetic();

    // Negative controls: SliceLastK k==0, k>retention, unsound StaticallyProved.
    let mk_var = |ret, lb, sent| FrameVarWindowSpec {
        slot: 0,
        ty: ZirType::Int,
        local: false,
        max_lookback: lb,
        retention: ret,
        sentinel_depth: sent,
        may_carry_skipped_sentinel: false,
        debug_name: None,
    };

    assert!(matches!(
        FrameWindowPlan::new(
            vec![mk_var(ThetaRetentionSpec::FixedRing(3), 2, 0)],
            ThetaStepCountSpec::ExactConst(6),
            None,
            false,
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::SliceLastK { k: 0 },
                bounds: FrameBoundsProof::RuntimeGuarded,
                min_step_at_site: 6,
                span: sp,
            }],
            sp,
            &int,
        ),
        Err(FramePlanError::ZeroSliceWidth { site_idx: 0 })
    ));

    assert!(matches!(
        FrameWindowPlan::new(
            vec![mk_var(ThetaRetentionSpec::FixedRing(2), 2, 0)],
            ThetaStepCountSpec::ExactConst(6),
            None,
            false,
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::SliceLastK { k: 3 },
                bounds: FrameBoundsProof::RuntimeGuarded,
                min_step_at_site: 6,
                span: sp,
            }],
            sp,
            &int,
        ),
        Err(FramePlanError::SliceExceedsRetention {
            site_idx: 0,
            k: 3,
            retained: 2
        })
    ));

    assert!(matches!(
        FrameWindowPlan::new(
            vec![mk_var(ThetaRetentionSpec::FixedRing(4), 3, 1)],
            ThetaStepCountSpec::ExactConst(6),
            None,
            false,
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::SliceLastK { k: 4 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 2,
                span: sp,
            }],
            sp,
            &int,
        ),
        Err(FramePlanError::UnsoundGuardElision { site_idx: 0, .. })
    ));

    // Negative controls: DynamicLookback max_window==0, >retention, unsound StaticallyProved.
    assert!(matches!(
        FrameWindowPlan::new(
            vec![mk_var(ThetaRetentionSpec::FixedRing(3), 2, 0)],
            ThetaStepCountSpec::ExactConst(6),
            None,
            false,
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::DynamicLookback { max_window: 0 },
                bounds: FrameBoundsProof::RuntimeGuarded,
                min_step_at_site: 6,
                span: sp,
            }],
            sp,
            &int,
        ),
        Err(FramePlanError::ZeroDynamicLookbackWindow { site_idx: 0 })
    ));

    assert!(matches!(
        FrameWindowPlan::new(
            vec![mk_var(ThetaRetentionSpec::FixedRing(2), 2, 0)],
            ThetaStepCountSpec::ExactConst(6),
            None,
            false,
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::DynamicLookback { max_window: 3 },
                bounds: FrameBoundsProof::RuntimeGuarded,
                min_step_at_site: 6,
                span: sp,
            }],
            sp,
            &int,
        ),
        Err(FramePlanError::DynamicLookbackExceedsRetention {
            site_idx: 0,
            max_window: 3,
            retained: 2
        })
    ));

    assert!(matches!(
        FrameWindowPlan::new(
            vec![mk_var(ThetaRetentionSpec::FixedRing(4), 4, 1)],
            ThetaStepCountSpec::ExactConst(6),
            None,
            false,
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::DynamicLookback { max_window: 4 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 2,
                span: sp,
            }],
            sp,
            &int,
        ),
        Err(FramePlanError::UnsoundGuardElision { site_idx: 0, .. })
    ));

    // infer_bounds_proof checks for SliceLastK and DynamicLookback across all retention modes.
    let sc = ThetaStepCountSpec::ExactConst(6);
    assert_eq!(
        infer_bounds_proof(
            ThetaRetentionSpec::InPlaceZero,
            sc,
            0,
            6,
            FrameAccessKind::DynamicLookback { max_window: 1 }
        ),
        FrameBoundsProof::RuntimeGuarded
    );
    assert_eq!(
        infer_bounds_proof(
            ThetaRetentionSpec::FullHistory,
            sc,
            0,
            6,
            FrameAccessKind::DynamicLookback { max_window: 4 }
        ),
        FrameBoundsProof::StaticallyProved
    );
    assert_eq!(
        infer_bounds_proof(
            ThetaRetentionSpec::FixedRing(3),
            sc,
            0,
            3,
            FrameAccessKind::SliceLastK { k: 3 }
        ),
        FrameBoundsProof::StaticallyProved
    );
    assert_eq!(
        infer_bounds_proof(
            ThetaRetentionSpec::FixedRing(3),
            sc,
            1,
            2,
            FrameAccessKind::SliceLastK { k: 3 }
        ),
        FrameBoundsProof::RuntimeGuarded
    );

    // Full parity & codec round-trip for DynamicLookback:
    // site 0: StaticallyProved with sentinel_depth == 0 (zero-Gamma fast path)
    // site 1: StaticallyProved with sentinel_depth == 3 (boundary-covered sentinel path)
    // site 2: RuntimeGuarded (in-ring, sentinel, and OutOfBounds paths)
    let plan = FrameWindowPlan::new(
        vec![
            FrameVarWindowSpec {
                slot: 0,
                ty: ZirType::Int,
                local: false,
                max_lookback: 3,
                retention: ThetaRetentionSpec::FixedRing(3),
                sentinel_depth: 0,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
            FrameVarWindowSpec {
                slot: 1,
                ty: ZirType::Int,
                local: false,
                max_lookback: 3,
                retention: ThetaRetentionSpec::FullHistory,
                sentinel_depth: 3,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
        ],
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 3,
            has_upper_bound: true,
        },
        None,
        false,
        vec![
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::DynamicLookback { max_window: 3 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 3,
                span: sp,
            },
            FrameAccessSite {
                var_slot: 1,
                kind: FrameAccessKind::DynamicLookback { max_window: 3 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 0,
                span: sp,
            },
            FrameAccessSite {
                var_slot: 1,
                kind: FrameAccessKind::DynamicLookback { max_window: 4 },
                bounds: FrameBoundsProof::RuntimeGuarded,
                min_step_at_site: 0,
                span: sp,
            },
        ],
        sp,
        &int,
    )?;
    validate_frame_window_plan(&plan, &int)?;
    let enc = encode_frame_window_plan(&plan, &int);
    let mut dec_int = Interner::new();
    let dec = decode_frame_window_plan(&enc, &mut dec_int)?;
    assert_eq!(dec.digest, plan.digest);

    let (module, lowered) = lower_frame_window_to_zir(&plan, &mut int)?;
    for n_steps in [3u64, 4, 5, 7] {
        let inp = FrameEvalInput {
            n_steps,
            init_seed: 10,
            break_at: None,
            sentinels: vec![vec![], vec![-30, -20, -10]],
            slice_k: 2,
        };
        let r_ref = eval_frame_plan_ref(&plan, &inp)?;
        let r_zir = eval_lowered_frame_zir(&module, &lowered, &plan, &inp)?;
        assert_eq!(r_ref, r_zir);
    }

    // Break-enabled plan exercising DynamicLookback sentinel hit & OutOfBounds under RuntimeGuarded.
    let brk_plan = FrameWindowPlan::new(
        vec![mk_var(ThetaRetentionSpec::FixedRing(3), 3, 2)],
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 0,
            has_upper_bound: true,
        },
        None,
        true,
        vec![FrameAccessSite {
            var_slot: 0,
            kind: FrameAccessKind::DynamicLookback { max_window: 3 },
            bounds: FrameBoundsProof::RuntimeGuarded,
            min_step_at_site: 0,
            span: sp,
        }],
        sp,
        &int,
    )?;
    let (b_mod, b_low) = lower_frame_window_to_zir(&brk_plan, &mut int)?;
    let oob_inp = FrameEvalInput {
        n_steps: 0,
        init_seed: 1,
        break_at: None,
        sentinels: vec![vec![]],
        slice_k: 1,
    };
    let r_oob = eval_frame_plan_ref(&brk_plan, &oob_inp)?;
    assert_eq!(r_oob.access_results[0], FrameEvalVal::OutOfBounds);
    assert_eq!(
        r_oob,
        eval_lowered_frame_zir(&b_mod, &b_low, &brk_plan, &oob_inp)?
    );
    let sent_inp = FrameEvalInput {
        n_steps: 0,
        init_seed: 1,
        break_at: None,
        sentinels: vec![vec![-99]],
        slice_k: 1,
    };
    let r_sent = eval_frame_plan_ref(&brk_plan, &sent_inp)?;
    assert_eq!(r_sent.access_results[0], FrameEvalVal::Int(-99));
    assert_eq!(
        r_sent,
        eval_lowered_frame_zir(&b_mod, &b_low, &brk_plan, &sent_inp)?
    );
    Ok(())
}

#[test]
fn f15_dynamic_patch_and_splice_plans_validation_codec_and_lowering() -> TestResult {
    let mut int = Interner::new();
    let sp = Span::synthetic();

    // Valid dynamic Map patch with version separation, update lambda, and bounded edits.
    let mut spec = DynamicPatchSpec::new(ValueId(0))
        .with_version_edges(ValueId(1), ValueId(2))
        .with_update_lambda(FuncId(0));
    spec.max_dynamic_edits = Some(16);
    spec.may_contain_insert = true;
    spec.may_contain_delete = true;
    let map_dyn = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: true,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(spec, &int);
    validate_patch_plan(&map_dyn)?;
    let bytes = encode_patch_plan(&map_dyn, &int);
    let mut dec_int = Interner::new();
    let dec = decode_patch_plan(&bytes, &mut dec_int)?;
    assert_eq!(dec.digest, map_dyn.digest);
    assert_eq!(dec.dynamic_delta, map_dyn.dynamic_delta);

    // Build a real 2-arg update_lambda `(old, payload) -> old + payload` in `zmod`.
    let mut mb = ModuleBuilder::new();
    let upd_sym = int.intern("dyn_upd");
    let (_, body, params) = mb.begin_function(
        upd_sym,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    let (_, sum_v) = mb.emit_prim(
        body,
        PrimOp::Add,
        &[params[0], params[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    mb.set_region_results(body, &[sum_v])?;
    let mut zmod = mb.finish();
    let lowered = lower_patch_plan_to_zir(&mut zmod, &map_dyn, &mut int)?;
    assert!(lowered.verify_digest(&zmod, &int));

    // Valid dynamic Seq splice.
    let mut sp_spec = DynamicPatchSpec::new(ValueId(3)).with_version_edges(ValueId(4), ValueId(5));
    sp_spec.may_contain_insert = true;
    let seq_splice = SplicePlan::new(
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(sp_spec, &int);
    validate_splice_plan(&seq_splice)?;
    let sbytes = encode_splice_plan(&seq_splice, &int);
    let sdec = decode_splice_plan(&sbytes, &mut dec_int)?;
    assert_eq!(
        sdec.as_patch_plan().digest,
        seq_splice.as_patch_plan().digest
    );
    let mut smod = ZirModule::new();
    let slower = lower_splice_plan_to_zir(&mut smod, &seq_splice, &mut int)?;
    assert!(slower.verify_digest(&smod, &int));

    // Negative controls: version-edge aliasing, unpaired edges, mixed static+dynamic, rank/seq bans, domain prune.
    let mut alias_bp = map_dyn.clone();
    alias_bp.dynamic_delta =
        Some(DynamicPatchSpec::new(ValueId(0)).with_version_edges(ValueId(2), ValueId(2)));
    assert!(matches!(
        validate_patch_plan(&alias_bp),
        Err(PatchPlanError::VersionEdgeAliasing { .. })
    ));

    let mut alias_delta = map_dyn.clone();
    alias_delta.dynamic_delta =
        Some(DynamicPatchSpec::new(ValueId(0)).with_version_edges(ValueId(0), ValueId(2)));
    assert!(matches!(
        validate_patch_plan(&alias_delta),
        Err(PatchPlanError::VersionEdgeAliasing { .. })
    ));

    let mut unpaired = map_dyn.clone();
    let mut uspec = DynamicPatchSpec::new(ValueId(0));
    uspec.base_version_edge = Some(ValueId(1));
    unpaired.dynamic_delta = Some(uspec);
    assert!(matches!(
        validate_patch_plan(&unpaired),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));

    let mut bad_lambda = map_dyn.clone();
    let mut lspec = DynamicPatchSpec::new(ValueId(0));
    lspec.update_lambda = Some(FuncId(0));
    bad_lambda.dynamic_delta = Some(lspec);
    assert!(matches!(
        validate_patch_plan(&bad_lambda),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));

    let mut mixed = map_dyn.clone();
    mixed
        .edits
        .push(PatchEditSpec::set(0, 1, 0, 42, PatchKeyPresence::Dynamic));
    assert!(matches!(
        validate_patch_plan(&mixed),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));

    // RankArray dynamic patch forbids insert/delete; Seq dynamic patch forbids insert.
    let mut r_spec = DynamicPatchSpec::new(ValueId(0));
    r_spec.may_contain_insert = true;
    r_spec.keys_statically_in_domain = true;
    let bad_rank = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(r_spec, &int);
    assert!(matches!(
        validate_patch_plan(&bad_rank),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));

    let bad_seq = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    )
    .with_dynamic_delta(r_spec, &int);
    assert!(matches!(
        validate_patch_plan(&bad_seq),
        Err(PatchPlanError::InvalidDynamicPatch { .. })
    ));

    // Domain prune negative controls on dynamic plans.
    let mut bad_exists = map_dyn.clone();
    bad_exists.domain_prune.may_emit_exists = false;
    assert!(matches!(
        validate_patch_plan(&bad_exists),
        Err(PatchPlanError::InvalidDomainPrune { .. })
    ));
    let mut bad_missing = map_dyn.clone();
    bad_missing.domain_prune.may_emit_missing = false;
    assert!(matches!(
        validate_patch_plan(&bad_missing),
        Err(PatchPlanError::InvalidDomainPrune { .. })
    ));
    let mut bad_oob_map = map_dyn.clone();
    bad_oob_map.domain_prune.may_emit_oob = true;
    assert!(matches!(
        validate_patch_plan(&bad_oob_map),
        Err(PatchPlanError::InvalidDomainPrune { .. })
    ));
    let mut bad_exists_splice = seq_splice.inner.clone();
    bad_exists_splice.domain_prune.may_emit_exists = true;
    assert!(matches!(
        validate_patch_plan(&bad_exists_splice),
        Err(PatchPlanError::InvalidDomainPrune { .. })
    ));

    // Corrupt dynamic_delta option tag in binary payload.
    let mut bad_dyn_tag = bytes.clone();
    // dynamic_delta tag sits immediately after 4-byte edit_count (0 edits -> 33 bytes + spec before digest).
    // Simply check invalid tag by constructing static plan and replacing the 0 tag byte before the 32-byte digest.
    let static_p = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        vec![],
        None,
        sp,
        &int,
    );
    let mut sb = encode_patch_plan(&static_p, &int);
    let dyn_tag_idx = sb.len() - 33;
    sb[dyn_tag_idx] = 7;
    assert!(matches!(
        decode_patch_plan(&sb, &mut dec_int),
        Err(PatchPlanError::Codec { .. })
    ));
    // Corrupt max_dynamic_edits tag inside dynamic payload (13 bytes before trailing 32-byte digest).
    let max_ed_tag_idx = bad_dyn_tag.len() - 32 - 4 - 9;
    bad_dyn_tag[max_ed_tag_idx] = 7;
    assert!(matches!(
        decode_patch_plan(&bad_dyn_tag, &mut dec_int),
        Err(PatchPlanError::Codec { .. })
    ));

    // Full byte-by-byte truncation sweep on dynamic PatchPlan binary payload.
    for cut in 0..bytes.len() {
        assert!(decode_patch_plan(&bytes[..cut], &mut dec_int).is_err());
    }
    Ok(())
}
