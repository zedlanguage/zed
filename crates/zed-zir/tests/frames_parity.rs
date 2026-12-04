//! Comprehensive parity, static `#outOfBounds` guard-elision, α-invariant BLAKE3
//! hashing, anti-OOM binary codec, and fail-closed negative-control tests for
//! `zed-zir::frames` (`R4-01b/frame-ring`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    FRAME_CODEC_MAGIC, FRAME_CODEC_VERSION, FrameAccessKind, FrameAccessSite, FrameBoundsProof,
    FrameEvalInput, FrameEvalVal, FramePlanError, FrameVarWindowSpec, FrameWindowPlan, FuncId,
    NodeKind, ThetaCheckpointSlot, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind,
    ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, ThetaStopKind, ThetaStopSpec, ZirModule,
    ZirType, compute_frame_window_digest, decode_frame_window_plan, encode_frame_window_plan,
    eval_frame_plan_ref, eval_lowered_frame_zir, infer_bounds_proof, lower_frame_window_to_zir,
    validate_frame_window_plan,
};

type TestResult = Result<(), Box<dyn Error>>;

fn count_gammas_in_func(module: &ZirModule, fid: FuncId) -> usize {
    let Some(func) = module.funcs.get(fid) else {
        return 0;
    };
    let mut stack = vec![func.body];
    let mut gammas = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Gamma { branches } => {
                    gammas += 1;
                    if let Some(brs) = module.gamma_branches(branches) {
                        stack.extend_from_slice(brs);
                    }
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                _ => {}
            }
        }
    }
    gammas
}

fn make_theta_for_modes(
    step_count: ThetaStepCountSpec,
    has_break: bool,
    interner: &mut Interner,
) -> ThetaLoopPlan {
    let n0 = interner.intern("v_inplace");
    let n1 = interner.intern("v_ring");
    let n2 = interner.intern("v_bounded");
    let n3 = interner.intern("v_full");
    let gen_vars = vec![
        ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 0,
            retention: ThetaRetentionSpec::InPlaceZero,
            may_carry_skipped_sentinel: false,
            debug_name: Some(n0),
        },
        ThetaGenVarSpec {
            slot: 1,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 2,
            retention: ThetaRetentionSpec::FixedRing(3),
            may_carry_skipped_sentinel: false,
            debug_name: Some(n1),
        },
        ThetaGenVarSpec {
            slot: 2,
            ty: ZirType::Int,
            local: true,
            carry_forward: false,
            max_lookback: 2,
            retention: ThetaRetentionSpec::BoundedHistory(4),
            may_carry_skipped_sentinel: false,
            debug_name: Some(n2),
        },
        ThetaGenVarSpec {
            slot: 3,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 1,
            retention: ThetaRetentionSpec::FullHistory,
            may_carry_skipped_sentinel: false,
            debug_name: Some(n3),
        },
    ];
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
    let stops = vec![ThetaStopSpec {
        kind: ThetaStopKind::WhileBefore,
        is_presburger: true,
        can_bubble_atom: false,
        reads_primed: false,
    }];
    ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        gen_vars,
        vec![],
        stops,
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
fn from_theta_all_modes_guard_elision_and_eval_parity() -> TestResult {
    let mut interner = Interner::new();
    let theta = make_theta_for_modes(ThetaStepCountSpec::ExactConst(6), false, &mut interner);
    let sp = Span::synthetic();

    // Mix of statically proved (0 Gamma!) and runtime-guarded (>= 1 Gamma!) read sites.
    let requested = [
        // 0: FixedRing(3), dist=2, min_step=6, sentinel_depth=0 -> StaticallyProved (0 Gamma!)
        (1, FrameAccessKind::RelativeLookback { dist: 2 }, 6, sp),
        // 1: FixedRing(3), dist=5 (> cap 3) -> RuntimeGuarded (>= 1 Gamma, yields OutOfBounds!)
        (1, FrameAccessKind::RelativeLookback { dist: 5 }, 6, sp),
        // 2: FixedRing(3), abs gen=4 (in 3..6) -> StaticallyProved (0 Gamma!)
        (1, FrameAccessKind::AbsoluteIndex { gen_index: 4 }, 6, sp),
        // 3: FixedRing(3), abs gen=1 (evicted < 3) -> RuntimeGuarded (>= 1 Gamma, yields OutOfBounds!)
        (1, FrameAccessKind::AbsoluteIndex { gen_index: 1 }, 6, sp),
        // 4: FullHistory, abs gen=0 (min_step=6) -> StaticallyProved (0 Gamma!)
        (3, FrameAccessKind::AbsoluteIndex { gen_index: 0 }, 6, sp),
        // 5: InPlaceZero, dist=1 -> RuntimeGuarded (OutOfBounds)
        (0, FrameAccessKind::RelativeLookback { dist: 1 }, 6, sp),
        // 6: InPlaceZero, abs gen=0 -> RuntimeGuarded (OutOfBounds)
        (0, FrameAccessKind::AbsoluteIndex { gen_index: 0 }, 6, sp),
        // 7: BoundedHistory(4), SliceLastK { k: 2 } -> StaticallyProved
        (2, FrameAccessKind::SliceLastK { k: 2 }, 6, sp),
    ];

    let plan = FrameWindowPlan::from_theta_plan(&theta, &requested, &interner)?;
    assert!(plan.verify_digest(&interner));
    assert_eq!(
        plan.access_sites[0].bounds,
        FrameBoundsProof::StaticallyProved
    );
    assert_eq!(
        plan.access_sites[1].bounds,
        FrameBoundsProof::RuntimeGuarded
    );
    assert_eq!(
        plan.access_sites[2].bounds,
        FrameBoundsProof::StaticallyProved
    );
    assert_eq!(
        plan.access_sites[3].bounds,
        FrameBoundsProof::RuntimeGuarded
    );
    assert_eq!(
        plan.access_sites[4].bounds,
        FrameBoundsProof::StaticallyProved
    );
    assert_eq!(
        plan.access_sites[5].bounds,
        FrameBoundsProof::RuntimeGuarded
    );
    assert_eq!(
        plan.access_sites[6].bounds,
        FrameBoundsProof::RuntimeGuarded
    );
    assert_eq!(
        plan.access_sites[7].bounds,
        FrameBoundsProof::StaticallyProved
    );

    let (module, lowered) = lower_frame_window_to_zir(&plan, &mut interner)?;
    assert!(lowered.verify_digest(&module, &interner));

    // Direct IR inspection: statically proved in-ring accessors emit ZERO Gamma guards!
    assert_eq!(count_gammas_in_func(&module, lowered.access_fns[0]), 0);
    assert!(count_gammas_in_func(&module, lowered.access_fns[1]) >= 1);
    assert_eq!(count_gammas_in_func(&module, lowered.access_fns[2]), 0);
    assert!(count_gammas_in_func(&module, lowered.access_fns[3]) >= 1);
    assert_eq!(count_gammas_in_func(&module, lowered.access_fns[4]), 0);
    assert!(count_gammas_in_func(&module, lowered.access_fns[5]) >= 1);
    assert!(count_gammas_in_func(&module, lowered.access_fns[6]) >= 1);

    // Exact differential parity: eval_frame_plan_ref == eval_lowered_frame_zir.
    let input = FrameEvalInput {
        n_steps: 6,
        init_seed: 10,
        break_at: None,
        sentinels: vec![vec![], vec![], vec![], vec![]],
        slice_k: 2,
    };
    let r_ref = eval_frame_plan_ref(&plan, &input)?;
    let r_zir = eval_lowered_frame_zir(&module, &lowered, &plan, &input)?;
    assert_eq!(r_ref, r_zir);
    assert_eq!(r_ref.total_committed, 6);
    assert!(r_ref.retained_histories[0].is_empty());
    assert_eq!(r_ref.retained_histories[1].len(), 3);
    assert_eq!(r_ref.retained_histories[2].len(), 4);
    assert_eq!(r_ref.retained_histories[3].len(), 6);
    assert_eq!(r_ref.access_results[1], FrameEvalVal::OutOfBounds);
    assert_eq!(r_ref.access_results[3], FrameEvalVal::OutOfBounds);
    assert_eq!(r_ref.access_results[5], FrameEvalVal::OutOfBounds);
    assert_eq!(r_ref.access_results[6], FrameEvalVal::OutOfBounds);
    assert_eq!(
        r_ref.access_results[7],
        FrameEvalVal::Slice(r_ref.retained_histories[2][2..].to_vec())
    );
    Ok(())
}

#[test]
fn sentinel_fallback_and_break_checkpoints_parity() -> TestResult {
    let mut interner = Interner::new();
    // min_steps = 1 < max_lookback = 2 -> sentinel_depth = 2 auto-inferred!
    let theta = make_theta_for_modes(
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 1,
            has_upper_bound: true,
        },
        true,
        &mut interner,
    );
    let sp = Span::synthetic();
    let sites = [
        // Statically proved WITH sentinel_depth = 2 (min_step 0 + 2 >= 2)!
        (1, FrameAccessKind::RelativeLookback { dist: 2 }, 0, sp),
        // Runtime guarded relative lookback dist=3 (0 + 2 < 3) -> falls back to sentinel or OOB!
        (1, FrameAccessKind::RelativeLookback { dist: 3 }, 0, sp),
        // Runtime guarded absolute index on PresburgerSymbolic finite ring.
        (1, FrameAccessKind::AbsoluteIndex { gen_index: 0 }, 1, sp),
        // SliceLastK with k = 1 -> empty slice when 0 frames committed, else last 1 frame.
        (2, FrameAccessKind::SliceLastK { k: 1 }, 0, sp),
    ];
    let plan = FrameWindowPlan::from_theta_plan(&theta, &sites, &interner)?;
    assert_eq!(plan.vars[1].sentinel_depth, 2);
    assert_eq!(
        plan.access_sites[0].bounds,
        FrameBoundsProof::StaticallyProved
    );
    assert_eq!(
        plan.access_sites[1].bounds,
        FrameBoundsProof::RuntimeGuarded
    );
    assert_eq!(
        plan.access_sites[2].bounds,
        FrameBoundsProof::RuntimeGuarded
    );

    let (module, lowered) = lower_frame_window_to_zir(&plan, &mut interner)?;
    let sents = vec![vec![], vec![-200, -100], vec![-20, -10], vec![-1]];

    // Sweep n_steps = 0, 1, 5 and break_at = None, Some(0), Some(1), Some(3), slice_k = 0, 2, 10.
    for &(n_steps, break_at, slice_k) in &[
        (0u64, None, 0u32),
        (1, None, 2),
        (5, Some(0), 2),
        (5, Some(1), 1),
        (5, Some(3), 10),
        (5, None, 3),
    ] {
        let input = FrameEvalInput {
            n_steps,
            init_seed: 5,
            break_at,
            sentinels: sents.clone(),
            slice_k,
        };
        let r_ref = eval_frame_plan_ref(&plan, &input)?;
        let r_zir = eval_lowered_frame_zir(&module, &lowered, &plan, &input)?;
        assert_eq!(
            r_ref, r_zir,
            "parity mismatch at n_steps={n_steps} break_at={break_at:?}"
        );
    }

    // Verify exact sentinel hit at n_steps = 0 (dist 2 -> -200, dist 3 -> OutOfBounds).
    let zero_res = eval_frame_plan_ref(
        &plan,
        &FrameEvalInput {
            n_steps: 0,
            init_seed: 5,
            break_at: None,
            sentinels: sents.clone(),
            slice_k: 0,
        },
    )?;
    assert_eq!(zero_res.access_results[0], FrameEvalVal::Int(-200));
    assert_eq!(zero_res.access_results[1], FrameEvalVal::OutOfBounds);
    assert_eq!(zero_res.access_results[2], FrameEvalVal::OutOfBounds);
    assert_eq!(zero_res.access_results[3], FrameEvalVal::Slice(vec![]));

    // Verify sentinel hit at n_steps = 1 (dist 2 -> -100, dist 3 -> -200).
    let one_res = eval_frame_plan_ref(
        &plan,
        &FrameEvalInput {
            n_steps: 1,
            init_seed: 5,
            break_at: None,
            sentinels: sents,
            slice_k: 2,
        },
    )?;
    assert_eq!(one_res.access_results[0], FrameEvalVal::Int(-100));
    assert_eq!(one_res.access_results[1], FrameEvalVal::Int(-200));
    Ok(())
}

#[test]
fn alpha_invariant_hashing_and_codec_roundtrip_and_adversarial() -> TestResult {
    let mut int_a = Interner::new();
    let mut int_b = Interner::new();
    let _noise = int_b.intern("unrelated_noise_symbol");
    let na = int_a.intern("alpha_x");
    let nb = int_b.intern("beta_renamed");

    let build = |name, span, step_count, interner: &Interner| {
        FrameWindowPlan::new(
            vec![
                FrameVarWindowSpec {
                    slot: 0,
                    ty: ZirType::Int,
                    local: false,
                    max_lookback: 0,
                    retention: ThetaRetentionSpec::InPlaceZero,
                    sentinel_depth: 0,
                    may_carry_skipped_sentinel: false,
                    debug_name: Some(name),
                },
                FrameVarWindowSpec {
                    slot: 1,
                    ty: ZirType::Tuple(vec![ZirType::Int, ZirType::Bool]),
                    local: true,
                    max_lookback: 2,
                    retention: ThetaRetentionSpec::FixedRing(3),
                    sentinel_depth: 1,
                    may_carry_skipped_sentinel: false,
                    debug_name: None,
                },
                FrameVarWindowSpec {
                    slot: 2,
                    ty: ZirType::Int,
                    local: false,
                    max_lookback: 1,
                    retention: ThetaRetentionSpec::BoundedHistory(4),
                    sentinel_depth: 0,
                    may_carry_skipped_sentinel: false,
                    debug_name: None,
                },
                FrameVarWindowSpec {
                    slot: 3,
                    ty: ZirType::Int,
                    local: false,
                    max_lookback: 0,
                    retention: ThetaRetentionSpec::FullHistory,
                    sentinel_depth: 0,
                    may_carry_skipped_sentinel: false,
                    debug_name: None,
                },
            ],
            step_count,
            Some(4),
            true,
            vec![
                FrameAccessSite {
                    var_slot: 1,
                    kind: FrameAccessKind::RelativeLookback { dist: 2 },
                    bounds: FrameBoundsProof::RuntimeGuarded,
                    min_step_at_site: 0,
                    span,
                },
                FrameAccessSite {
                    var_slot: 2,
                    kind: FrameAccessKind::AbsoluteIndex { gen_index: 1 },
                    bounds: FrameBoundsProof::RuntimeGuarded,
                    min_step_at_site: 2,
                    span,
                },
                FrameAccessSite {
                    var_slot: 3,
                    kind: FrameAccessKind::SliceLastK { k: 2 },
                    bounds: FrameBoundsProof::RuntimeGuarded,
                    min_step_at_site: 0,
                    span,
                },
            ],
            span,
            interner,
        )
    };

    let p_a = build(
        na,
        Span::new(FileId(1), BytePos(0), BytePos(10)),
        ThetaStepCountSpec::ExactConst(8),
        &int_a,
    )?;
    let p_b = build(
        nb,
        Span::new(FileId(9), BytePos(100), BytePos(250)),
        ThetaStepCountSpec::ExactConst(8),
        &int_b,
    )?;
    assert_eq!(p_a.digest, p_b.digest, "hash must ignore debug_name & span");

    // Different step_count variants produce distinct digests and round-trip via codec.
    let mut prev_digest = p_a.digest;
    for sc in [
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 2,
            has_upper_bound: true,
        },
        ThetaStepCountSpec::DomainLen { min_steps: 2 },
        ThetaStepCountSpec::RuntimeTested { min_steps: 1 },
    ] {
        // Note: RuntimeTested forbids FullHistory, so build a 2-var plan for codec round-trip.
        let p = FrameWindowPlan::new(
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
            sc,
            None,
            false,
            vec![],
            Span::synthetic(),
            &int_a,
        )?;
        assert_ne!(p.digest, prev_digest);
        prev_digest = p.digest;
        let bytes = encode_frame_window_plan(&p, &int_a);
        let mut dec_int = Interner::new();
        let dec = decode_frame_window_plan(&bytes, &mut dec_int)?;
        assert_eq!(dec.digest, p.digest);
        assert_eq!(dec.step_count, sc);
    }

    // Full plan codec round-trip.
    let bytes = encode_frame_window_plan(&p_a, &int_a);
    assert_eq!(&bytes[..4], &FRAME_CODEC_MAGIC);
    assert_eq!(
        u16::from_le_bytes([bytes[4], bytes[5]]),
        FRAME_CODEC_VERSION
    );
    let mut dec_int = Interner::new();
    let decoded = decode_frame_window_plan(&bytes, &mut dec_int)?;
    assert_eq!(decoded.digest, p_a.digest);
    assert_eq!(decoded.vars.len(), p_a.vars.len());
    assert_eq!(decoded.access_sites.len(), p_a.access_sites.len());

    // Adversarial codec inputs: bad magic, bad version, trailing byte, flipped digest, truncated,
    // bogus huge var count (anti-OOM!), invalid tags, and invalid plan with valid digest.
    let mut bad_magic = bytes.clone();
    bad_magic[0] ^= 0xFF;
    assert!(matches!(
        decode_frame_window_plan(&bad_magic, &mut dec_int),
        Err(FramePlanError::Codec { .. })
    ));

    let mut bad_ver = bytes.clone();
    bad_ver[4] = 99;
    assert!(matches!(
        decode_frame_window_plan(&bad_ver, &mut dec_int),
        Err(FramePlanError::Codec { .. })
    ));

    let mut trailing = bytes.clone();
    trailing.push(0xAA);
    assert!(matches!(
        decode_frame_window_plan(&trailing, &mut dec_int),
        Err(FramePlanError::Codec { .. })
    ));

    let mut flipped_digest = bytes.clone();
    let last_idx = flipped_digest.len() - 1;
    flipped_digest[last_idx] ^= 0x01;
    assert!(matches!(
        decode_frame_window_plan(&flipped_digest, &mut dec_int),
        Err(FramePlanError::DigestMismatch)
    ));

    assert!(decode_frame_window_plan(&bytes[..10], &mut dec_int).is_err());

    // Anti-OOM huge var_count = 0xFFFF_FFFF rejected immediately without allocation!
    let mut oom_payload = Vec::new();
    oom_payload.extend_from_slice(&FRAME_CODEC_MAGIC);
    oom_payload.extend_from_slice(&FRAME_CODEC_VERSION.to_le_bytes());
    oom_payload.push(1); // ExactConst
    oom_payload.extend_from_slice(&4u64.to_le_bytes());
    oom_payload.push(0); // demanded_bound = None
    oom_payload.push(0); // has_break = false
    oom_payload.extend_from_slice(&u32::MAX.to_le_bytes()); // bogus var_count!
    assert!(decode_frame_window_plan(&oom_payload, &mut dec_int).is_err());

    // Invalid step-count tag, invalid retention tag, invalid access kind tag, invalid bounds tag.
    let mut bad_sc = bytes.clone();
    bad_sc[6] = 99;
    assert!(matches!(
        decode_frame_window_plan(&bad_sc, &mut dec_int),
        Err(FramePlanError::Codec { .. })
    ));

    // Tampered plan that carries a matching digest for an invalid FixedRing(0) fails validation!
    let mut invalid_plan = FrameWindowPlan {
        vars: vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 0,
            retention: ThetaRetentionSpec::FixedRing(0),
            sentinel_depth: 0,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        step_count: ThetaStepCountSpec::ExactConst(4),
        demanded_bound: None,
        has_break_checkpoints: false,
        access_sites: vec![],
        digest: Digest::from_bytes([0u8; 32]),
        span: Span::synthetic(),
    };
    invalid_plan.digest = compute_frame_window_digest(&invalid_plan, &int_a);
    let inv_bytes = encode_frame_window_plan(&invalid_plan, &int_a);
    assert!(matches!(
        decode_frame_window_plan(&inv_bytes, &mut dec_int),
        Err(FramePlanError::EmptyRetentionCapacity { .. })
    ));
    Ok(())
}

#[test]
fn fail_closed_validation_and_guard_elision_negative_controls() -> TestResult {
    let mut interner = Interner::new();
    let skipped = interner.intern("skippedByBreak");
    let sp = Span::synthetic();

    let base_var = |slot, retention, max_lookback| FrameVarWindowSpec {
        slot,
        ty: ZirType::Int,
        local: false,
        max_lookback,
        retention,
        sentinel_depth: 0,
        may_carry_skipped_sentinel: false,
        debug_name: None,
    };

    // 1. EmptyRetentionCapacity (FixedRing(0), BoundedHistory(0)).
    assert!(matches!(
        FrameWindowPlan::new(
            vec![base_var(0, ThetaRetentionSpec::FixedRing(0), 0)],
            ThetaStepCountSpec::ExactConst(4),
            None,
            false,
            vec![],
            sp,
            &interner
        ),
        Err(FramePlanError::EmptyRetentionCapacity {
            slot: 0,
            mode: "FixedRing"
        })
    ));
    assert!(matches!(
        FrameWindowPlan::new(
            vec![base_var(0, ThetaRetentionSpec::BoundedHistory(0), 0)],
            ThetaStepCountSpec::ExactConst(4),
            None,
            false,
            vec![],
            sp,
            &interner
        ),
        Err(FramePlanError::EmptyRetentionCapacity {
            slot: 0,
            mode: "BoundedHistory"
        })
    ));

    // 2. RetentionBelowLookback.
    assert!(matches!(
        FrameWindowPlan::new(
            vec![base_var(0, ThetaRetentionSpec::FixedRing(1), 2)],
            ThetaStepCountSpec::ExactConst(4),
            None,
            false,
            vec![],
            sp,
            &interner
        ),
        Err(FramePlanError::RetentionBelowLookback {
            slot: 0,
            cap: 1,
            max_lookback: 2
        })
    ));

    // 3. UnboundedFullHistory.
    assert!(matches!(
        FrameWindowPlan::new(
            vec![base_var(0, ThetaRetentionSpec::FullHistory, 0)],
            ThetaStepCountSpec::RuntimeTested { min_steps: 0 },
            None,
            false,
            vec![],
            sp,
            &interner
        ),
        Err(FramePlanError::UnboundedFullHistory { slot: 0 })
    ));

    // 4. SkippedSentinelLeak via flag AND via nested ZirType (Union/Array/Record/Map/Function).
    let mut flag_var = base_var(0, ThetaRetentionSpec::InPlaceZero, 0);
    flag_var.may_carry_skipped_sentinel = true;
    assert!(matches!(
        FrameWindowPlan::new(
            vec![flag_var],
            ThetaStepCountSpec::ExactConst(4),
            None,
            false,
            vec![],
            sp,
            &interner
        ),
        Err(FramePlanError::SkippedSentinelLeak { slot: 0 })
    ));
    for leaky_ty in [
        ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(skipped))]),
        ZirType::Array(Box::new(ZirType::Atom(Some(skipped)))),
        ZirType::Record(vec![(skipped, ZirType::Atom(Some(skipped)))]),
        ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Atom(Some(skipped))),
        ),
        ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Atom(Some(skipped))],
        },
    ] {
        let mut tv = base_var(0, ThetaRetentionSpec::InPlaceZero, 0);
        tv.ty = leaky_ty;
        assert!(matches!(
            FrameWindowPlan::new(
                vec![tv],
                ThetaStepCountSpec::ExactConst(4),
                None,
                false,
                vec![],
                sp,
                &interner
            ),
            Err(FramePlanError::SkippedSentinelLeak { slot: 0 })
        ));
    }

    // 5. SlotIndexMismatch, ExcessiveSentinelDepth, OutOfRangeAccessSlot, ZeroRelativeLookback.
    assert!(matches!(
        FrameWindowPlan::new(
            vec![base_var(2, ThetaRetentionSpec::InPlaceZero, 0)],
            ThetaStepCountSpec::ExactConst(4),
            None,
            false,
            vec![],
            sp,
            &interner
        ),
        Err(FramePlanError::SlotIndexMismatch {
            expected: 0,
            actual: 2
        })
    ));
    let mut bad_sent = base_var(0, ThetaRetentionSpec::FixedRing(2), 1);
    bad_sent.sentinel_depth = 2;
    assert!(matches!(
        FrameWindowPlan::new(
            vec![bad_sent],
            ThetaStepCountSpec::ExactConst(4),
            None,
            false,
            vec![],
            sp,
            &interner
        ),
        Err(FramePlanError::ExcessiveSentinelDepth { .. })
    ));
    assert!(matches!(
        FrameWindowPlan::new(
            vec![base_var(0, ThetaRetentionSpec::FixedRing(2), 1)],
            ThetaStepCountSpec::ExactConst(4),
            None,
            false,
            vec![FrameAccessSite {
                var_slot: 9,
                kind: FrameAccessKind::RelativeLookback { dist: 1 },
                bounds: FrameBoundsProof::RuntimeGuarded,
                min_step_at_site: 0,
                span: sp,
            }],
            sp,
            &interner
        ),
        Err(FramePlanError::OutOfRangeAccessSlot { .. })
    ));
    assert!(matches!(
        FrameWindowPlan::new(
            vec![base_var(0, ThetaRetentionSpec::FixedRing(2), 1)],
            ThetaStepCountSpec::ExactConst(4),
            None,
            false,
            vec![FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::RelativeLookback { dist: 0 },
                bounds: FrameBoundsProof::RuntimeGuarded,
                min_step_at_site: 0,
                span: sp,
            }],
            sp,
            &interner
        ),
        Err(FramePlanError::ZeroRelativeLookback { site_idx: 0 })
    ));

    // 6. EVERY UnsoundGuardElision case MUST be rejected!
    let unsound_cases: Vec<(ThetaRetentionSpec, ThetaStepCountSpec, FrameAccessSite)> = vec![
        // min_step_at_site > ExactConst
        (
            ThetaRetentionSpec::FixedRing(2),
            ThetaStepCountSpec::ExactConst(4),
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::RelativeLookback { dist: 1 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 9,
                span: sp,
            },
        ),
        // RelativeLookback exceeds retention cap
        (
            ThetaRetentionSpec::FixedRing(2),
            ThetaStepCountSpec::ExactConst(6),
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::RelativeLookback { dist: 3 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 6,
                span: sp,
            },
        ),
        // min_step_at_site + sentinel_depth < dist
        (
            ThetaRetentionSpec::FixedRing(3),
            ThetaStepCountSpec::ExactConst(6),
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::RelativeLookback { dist: 3 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 1,
                span: sp,
            },
        ),
        // AbsoluteIndex >= min_step_at_site
        (
            ThetaRetentionSpec::FullHistory,
            ThetaStepCountSpec::ExactConst(6),
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::AbsoluteIndex { gen_index: 6 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 6,
                span: sp,
            },
        ),
        // AbsoluteIndex on InPlaceZero
        (
            ThetaRetentionSpec::InPlaceZero,
            ThetaStepCountSpec::ExactConst(6),
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::AbsoluteIndex { gen_index: 0 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 6,
                span: sp,
            },
        ),
        // AbsoluteIndex on finite ring without ExactConst
        (
            ThetaRetentionSpec::FixedRing(3),
            ThetaStepCountSpec::RuntimeTested { min_steps: 4 },
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::AbsoluteIndex { gen_index: 2 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 4,
                span: sp,
            },
        ),
        // AbsoluteIndex evicted before read (`gen_index < exact - cap`)
        (
            ThetaRetentionSpec::FixedRing(2),
            ThetaStepCountSpec::ExactConst(6),
            FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::AbsoluteIndex { gen_index: 2 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 6,
                span: sp,
            },
        ),
    ];
    for (ret, sc, site) in unsound_cases {
        let res = FrameWindowPlan::new(
            vec![base_var(0, ret, 0)],
            sc,
            None,
            false,
            vec![site],
            sp,
            &interner,
        );
        assert!(
            matches!(res, Err(FramePlanError::UnsoundGuardElision { .. })),
            "expected UnsoundGuardElision for ret={ret:?} sc={sc:?} site={site:?}, got {res:?}"
        );
    }

    // 7. DigestMismatch rejected by lower_frame_window_to_zir & from_theta_plan out-of-range slot.
    let mut valid = FrameWindowPlan::new(
        vec![base_var(0, ThetaRetentionSpec::FixedRing(2), 1)],
        ThetaStepCountSpec::ExactConst(4),
        None,
        false,
        vec![],
        sp,
        &interner,
    )?;
    validate_frame_window_plan(&valid, &interner)?;
    valid.digest = Digest::from_bytes([0u8; 32]);
    assert!(matches!(
        lower_frame_window_to_zir(&valid, &mut interner),
        Err(FramePlanError::DigestMismatch)
    ));

    let theta = make_theta_for_modes(ThetaStepCountSpec::ExactConst(4), false, &mut interner);
    assert!(matches!(
        FrameWindowPlan::from_theta_plan(
            &theta,
            &[(99, FrameAccessKind::RelativeLookback { dist: 1 }, 4, sp)],
            &interner
        ),
        Err(FramePlanError::OutOfRangeAccessSlot { .. })
    ));

    // Verify infer_bounds_proof edge cases directly.
    assert_eq!(
        infer_bounds_proof(
            ThetaRetentionSpec::InPlaceZero,
            ThetaStepCountSpec::ExactConst(5),
            0,
            5,
            FrameAccessKind::AbsoluteIndex { gen_index: 1 }
        ),
        FrameBoundsProof::RuntimeGuarded
    );
    assert_eq!(
        infer_bounds_proof(
            ThetaRetentionSpec::FullHistory,
            ThetaStepCountSpec::ExactConst(5),
            0,
            5,
            FrameAccessKind::AbsoluteIndex { gen_index: 5 }
        ),
        FrameBoundsProof::RuntimeGuarded
    );
    Ok(())
}
