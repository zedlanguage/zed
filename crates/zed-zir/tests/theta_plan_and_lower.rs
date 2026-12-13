//! Validation (all positive & negative controls), α-invariant BLAKE3 content
//! addressing, lossless binary codec round-trips, RVSDG `Theta` lowering, and
//! Perceus RC balance verification tests (`R4-01a/gen-zir`).

use std::error::Error;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_span::{BytePos, FileId, Span};
use zed_zir::{
    NodeKind, RcOp, THETA_CODEC_MAGIC, THETA_CODEC_VERSION, ThetaCheckpointSlot, ThetaError,
    ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec,
    ThetaStepCountSpec, ThetaStepLocalSpec, ThetaStopKind, ThetaStopSpec, ThetaWavefrontSpec,
    ZirModule, ZirType, compute_theta_plan_digest, decode_theta_plan, encode_theta_plan,
    lower_theta_plan_to_zir, plan_module_rc, validate_module, validate_theta_plan,
    verify_rc_balance,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sample_valid_plan(interner: &mut Interner) -> ThetaLoopPlan {
    let skipped = interner.intern("skippedByBreak");
    let gen_vars = vec![
        ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 1,
            retention: ThetaRetentionSpec::FixedRing(2),
            may_carry_skipped_sentinel: false,
            debug_name: Some(interner.intern("acc")),
        },
        ThetaGenVarSpec {
            slot: 1,
            ty: ZirType::Array(Box::new(ZirType::Int)),
            local: false,
            carry_forward: true,
            max_lookback: 0,
            retention: ThetaRetentionSpec::BoundedHistory(2),
            may_carry_skipped_sentinel: false,
            debug_name: Some(interner.intern("buf")),
        },
    ];
    let step_locals = vec![
        ThetaStepLocalSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            checkpoint_level: Some(1),
            skippable: false,
            skipped_sentinel_atom: None,
            key_only: true,
            debug_name: Some(interner.intern("a")),
        },
        ThetaStepLocalSpec {
            slot: 1,
            ty: ZirType::Int,
            local: false,
            checkpoint_level: Some(2),
            skippable: true,
            skipped_sentinel_atom: Some(skipped),
            key_only: false,
            debug_name: Some(interner.intern("b")),
        },
        ThetaStepLocalSpec {
            slot: 2,
            ty: ZirType::Int,
            local: true,
            checkpoint_level: None,
            skippable: true,
            skipped_sentinel_atom: Some(skipped),
            key_only: true,
            debug_name: Some(interner.intern("c")),
        },
    ];
    let stops = vec![
        ThetaStopSpec {
            kind: ThetaStopKind::WhileBefore,
            is_presburger: true,
            can_bubble_atom: false,
            reads_primed: false,
        },
        ThetaStopSpec {
            kind: ThetaStopKind::UntilAfter,
            is_presburger: false,
            can_bubble_atom: true,
            reads_primed: true,
        },
    ];
    let checkpoints = vec![
        ThetaCheckpointSlot {
            level: 1,
            break_count: 2,
            new_step_locals: vec![0],
            depends_on_levels: vec![],
            reads_primed: false,
        },
        ThetaCheckpointSlot {
            level: 2,
            break_count: 1,
            new_step_locals: vec![1],
            depends_on_levels: vec![1],
            reads_primed: false,
        },
    ];
    ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        gen_vars,
        step_locals,
        stops,
        checkpoints,
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 0,
            has_upper_bound: true,
        },
        Some(2),
        ThetaKeyOnlySplit {
            enabled: true,
            key_only_slots: vec![0, 2],
            cryptosafe_padded_bound: Some(64),
        },
        true,
        Some(interner.intern("sim")),
        Span::new(FileId(0), BytePos(10), BytePos(40)),
        interner,
    )
}

#[test]
fn validate_theta_plan_rejects_every_invariant_violation() {
    let mut interner = Interner::new();
    let base = sample_valid_plan(&mut interner);
    assert_eq!(validate_theta_plan(&base), Ok(()));
    assert!(base.verify_digest(&interner));
    assert_eq!(base.max_checkpoint_level(), 2);
    assert!(base.has_while_guards());
    assert!(base.has_until_guards());
    assert!(base.has_breaks());
    assert!(base.may_run_zero_steps());
    assert!(base.gen_vars[0].retention.covers_lookback(2));
    assert!(!base.gen_vars[0].retention.covers_lookback(3));
    assert!(ThetaRetentionSpec::FullHistory.covers_lookback(999));
    assert!(base.step_count.is_statically_counted());

    // 1. InvalidGenVarSlot
    let mut p = base.clone();
    p.gen_vars[0].slot = 9;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::InvalidGenVarSlot {
            expected: 0,
            got: 9
        })
    ));

    // 2. GenVarCarriesSkippedSentinel
    let mut p = base.clone();
    p.gen_vars[0].may_carry_skipped_sentinel = true;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::GenVarCarriesSkippedSentinel { slot: 0 })
    ));

    // 3. ZeroFixedRing
    let mut p = base.clone();
    p.gen_vars[0].retention = ThetaRetentionSpec::FixedRing(0);
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::ZeroFixedRing { slot: 0 })
    ));

    // 4. FullHistoryWithoutUpperBound
    let mut p = base.clone();
    p.step_count = ThetaStepCountSpec::RuntimeTested { min_steps: 0 };
    p.key_only_split.enabled = false;
    p.gen_vars[0].retention = ThetaRetentionSpec::FullHistory;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::FullHistoryWithoutUpperBound { slot: 0 })
    ));

    // 5. RetentionTooSmall
    let mut p = base.clone();
    p.gen_vars[0].max_lookback = 4;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::RetentionTooSmall {
            slot: 0,
            lookback: 4,
            retained: 2
        })
    ));

    // 6. RetentionBelowDemandedBound
    let mut p = base.clone();
    p.demanded_bound = Some(5);
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::RetentionBelowDemandedBound {
            slot: 0,
            demanded: 5,
            retained: 2
        })
    ));

    // 7. InvalidStepLocalSlot
    let mut p = base.clone();
    p.step_locals[1].slot = 7;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::InvalidStepLocalSlot {
            expected: 1,
            got: 7
        })
    ));

    // 8. U1BindingMarkedSkippable
    let mut p = base.clone();
    p.step_locals[0].skippable = true;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::U1BindingMarkedSkippable { slot: 0 })
    ));

    // 9. SkippableWithoutBreaks
    let mut p = base.clone();
    p.checkpoints.clear();
    for sl in &mut p.step_locals {
        sl.checkpoint_level = None;
    }
    p.step_locals[1].skippable = true;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::SkippableWithoutBreaks { slot: 1 })
    ));

    // 10. PostBreakLocalNotSkippable
    let mut p = base.clone();
    p.step_locals[2].skippable = false;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::PostBreakLocalNotSkippable {
            slot: 2,
            level: None
        })
    ));

    // 11. InvalidCheckpointLevel
    let mut p = base.clone();
    p.checkpoints[1].level = 3;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::InvalidCheckpointLevel {
            expected: 2,
            got: 3
        })
    ));

    // 12. EmptyCheckpointLevel
    let mut p = base.clone();
    p.checkpoints[0].break_count = 0;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::EmptyCheckpointLevel { level: 1 })
    ));

    // 13. CyclicCheckpointDep (self, zero, and duplicate)
    let mut p = base.clone();
    p.checkpoints[1].depends_on_levels = vec![2];
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::CyclicCheckpointDep { level: 2, dep: 2 })
    ));
    p.checkpoints[1].depends_on_levels = vec![0];
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::CyclicCheckpointDep { level: 2, dep: 0 })
    ));
    p.checkpoints[1].depends_on_levels = vec![1, 1];
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::CyclicCheckpointDep { level: 2, dep: 1 })
    ));

    // 14. PrimedReadInCheckpoint & PrimedReadInWhileGuard
    let mut p = base.clone();
    p.checkpoints[0].reads_primed = true;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::PrimedReadInCheckpoint { level: 1 })
    ));
    let mut p = base.clone();
    p.stops[0].reads_primed = true;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::PrimedReadInWhileGuard { stop_index: 0 })
    ));

    // 15. CheckpointSlotOutOfBounds, DuplicateCheckpointBinding, CheckpointBindingLevelMismatch
    let mut p = base.clone();
    p.checkpoints[0].new_step_locals.push(99);
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::CheckpointSlotOutOfBounds { level: 1, slot: 99 })
    ));
    let mut p = base.clone();
    p.checkpoints[1].new_step_locals.push(0);
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::DuplicateCheckpointBinding {
            slot: 0,
            first_level: 1,
            second_level: 2
        })
    ));
    let mut p = base.clone();
    p.step_locals[0].checkpoint_level = None;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::CheckpointBindingLevelMismatch {
            slot: 0,
            expected: Some(1),
            got: None
        })
    ));

    // 16. Law 15 key-only split rules (+ @cryptosafe padded exception, breaks & non-Presburger stops)
    let mut p = base.clone();
    p.key_only_split.cryptosafe_padded_bound = None;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::KeyOnlySplitWithRuntimeStops)
    ));
    p.checkpoints.clear();
    for sl in &mut p.step_locals {
        sl.checkpoint_level = None;
        sl.skippable = false;
        sl.skipped_sentinel_atom = None;
    }
    // Still rejected because stop[1] has `is_presburger == false`!
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::KeyOnlySplitWithRuntimeStops)
    ));
    p.stops.retain(|s| s.is_presburger);
    assert_eq!(validate_theta_plan(&p), Ok(()));
    p.step_count = ThetaStepCountSpec::RuntimeTested { min_steps: 0 };
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::KeyOnlySplitWithRuntimeStops)
    ));
    p.key_only_split.cryptosafe_padded_bound = Some(64);
    assert_eq!(validate_theta_plan(&p), Ok(()));

    // 16b. Checkpoint level >= 2 missing required dep on level - 1, and ForParallelFam with runtime stops/breaks.
    let mut p = base.clone();
    p.checkpoints[1].depends_on_levels.clear();
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::MissingPrevCheckpointDep { level: 2, prev: 1 })
    ));
    let mut p = base.clone();
    p.kind = ThetaLoopKind::ForParallelFam;
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::ForParallelFamHasRuntimeStops)
    ));

    let mut p = base.clone();
    p.key_only_split.key_only_slots.clear();
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::KeyOnlySplitEmpty)
    ));
    let mut p = base.clone();
    p.key_only_split.key_only_slots = vec![1]; // non-key-only
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::KeyOnlySplitInvalidSlot { slot: 1 })
    ));
    let mut p = base.clone();
    p.key_only_split.key_only_slots = vec![0, 0]; // duplicate
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::KeyOnlySplitInvalidSlot { slot: 0 })
    ));
    let mut p = base.clone();
    p.key_only_split.key_only_slots = vec![99]; // out of bounds
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::KeyOnlySplitInvalidSlot { slot: 99 })
    ));

    // 17. UntilOnlyZeroMinSteps
    let mut p = base;
    p.stops.retain(|s| s.kind == ThetaStopKind::UntilAfter);
    p.step_count = ThetaStepCountSpec::ExactConst(0);
    assert!(matches!(
        validate_theta_plan(&p),
        Err(ThetaError::UntilOnlyZeroMinSteps)
    ));
}

#[test]
fn alpha_invariant_digest_and_binary_codec_roundtrip_all_zir_types() -> TestResult {
    let mut i1 = Interner::new();
    let p1 = sample_valid_plan(&mut i1);

    // Different interner, reversed insertion order, different debug names & span -> SAME digest!
    let mut i2 = Interner::new();
    let _noise = i2.intern("unrelated_noise_symbol");
    let mut p2 = sample_valid_plan(&mut i2);
    p2.loop_debug_name = Some(i2.intern("renamed_loop"));
    p2.gen_vars[0].debug_name = Some(i2.intern("renamed_acc"));
    p2.step_locals[0].debug_name = Some(i2.intern("renamed_a"));
    p2.span = Span::new(FileId(9), BytePos(500), BytePos(900));
    p2.digest = compute_theta_plan_digest(&p2, &i2);
    assert_eq!(p1.digest, p2.digest);

    // Semantic change changes digest.
    let mut p3 = p2.clone();
    p3.has_step_index = false;
    assert_ne!(p3.compute_digest(&i2), p2.digest);

    // Build a plan exercising ALL 19 ZirType variants + all Retention / StepCount / LoopKind variants.
    let mut i3 = Interner::new();
    let f_x = i3.intern("x");
    let port_io = i3.intern("stdio");
    let err_tag = i3.intern("divByZero");
    let all_tys = vec![
        ZirType::Unknown,
        ZirType::Unit,
        ZirType::Bool,
        ZirType::Int,
        ZirType::Rat,
        ZirType::F64,
        ZirType::F32,
        ZirType::Str,
        ZirType::Bytes,
        ZirType::Atom(None),
        ZirType::Atom(Some(err_tag)),
        ZirType::State(port_io),
        ZirType::Tuple(vec![ZirType::Int, ZirType::Bool]),
        ZirType::Record(vec![(f_x, ZirType::Int)]),
        ZirType::Array(Box::new(ZirType::Str)),
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Str)),
        ZirType::Set(Box::new(ZirType::Int)),
        ZirType::Range(Box::new(ZirType::Int)),
        ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        },
        ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(err_tag))]),
    ];
    let gen_vars: Vec<_> = all_tys
        .into_iter()
        .enumerate()
        .map(|(idx, ty)| ThetaGenVarSpec {
            slot: u32::try_from(idx).unwrap_or(0),
            ty,
            local: idx % 2 == 0,
            carry_forward: idx % 3 == 0,
            max_lookback: 0,
            retention: match idx % 4 {
                0 => ThetaRetentionSpec::InPlaceZero,
                1 => ThetaRetentionSpec::FixedRing(1),
                2 => ThetaRetentionSpec::BoundedHistory(2),
                _ => ThetaRetentionSpec::FullHistory,
            },
            may_carry_skipped_sentinel: false,
            debug_name: None,
        })
        .collect();
    let rich = ThetaLoopPlan::new(
        ThetaLoopKind::ForParallelFam,
        gen_vars,
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::DomainLen { min_steps: 1 },
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        Span::synthetic(),
        &i3,
    );
    let encoded = encode_theta_plan(&rich, &i3);
    assert_eq!(&encoded[..4], &THETA_CODEC_MAGIC);
    assert_eq!(
        u16::from_le_bytes([encoded[4], encoded[5]]),
        THETA_CODEC_VERSION
    );
    let mut i4 = Interner::new();
    let decoded = decode_theta_plan(&encoded, &mut i4)?;
    assert_eq!(decoded.digest, rich.digest);
    assert_eq!(decoded.gen_vars.len(), rich.gen_vars.len());

    // Also round-trip sample_valid_plan + ExactConst + RuntimeTested with cryptosafe bound.
    let enc_sample = encode_theta_plan(&p1, &i1);
    let mut i5 = Interner::new();
    let dec_sample = decode_theta_plan(&enc_sample, &mut i5)?;
    assert_eq!(dec_sample.digest, p1.digest);

    let mut crypto = p1.clone();
    crypto.kind = ThetaLoopKind::ForWithStops;
    crypto.step_count = ThetaStepCountSpec::RuntimeTested { min_steps: 0 };
    crypto.key_only_split.cryptosafe_padded_bound = Some(16);
    crypto.digest = crypto.compute_digest(&i1);
    let dec_crypto = decode_theta_plan(&encode_theta_plan(&crypto, &i1), &mut i5)?;
    assert_eq!(dec_crypto.digest, crypto.digest);

    let exact_plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::ExactConst(4),
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        Span::synthetic(),
        &i1,
    );
    let dec_exact = decode_theta_plan(&encode_theta_plan(&exact_plan, &i1), &mut i5)?;
    assert_eq!(dec_exact.digest, exact_plan.digest);

    // Codec negative controls: bad magic, bad version, truncated, trailing bytes, flipped digest, bad tags.
    let mut bad_magic = encoded.clone();
    bad_magic[0] = b'X';
    assert!(matches!(
        decode_theta_plan(&bad_magic, &mut i5),
        Err(ThetaError::Codec { .. })
    ));
    let mut bad_ver = encoded.clone();
    bad_ver[4] = 99;
    assert!(matches!(
        decode_theta_plan(&bad_ver, &mut i5),
        Err(ThetaError::Codec { .. })
    ));
    let mut bad_kind = encoded.clone();
    bad_kind[6] = 99;
    assert!(matches!(
        decode_theta_plan(&bad_kind, &mut i5),
        Err(ThetaError::Codec { .. })
    ));
    let mut bad_bool = encoded.clone();
    bad_bool[7] = 2;
    assert!(matches!(
        decode_theta_plan(&bad_bool, &mut i5),
        Err(ThetaError::Codec { .. })
    ));
    let mut bad_opt = encoded.clone();
    bad_opt[8] = 7;
    assert!(matches!(
        decode_theta_plan(&bad_opt, &mut i5),
        Err(ThetaError::Codec { .. })
    ));
    let mut trailing = encoded.clone();
    trailing.push(0);
    assert!(matches!(
        decode_theta_plan(&trailing, &mut i5),
        Err(ThetaError::Codec { .. })
    ));
    assert!(matches!(
        decode_theta_plan(&encoded[..12], &mut i5),
        Err(ThetaError::Codec { .. })
    ));
    // Exhaustive byte-offset truncation sweep covers every EOF check in codec + type codec.
    for cut in 0..encoded.len() {
        let mut ti = Interner::new();
        assert!(
            matches!(
                decode_theta_plan(&encoded[..cut], &mut ti),
                Err(ThetaError::Codec { .. })
            ),
            "expected Codec error at truncation offset {cut}"
        );
    }
    // Invalid UTF-8 in debug name & count exceeding remaining payload.
    let mut i_utf = Interner::new();
    let mut p_utf = sample_valid_plan(&mut i_utf);
    p_utf.loop_debug_name = Some(i_utf.intern("loop_nm"));
    p_utf.digest = compute_theta_plan_digest(&p_utf, &i_utf);
    let mut b_utf = encode_theta_plan(&p_utf, &i_utf);
    if let Some(pos) = b_utf.windows(7).position(|w| w == b"loop_nm") {
        b_utf[pos] = 0xFF;
        b_utf[pos + 1] = 0xFE;
        assert!(matches!(
            decode_theta_plan(&b_utf, &mut Interner::new()),
            Err(ThetaError::Codec { .. })
        ));
    }
    // Mutate single-byte enum tags across payload: retention/step-count/stop/type tags
    // plus huge count triggers count-exceeds-remaining.
    let mut bad_count = encode_theta_plan(&p_utf, &i_utf);
    // Offset 9 is demanded_bound tag (0 = None), followed by loop_debug_name (1 + len(4) + 7 = 12) -> gen_vars count at offset 22
    if bad_count.len() > 30 {
        for off in 10..bad_count.len().saturating_sub(36) {
            let mut mut_b = bad_count.clone();
            mut_b[off] = 0xFE;
            let _ = decode_theta_plan(&mut_b, &mut Interner::new());
        }
        bad_count[22] = 0xFF;
        bad_count[23] = 0xFF;
        bad_count[24] = 0xFF;
        bad_count[25] = 0x7F;
        assert!(decode_theta_plan(&bad_count, &mut Interner::new()).is_err());
    }
    let mut bad_digest = encoded;
    let last = bad_digest.len() - 1;
    bad_digest[last] ^= 0xFF;
    assert!(matches!(
        decode_theta_plan(&bad_digest, &mut i5),
        Err(ThetaError::DigestMismatch)
    ));
    Ok(())
}

#[test]
fn lower_theta_plan_verifies_structure_rc_balance_and_negative_controls() -> TestResult {
    let mut interner = Interner::new();
    let plan = sample_valid_plan(&mut interner);

    // DigestMismatch rejected before lowering.
    let mut tampered = plan.clone();
    tampered.digest = Digest::from_bytes([0xAA; 32]);
    let mut empty_mod = ZirModule::new();
    assert!(matches!(
        lower_theta_plan_to_zir(&mut empty_mod, &tampered, &mut interner),
        Err(ThetaError::DigestMismatch)
    ));

    // Full lowering with HeapRc Array(Int) + Int + multi-level checkpoints + key_only_split.
    let mut module = ZirModule::new();
    let lowered = lower_theta_plan_to_zir(&mut module, &plan, &mut interner)?;
    assert!(lowered.verify_digest(&module, &interner));
    assert!(lowered.key_only_fam_fn.is_some());
    assert!(matches!(
        module.nodes.get(lowered.theta_node).map(|n| n.kind),
        Some(NodeKind::Theta { body }) if body == lowered.theta_body
    ));
    validate_module(&module)?;
    let rc_plan = plan_module_rc(&module)?;
    verify_rc_balance(&module, &rc_plan)?;

    // Negative control: corrupting an RC op (injecting a bogus Drop on an RC param) MUST fail verify_rc_balance!
    let mut bad_rc = rc_plan;
    let mut mutated = false;
    for (rid, reg) in module.regions.iter_enumerated() {
        let Some(reg_plan) = bad_rc.regions.get_mut(rid) else {
            continue;
        };
        if let Some(&first_vid) = reg.params.iter().find(|&&v| {
            module
                .edge_fact(v)
                .is_some_and(|f| matches!(f.ty, ZirType::Array(_) | ZirType::Tuple(_)))
        }) {
            reg_plan.entry_ops.push(RcOp::Drop(first_vid));
            mutated = true;
            break;
        }
    }
    assert!(mutated);
    assert!(verify_rc_balance(&module, &bad_rc).is_err());

    // Lower empty gen_vars + empty step_locals + Str/Bool gen_vars (verifies HeapRc Str & Unboxed Bool).
    let mut i2 = Interner::new();
    let str_plan = ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![
            ThetaGenVarSpec {
                slot: 0,
                ty: ZirType::Bool,
                local: false,
                carry_forward: false,
                max_lookback: 0,
                retention: ThetaRetentionSpec::InPlaceZero,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
            ThetaGenVarSpec {
                slot: 1,
                ty: ZirType::Str,
                local: false,
                carry_forward: false,
                max_lookback: 0,
                retention: ThetaRetentionSpec::InPlaceZero,
                may_carry_skipped_sentinel: false,
                debug_name: None,
            },
        ],
        vec![],
        vec![ThetaStopSpec {
            kind: ThetaStopKind::UntilAfter,
            is_presburger: false,
            can_bubble_atom: false,
            reads_primed: true,
        }],
        vec![],
        ThetaStepCountSpec::RuntimeTested { min_steps: 1 },
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        Span::synthetic(),
        &i2,
    );
    let mut m2 = ZirModule::new();
    let l2 = lower_theta_plan_to_zir(&mut m2, &str_plan, &mut i2)?;
    assert!(l2.verify_digest(&m2, &i2));
    assert!(l2.key_only_fam_fn.is_none());

    let mut m3 = ZirModule::new();
    let empty_plan = ThetaLoopPlan::new(
        ThetaLoopKind::ForParallelFam,
        vec![],
        vec![],
        vec![],
        vec![],
        ThetaStepCountSpec::ExactConst(3),
        None,
        ThetaKeyOnlySplit::default(),
        true,
        Some(SymId(0)),
        Span::synthetic(),
        &i2,
    );
    let l3 = lower_theta_plan_to_zir(&mut m3, &empty_plan, &mut i2)?;
    assert!(l3.verify_digest(&m3, &i2));
    // Lower a second Theta plan into the same ZirModule (covers `module.entry.is_some()`).
    let l4 = lower_theta_plan_to_zir(&mut m3, &empty_plan, &mut i2)?;
    assert!(l4.verify_digest(&m3, &i2));
    Ok(())
}

#[test]
fn theta_plan_wavefront_codec_roundtrip_and_negative_controls() -> TestResult {
    let mut i1 = Interner::new();
    let base = sample_valid_plan(&mut i1);
    let wf = ThetaWavefrontSpec {
        normal: vec![1, 1],
        dependence_vectors: vec![vec![1, 0], vec![0, 1], vec![1, 1]],
    };
    let with_wf = base.clone().with_wavefront(wf.clone(), &i1);
    let encoded = encode_theta_plan(&with_wf, &i1);
    let mut i2 = Interner::new();
    let decoded = decode_theta_plan(&encoded, &mut i2)?;
    assert_eq!(decoded.wavefront, Some(wf));
    assert_eq!(decoded.digest, with_wf.digest);

    // Dropping the entire wavefront trailer leaves a structurally valid base plan whose
    // digest must fail (proving the digest commits to the wavefront specification).
    let base_len = encode_theta_plan(&base, &i1).len();
    assert!(matches!(
        decode_theta_plan(&encoded[..base_len], &mut Interner::new()),
        Err(ThetaError::DigestMismatch)
    ));
    // Exhaustive truncation inside the wavefront trailer covers every EOF path in decode_wavefront.
    for cut in (base_len + 1)..encoded.len() {
        let mut ti = Interner::new();
        assert!(
            matches!(
                decode_theta_plan(&encoded[..cut], &mut ti),
                Err(ThetaError::Codec { .. })
            ),
            "expected Codec error at wavefront truncation offset {cut}"
        );
    }

    // Bad wavefront magic tag (4 bytes starting at base_len).
    let mut bad_wf_magic = encoded.clone();
    bad_wf_magic[base_len] ^= 0xFF;
    assert!(matches!(
        decode_theta_plan(&bad_wf_magic, &mut Interner::new()),
        Err(ThetaError::Codec { .. })
    ));

    // Trailing byte after valid wavefront trailer.
    let mut trailing = encoded;
    trailing.push(0x42);
    assert!(matches!(
        decode_theta_plan(&trailing, &mut Interner::new()),
        Err(ThetaError::Codec { .. })
    ));
    Ok(())
}
