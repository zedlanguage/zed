//! Independent tiny-TCB verification tests in `zed-verify` for scoped & cyclic
//! `StreamPlan` certificates (`EnterScope`, `LeaveScope`, `NestedFixFeedback`,
//! cyclic `Delay`, and cross-scope join rejection) (`F-16`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, CombinedReplayContext, Grade, LawReplayContext, RewriteStep, StepJustification,
    StreamFuseCert, StreamFuseCheckError, StreamFuseStep, StreamFuseStepKind, VerifyCert,
    compute_stream_fuse_cert_digest, compute_stream_fuse_step_digest, replay_law_cert,
    replay_law_step, verify_combined_cert, verify_stream_fuse_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, KeyExtractorOp, ModuleBuilder, OrderTag, StreamEffect, StreamMapOp,
    StreamPlan, StreamStage, StreamStageId, StreamStageKind, WaveScopeDepth, ZirEdgeInvertibility,
    ZirType, alpha_hash_module, compute_stream_plan_digest,
};

type TestResult = Result<(), Box<dyn Error>>;

fn mk(id: u32, scope: u16, kind: StreamStageKind) -> StreamStage {
    StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: WaveScopeDepth(scope),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    }
}

fn empty_cert(plan: &StreamPlan) -> StreamFuseCert {
    let d = compute_stream_plan_digest(plan);
    let mut cert = StreamFuseCert {
        before_digest: d,
        after_digest: d,
        final_chain_digest: d,
        steps: vec![],
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_stream_fuse_cert_digest(&cert);
    cert
}

#[test]
fn f16_verify_scoped_cyclic_cert_and_reject_unsound_elisions() -> TestResult {
    // 1. Valid cyclic Delay + EnterScope/NestedFixFeedback/LeaveScope identity certificate.
    let valid = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            mk(
                1,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(4),
                    depth: 1,
                },
            ),
            mk(
                2,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(1),
                    inner_scope: 1,
                },
            ),
            mk(
                3,
                1,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(2),
                    step_inc: 1,
                },
            ),
            mk(
                4,
                0,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(3),
                },
            ),
            mk(
                5,
                0,
                StreamStageKind::Distinct {
                    input: StreamStageId(1),
                },
            ),
        ],
        outputs: vec![StreamStageId(5)],
    };
    let rep = verify_stream_fuse_cert(&valid, &valid, &empty_cert(&valid))?;
    assert_eq!(rep.grade, Grade::Proved);

    // 2. Attempting to elide Distinct after a cyclic Delay back-edge must FAIL CLOSED!
    let mut after_bad_elide = valid.clone();
    after_bad_elide.stages.pop();
    after_bad_elide.outputs = vec![StreamStageId(1)];
    let before_d = compute_stream_plan_digest(&valid);
    let after_d = compute_stream_plan_digest(&after_bad_elide);
    let step_kind = StreamFuseStepKind::ElideDistinct {
        distinct_stage: StreamStageId(5),
        upstream_stage: StreamStageId(1),
        witness_stage: None,
        witness: None,
    };
    let step_after = compute_stream_fuse_step_digest(before_d, &step_kind);
    let mut forged = StreamFuseCert {
        before_digest: before_d,
        after_digest: after_d,
        final_chain_digest: step_after,
        steps: vec![StreamFuseStep {
            kind: step_kind,
            before_chain_digest: before_d,
            after_chain_digest: step_after,
        }],
        cert_digest: Digest::ZERO,
    };
    forged.cert_digest = compute_stream_fuse_cert_digest(&forged);
    assert!(matches!(
        verify_stream_fuse_cert(&valid, &after_bad_elide, &forged),
        Err(StreamFuseCheckError::InvalidDistinctElision { .. })
    ));

    // 3. Attempting one-sided join directly over a LeaveScope stateful boundary must FAIL CLOSED!
    let join_plan = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            mk(
                1,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(0),
                    inner_scope: 1,
                },
            ),
            mk(
                2,
                0,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(1),
                },
            ),
            mk(
                3,
                0,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            mk(
                4,
                0,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(2),
                    right: StreamStageId(3),
                    one_sided_left_ephemeral: false,
                },
            ),
        ],
        outputs: vec![StreamStageId(4)],
    };
    let mut join_after = join_plan.clone();
    join_after.stages[4].kind = StreamStageKind::StreamJoin {
        left: StreamStageId(2),
        right: StreamStageId(3),
        one_sided_left_ephemeral: true,
    };
    let jb = compute_stream_plan_digest(&join_plan);
    let ja = compute_stream_plan_digest(&join_after);
    let jstep_kind = StreamFuseStepKind::OneSidedJoin {
        join_stage: StreamStageId(4),
        is_semijoin: false,
        ephemeral_stream: StreamStageId(2),
        indexed_arrangement: StreamStageId(3),
        eliminated_arrangement: None,
    };
    let jstep_after = compute_stream_fuse_step_digest(jb, &jstep_kind);
    let mut jforged = StreamFuseCert {
        before_digest: jb,
        after_digest: ja,
        final_chain_digest: jstep_after,
        steps: vec![StreamFuseStep {
            kind: jstep_kind,
            before_chain_digest: jb,
            after_chain_digest: jstep_after,
        }],
        cert_digest: Digest::ZERO,
    };
    jforged.cert_digest = compute_stream_fuse_cert_digest(&jforged);
    assert!(matches!(
        verify_stream_fuse_cert(&join_plan, &join_after, &jforged),
        Err(StreamFuseCheckError::InvalidOneSidedJoin { .. })
    ));

    // 4. Invalid cross-scope join rejected immediately by verify_stream_fuse_cert.
    let bad_scope = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            mk(
                1,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(0),
                    inner_scope: 1,
                },
            ),
            mk(
                2,
                0,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(0),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: false,
                },
            ),
        ],
        outputs: vec![StreamStageId(2)],
    };
    assert!(matches!(
        verify_stream_fuse_cert(&bad_scope, &bad_scope, &empty_cert(&bad_scope)),
        Err(StreamFuseCheckError::InvalidPlan(_))
    ));

    // 5. Forged ShareArrangement merging semantically distinct cycles (+2 vs +99) must FAIL CLOSED!
    let distinct_cycles = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            mk(
                1,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(4),
                    depth: 1,
                },
            ),
            mk(
                2,
                0,
                StreamStageKind::Map {
                    input: StreamStageId(1),
                    op: StreamMapOp::AddConst(1),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            mk(
                3,
                0,
                StreamStageKind::Map {
                    input: StreamStageId(2),
                    op: StreamMapOp::AddConst(2),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            mk(
                4,
                0,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(0),
                    right: StreamStageId(3),
                    one_sided_left_ephemeral: false,
                },
            ),
            mk(
                5,
                0,
                StreamStageKind::Arrangement {
                    input: StreamStageId(2),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            mk(
                6,
                0,
                StreamStageKind::Delay {
                    input: StreamStageId(9),
                    depth: 1,
                },
            ),
            mk(
                7,
                0,
                StreamStageKind::Map {
                    input: StreamStageId(6),
                    op: StreamMapOp::AddConst(1),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            mk(
                8,
                0,
                StreamStageKind::Map {
                    input: StreamStageId(7),
                    op: StreamMapOp::AddConst(99),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            mk(
                9,
                0,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(0),
                    right: StreamStageId(8),
                    one_sided_left_ephemeral: false,
                },
            ),
            mk(
                10,
                0,
                StreamStageKind::Arrangement {
                    input: StreamStageId(7),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
        ],
        outputs: vec![StreamStageId(5), StreamStageId(10)],
    };
    let mut forged_after = distinct_cycles.clone();
    forged_after.stages.pop();
    forged_after.outputs = vec![StreamStageId(5), StreamStageId(5)];
    let digests = zed_zir::compute_stage_alpha_digests(&distinct_cycles);
    assert_ne!(digests[2], digests[7]);
    let key5 = zed_zir::compute_arrangement_key(
        0,
        WaveScopeDepth(0),
        OrderTag::Lex,
        StreamEffect::Pure,
        KeyExtractorOp::IdentityKey,
        digests[2],
    );
    let dc_b = compute_stream_plan_digest(&distinct_cycles);
    let dc_a = compute_stream_plan_digest(&forged_after);
    let bad_share_kind = StreamFuseStepKind::ShareArrangement {
        duplicate_stage: StreamStageId(10),
        canonical_stage: StreamStageId(5),
        arrangement_key: key5,
        region_id: 0,
        scope: WaveScopeDepth(0),
        order: OrderTag::Lex,
    };
    let dc_step_after = compute_stream_fuse_step_digest(dc_b, &bad_share_kind);
    let mut forged_share = StreamFuseCert {
        before_digest: dc_b,
        after_digest: dc_a,
        final_chain_digest: dc_step_after,
        steps: vec![StreamFuseStep {
            kind: bad_share_kind,
            before_chain_digest: dc_b,
            after_chain_digest: dc_step_after,
        }],
        cert_digest: Digest::ZERO,
    };
    forged_share.cert_digest = compute_stream_fuse_cert_digest(&forged_share);
    assert!(matches!(
        verify_stream_fuse_cert(&distinct_cycles, &forged_after, &forged_share),
        Err(StreamFuseCheckError::InvalidArrangementShare { .. })
    ));
    Ok(())
}

#[test]
fn law_replay_and_combined_cert_preserve_stream_plans_and_reject_tampering() -> TestResult {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");
    let sp = Span::synthetic();
    let plan = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: false,
                },
            ),
            mk(
                1,
                0,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(5),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            mk(
                2,
                0,
                StreamStageKind::Distinct {
                    input: StreamStageId(1),
                },
            ),
        ],
        outputs: vec![StreamStageId(2)],
    };

    let mut b_before = ModuleBuilder::new();
    let (f0, r0, _) = b_before.begin_function(main_sym, &[], true, sp)?;
    let (dead_nid, _) = b_before.emit_const(
        r0,
        ConstVal::Int(Int::from(42)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, live_v) = b_before.emit_const(
        r0,
        ConstVal::Int(Int::from(7)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_before.set_region_results(r0, &[live_v])?;
    b_before.set_entry(f0);
    let mut before = b_before.finish();
    before.stream_plans.push(plan.clone());

    let mut b_after = ModuleBuilder::new();
    let (f1, r1, _) = b_after.begin_function(main_sym, &[], true, sp)?;
    let (_, live_v1) = b_after.emit_const(
        r1,
        ConstVal::Int(Int::from(7)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b_after.set_region_results(r1, &[live_v1])?;
    b_after.set_entry(f1);
    let mut after = b_after.finish();
    after.stream_plans.push(plan);

    let before_h = alpha_hash_module(&before, &interner)?;
    let after_h = alpha_hash_module(&after, &interner)?;
    let step = RewriteStep {
        before: before_h,
        after: after_h,
        matched: vec![dead_nid.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: None,
        },
    };
    let cert = VerifyCert {
        initial: before_h,
        final_addr: after_h,
        steps: vec![step.clone()],
    };

    assert_eq!(
        replay_law_step(
            &before,
            &after,
            &step,
            &interner,
            &LawReplayContext::strict()
        )?,
        Grade::Proved
    );
    assert_eq!(
        replay_law_cert(
            &before,
            &after,
            &cert,
            &interner,
            &LawReplayContext::strict()
        )?,
        Grade::Proved
    );
    let audit = verify_combined_cert(
        &before,
        &after,
        &cert,
        &interner,
        &CombinedReplayContext::strict(),
    )?;
    assert_eq!(audit.grade, Grade::Proved);
    assert_eq!(audit.law_steps, 1);

    // Negative control: silently dropping/altering `after.stream_plans` MUST fail closed
    // even when `step.after` and `cert.final_addr` are forged to match the tampered module.
    let mut tampered = after;
    tampered.stream_plans.clear();
    let tampered_h = alpha_hash_module(&tampered, &interner)?;
    assert_ne!(tampered_h, after_h);
    let forged_step = RewriteStep {
        after: tampered_h,
        ..step
    };
    let forged_cert = VerifyCert {
        initial: before_h,
        final_addr: tampered_h,
        steps: vec![forged_step.clone()],
    };
    assert!(
        replay_law_step(
            &before,
            &tampered,
            &forged_step,
            &interner,
            &LawReplayContext::strict(),
        )
        .is_err()
    );
    assert!(
        replay_law_cert(
            &before,
            &tampered,
            &forged_cert,
            &interner,
            &LawReplayContext::strict(),
        )
        .is_err()
    );
    assert!(
        verify_combined_cert(
            &before,
            &tampered,
            &forged_cert,
            &interner,
            &CombinedReplayContext::strict(),
        )
        .is_err()
    );
    Ok(())
}
