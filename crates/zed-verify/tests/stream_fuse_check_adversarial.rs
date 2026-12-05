//! Adversarial step-forgery tests for `zed-verify::stream_fuse_check`
//! (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_verify::{
    StreamFuseCert, StreamFuseCheckError, StreamFuseStep, StreamFuseStepKind,
    compute_stream_fuse_cert_digest, compute_stream_fuse_step_digest, verify_stream_fuse_cert,
};
use zed_zir::{
    KeyExtractorOp, OrderTag, StreamEffect, StreamFoldOp, StreamInjectivityWitness, StreamMapOp,
    StreamPlan, StreamPredOp, StreamStage, StreamStageId, StreamStageKind, WaveScopeDepth,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirProofGrade, compute_arrangement_key,
    compute_stage_alpha_digests, compute_stream_plan_digest,
};

fn st(id: u32, kind: StreamStageKind) -> StreamStage {
    StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: WaveScopeDepth(0),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    }
}

fn non_zero(tag: &str) -> Digest {
    Hasher::hash_str(Domain::Cert, tag)
}

fn sound_witness() -> StreamInjectivityWitness {
    StreamInjectivityWitness {
        catalog_entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Injective,
        grade: ZirProofGrade::Proved,
        requires_collision_atom: false,
        cert_digest: non_zero("sound-inj"),
    }
}

fn seal_cert(
    before: &StreamPlan,
    after: &StreamPlan,
    kinds: Vec<StreamFuseStepKind>,
) -> StreamFuseCert {
    let before_digest = compute_stream_plan_digest(before);
    let after_digest = compute_stream_plan_digest(after);
    let mut running = before_digest;
    let mut steps = Vec::with_capacity(kinds.len());
    for kind in kinds {
        let next = compute_stream_fuse_step_digest(running, &kind);
        steps.push(StreamFuseStep {
            kind,
            before_chain_digest: running,
            after_chain_digest: next,
        });
        running = next;
    }
    let mut cert = StreamFuseCert {
        before_digest,
        after_digest,
        final_chain_digest: running,
        steps,
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_stream_fuse_cert_digest(&cert);
    cert
}

#[test]
fn verifier_rejects_forged_cse_onesided_distinct_and_push_pull_steps() {
    // A. Forged CSE: mismatched OrderTag, mismatched WaveScopeDepth, non-Arrangement, wrong key, bad IDs.
    let mut wave_arr = st(
        2,
        StreamStageKind::Arrangement {
            input: StreamStageId(0),
            key_extractor: KeyExtractorOp::IdentityKey,
            order: OrderTag::Wave,
            scope: WaveScopeDepth(0),
        },
    );
    wave_arr.order = OrderTag::Wave;
    let cse_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            wave_arr,
        ],
        outputs: vec![StreamStageId(1), StreamStageId(2)],
    };
    let alpha_cse = compute_stage_alpha_digests(&cse_plan);
    let key_lex = compute_arrangement_key(
        0,
        WaveScopeDepth(0),
        OrderTag::Lex,
        StreamEffect::Pure,
        KeyExtractorOp::IdentityKey,
        alpha_cse[0],
    );
    for forged in [
        StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(1),
            canonical_stage: StreamStageId(2), // canon >= dup
            arrangement_key: key_lex,
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
        },
        StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(1),
            canonical_stage: StreamStageId(0), // non-arrangement
            arrangement_key: key_lex,
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
        },
        StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(2),
            canonical_stage: StreamStageId(1), // Lex != Wave!
            arrangement_key: key_lex,
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
        },
    ] {
        let c = seal_cert(&cse_plan, &cse_plan, vec![forged]);
        assert!(matches!(
            verify_stream_fuse_cert(&cse_plan, &cse_plan, &c),
            Err(StreamFuseCheckError::InvalidArrangementShare { step: 0, .. })
        ));
    }

    // Wrong α-key on matching-header arrangements over different sources.
    let diff_src_cse = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            st(
                2,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                3,
                StreamStageKind::Arrangement {
                    input: StreamStageId(1),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
        ],
        outputs: vec![StreamStageId(2), StreamStageId(3)],
    };
    let c_diff_key = seal_cert(
        &diff_src_cse,
        &diff_src_cse,
        vec![StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(3),
            canonical_stage: StreamStageId(2),
            arrangement_key: key_lex,
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
        }],
    );
    assert!(matches!(
        verify_stream_fuse_cert(&diff_src_cse, &diff_src_cse, &c_diff_key),
        Err(StreamFuseCheckError::InvalidArrangementShare { step: 0, .. })
    ));

    // B. Forged OneSidedJoin: OOB, non-Arrangement right, wrong join kind, already one-sided,
    //    multi-use left arrangement, stateful Integrate left.
    let join_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                2,
                StreamStageKind::Integrate {
                    input: StreamStageId(0),
                },
            ),
            st(
                3,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(2),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: false,
                },
            ),
            st(
                4,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(1),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: false,
                },
            ),
        ],
        outputs: vec![StreamStageId(3), StreamStageId(4)],
    };
    for forged in [
        StreamFuseStepKind::OneSidedJoin {
            join_stage: StreamStageId(99),
            is_semijoin: false,
            ephemeral_stream: StreamStageId(0),
            indexed_arrangement: StreamStageId(1),
            eliminated_arrangement: None,
        },
        StreamFuseStepKind::OneSidedJoin {
            join_stage: StreamStageId(3),
            is_semijoin: false,
            ephemeral_stream: StreamStageId(2),
            indexed_arrangement: StreamStageId(0), // not Arrangement
            eliminated_arrangement: None,
        },
        StreamFuseStepKind::OneSidedJoin {
            join_stage: StreamStageId(3),
            is_semijoin: true, // actually StreamJoin
            ephemeral_stream: StreamStageId(2),
            indexed_arrangement: StreamStageId(1),
            eliminated_arrangement: None,
        },
        StreamFuseStepKind::OneSidedJoin {
            join_stage: StreamStageId(3),
            is_semijoin: false,
            ephemeral_stream: StreamStageId(2), // Integrate is stateful!
            indexed_arrangement: StreamStageId(1),
            eliminated_arrangement: None,
        },
        StreamFuseStepKind::OneSidedJoin {
            join_stage: StreamStageId(4),
            is_semijoin: false,
            ephemeral_stream: StreamStageId(0),
            indexed_arrangement: StreamStageId(1),
            eliminated_arrangement: Some(StreamStageId(1)), // self-join & multi-use!
        },
    ] {
        let c = seal_cert(&join_plan, &join_plan, vec![forged]);
        assert!(matches!(
            verify_stream_fuse_cert(&join_plan, &join_plan, &c),
            Err(StreamFuseCheckError::InvalidOneSidedJoin { step: 0, .. })
        ));
    }

    // C. Forged ElideDistinct: non-injective KeyMod, missing witness, forged Assumed witness,
    //    witness without witness_stage, non-Distinct target.
    let dist_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::KeyMod { modulus: 4 },
                    invertibility: ZirEdgeInvertibility::FinitelyInvertible,
                    witness: Some(sound_witness()), // forged witness on KeyMod!
                },
            ),
            st(
                2,
                StreamStageKind::Distinct {
                    input: StreamStageId(1),
                },
            ),
            st(
                3,
                StreamStageKind::Distinct {
                    input: StreamStageId(0),
                },
            ),
        ],
        outputs: vec![StreamStageId(2), StreamStageId(3)],
    };
    for forged in [
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(99),
            upstream_stage: StreamStageId(0),
            witness_stage: None,
            witness: None,
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(1), // Map, not Distinct
            upstream_stage: StreamStageId(0),
            witness_stage: None,
            witness: None,
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(2),
            upstream_stage: StreamStageId(1), // KeyMod is NOT injective!
            witness_stage: Some(StreamStageId(1)),
            witness: Some(sound_witness()),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(3),
            upstream_stage: StreamStageId(0),
            witness_stage: Some(StreamStageId(0)), // Source is not Map
            witness: Some(sound_witness()),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(3),
            upstream_stage: StreamStageId(0),
            witness_stage: None,
            witness: Some(sound_witness()), // witness without witness_stage
        },
    ] {
        let c = seal_cert(&dist_plan, &dist_plan, vec![forged]);
        assert!(matches!(
            verify_stream_fuse_cert(&dist_plan, &dist_plan, &c),
            Err(StreamFuseCheckError::InvalidDistinctElision { step: 0, .. })
        ));
    }

    // D. Forged PushPullFuse: Impure port, dual MayFailPure, non-pair-injective Min fold,
    //    multi-use intermediate, len < 2, mismatched scope, wrong has_terminal_fold.
    let fuse_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            StreamStage {
                id: StreamStageId(1),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::MayFailPure { failure_tag: 10 },
                kind: StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::CheckedDivConst(2),
                    invertibility: ZirEdgeInvertibility::Injective,
                    witness: None,
                },
            },
            StreamStage {
                id: StreamStageId(2),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::MayFailPure { failure_tag: 20 },
                kind: StreamStageKind::Where {
                    input: StreamStageId(1),
                    pred: StreamPredOp::ValueModEq { modulus: 2, rem: 0 },
                },
            },
            StreamStage {
                id: StreamStageId(3),
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Impure { port_id: 7 },
                kind: StreamStageKind::Map {
                    input: StreamStageId(2),
                    op: StreamMapOp::ExternalPort { port_id: 7 },
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            },
            st(
                4,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::KeyMod { modulus: 4 },
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            ),
            st(
                5,
                StreamStageKind::Fold {
                    input: StreamStageId(4),
                    op: StreamFoldOp::MinValue,
                },
            ),
            st(
                6,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(1),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            StreamStage {
                id: StreamStageId(7),
                region_id: 1, // different region!
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Where {
                    input: StreamStageId(6),
                    pred: StreamPredOp::AlwaysTrue,
                },
            },
        ],
        outputs: vec![
            StreamStageId(3),
            StreamStageId(5),
            StreamStageId(6),
            StreamStageId(7),
        ],
    };

    for forged in [
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(1)], // len < 2
            has_terminal_fold: false,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(0), StreamStageId(1)], // starts with Source
            has_terminal_fold: false,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(1), StreamStageId(2)], // dual MayFailPure!
            has_terminal_fold: false,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(2), StreamStageId(3)], // Impure!
            has_terminal_fold: false,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(4), StreamStageId(5)], // KeyMod -> MinValue!
            has_terminal_fold: true,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(6), StreamStageId(7)], // mismatched scope + output intermediate!
            has_terminal_fold: false,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(2), StreamStageId(1)], // non-ascending!
            has_terminal_fold: false,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(1), StreamStageId(4)], // broken input link!
            has_terminal_fold: false,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(4), StreamStageId(5)], // has_terminal_fold mismatch
            has_terminal_fold: false,
        },
    ] {
        let c = seal_cert(&fuse_plan, &fuse_plan, vec![forged]);
        assert!(matches!(
            verify_stream_fuse_cert(&fuse_plan, &fuse_plan, &c),
            Err(StreamFuseCheckError::InvalidPushPullFuse { step: 0, .. })
        ));
    }

    // Additional Phase 3/4 guards: witness without witness_stage, region/scope mismatch,
    // has_terminal_fold=true ending on Map or Where, and valid Map -> Where -> Fold(MinValue).
    let orphan_wit_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::Distinct {
                    input: StreamStageId(0),
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    };
    let orphan_wit_cert = seal_cert(
        &orphan_wit_plan,
        &orphan_wit_plan,
        vec![StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(1),
            upstream_stage: StreamStageId(0),
            witness_stage: None,
            witness: Some(StreamInjectivityWitness {
                catalog_entry: ZirCatalogEntry::Identity,
                invertibility: ZirEdgeInvertibility::Bijective,
                grade: ZirProofGrade::Proved,
                requires_collision_atom: false,
                cert_digest: non_zero("orphan-wit"),
            }),
        }],
    );
    assert!(matches!(
        verify_stream_fuse_cert(&orphan_wit_plan, &orphan_wit_plan, &orphan_wit_cert),
        Err(StreamFuseCheckError::InvalidDistinctElision { step: 0, .. })
    ));

    let extra_fuse_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(1),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            StreamStage {
                id: StreamStageId(2),
                region_id: 1, // mismatched region!
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
                effect: StreamEffect::Pure,
                kind: StreamStageKind::Where {
                    input: StreamStageId(1),
                    pred: StreamPredOp::ValueGt(0),
                },
            },
            st(
                3,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(2),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st(
                4,
                StreamStageKind::Where {
                    input: StreamStageId(3),
                    pred: StreamPredOp::ValueGt(0),
                },
            ),
            st(
                5,
                StreamStageKind::Map {
                    input: StreamStageId(4),
                    op: StreamMapOp::AddConst(3),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st(
                6,
                StreamStageKind::Fold {
                    input: StreamStageId(4),
                    op: StreamFoldOp::MinValue,
                },
            ),
        ],
        outputs: vec![StreamStageId(2), StreamStageId(5), StreamStageId(6)],
    };
    for forged in [
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(1), StreamStageId(2)], // region mismatch
            has_terminal_fold: false,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(3), StreamStageId(4)], // ends on Where with terminal_fold=true
            has_terminal_fold: true,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(3), StreamStageId(4), StreamStageId(5)], // ends on Map with terminal_fold=true
            has_terminal_fold: true,
        },
    ] {
        let c = seal_cert(&extra_fuse_plan, &extra_fuse_plan, vec![forged]);
        assert!(matches!(
            verify_stream_fuse_cert(&extra_fuse_plan, &extra_fuse_plan, &c),
            Err(StreamFuseCheckError::InvalidPushPullFuse { step: 0, .. })
        ));
    }

    // Valid Map(AddConst) -> Where -> Fold(MinValue) passes pair-injective + Where check.
    let min_before = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(2),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st(
                2,
                StreamStageKind::Where {
                    input: StreamStageId(1),
                    pred: StreamPredOp::ValueGt(0),
                },
            ),
            st(
                3,
                StreamStageKind::Fold {
                    input: StreamStageId(2),
                    op: StreamFoldOp::MinValue,
                },
            ),
        ],
        outputs: vec![StreamStageId(3)],
    };
    let min_after = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st(
                1,
                StreamStageKind::FusedPushPull {
                    input: StreamStageId(0),
                    steps: vec![
                        zed_zir::FusedChainStep::Map {
                            op: StreamMapOp::AddConst(2),
                            effect: StreamEffect::Pure,
                        },
                        zed_zir::FusedChainStep::Where {
                            pred: StreamPredOp::ValueGt(0),
                            effect: StreamEffect::Pure,
                        },
                    ],
                    terminal_fold: Some(zed_zir::FusedTerminalFold {
                        op: StreamFoldOp::MinValue,
                        effect: StreamEffect::Pure,
                    }),
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    };
    let min_cert = seal_cert(
        &min_before,
        &min_after,
        vec![StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(1), StreamStageId(2), StreamStageId(3)],
            has_terminal_fold: true,
        }],
    );
    let rep = verify_stream_fuse_cert(&min_before, &min_after, &min_cert).expect("min fuse");
    assert_eq!(rep.chains_fused, 1);
}
