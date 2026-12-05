//! Round-2 adversarial soundness rejection suite for `zed-verify::stream_fuse_check`
//! (`R5-02a/stream-fuse`, defects 1–6).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_verify::{
    StreamFuseCert, StreamFuseCheckError, StreamFuseStep, StreamFuseStepKind,
    compute_stream_fuse_cert_digest, compute_stream_fuse_step_digest, verify_stream_fuse_cert,
};
use zed_zir::{
    KeyExtractorOp, OrderTag, StreamEffect, StreamInjectivityWitness, StreamMapOp, StreamPlan,
    StreamPredOp, StreamStage, StreamStageId, StreamStageKind, WaveScopeDepth, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirProofGrade, compute_arrangement_key, compute_stage_alpha_digests,
    compute_stream_plan_digest,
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
fn round2_adversarial_soundness_rejections() {
    let wit = StreamInjectivityWitness {
        catalog_entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        grade: ZirProofGrade::Proved,
        requires_collision_atom: false,
        cert_digest: non_zero("r2-adv-wit"),
    };
    let st_full =
        |id: u32, reg: u32, ord: OrderTag, eff: StreamEffect, kind: StreamStageKind| StreamStage {
            id: StreamStageId(id),
            region_id: reg,
            scope: WaveScopeDepth(0),
            order: ord,
            effect: eff,
            kind,
        };

    // 1. ShareArrangement rejects differing MayFailPure tags and Impure arrangements.
    let eff_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            st_full(
                1,
                0,
                OrderTag::Lex,
                StreamEffect::MayFailPure { failure_tag: 100 },
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::AffineKey {
                        slope: 2,
                        offset: 0,
                    },
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st_full(
                2,
                0,
                OrderTag::Lex,
                StreamEffect::MayFailPure { failure_tag: 200 },
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::AffineKey {
                        slope: 2,
                        offset: 0,
                    },
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st_full(
                3,
                0,
                OrderTag::Lex,
                StreamEffect::Impure { port_id: 7 },
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st_full(
                4,
                0,
                OrderTag::Lex,
                StreamEffect::Impure { port_id: 7 },
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
        ],
        outputs: vec![
            StreamStageId(1),
            StreamStageId(2),
            StreamStageId(3),
            StreamStageId(4),
        ],
    };
    let alpha_eff = compute_stage_alpha_digests(&eff_plan);
    let k100 = compute_arrangement_key(
        0,
        WaveScopeDepth(0),
        OrderTag::Lex,
        StreamEffect::MayFailPure { failure_tag: 100 },
        KeyExtractorOp::AffineKey {
            slope: 2,
            offset: 0,
        },
        alpha_eff[0],
    );
    let k_imp = compute_arrangement_key(
        0,
        WaveScopeDepth(0),
        OrderTag::Lex,
        StreamEffect::Impure { port_id: 7 },
        KeyExtractorOp::IdentityKey,
        alpha_eff[0],
    );
    for forged in [
        StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(2),
            canonical_stage: StreamStageId(1),
            arrangement_key: k100,
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
        },
        StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(4),
            canonical_stage: StreamStageId(3),
            arrangement_key: k_imp,
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
        },
    ] {
        let c = seal_cert(&eff_plan, &eff_plan, vec![forged]);
        assert!(matches!(
            verify_stream_fuse_cert(&eff_plan, &eff_plan, &c),
            Err(StreamFuseCheckError::InvalidArrangementShare { step: 0, .. })
        ));
    }

    // 2 & 5. ElideDistinct rejects MulConst(0), CheckedDivConst(2), Impure Distinct,
    //    Impure Where, StreamSemijoin, and off-chain witness_stage.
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
                    op: StreamMapOp::MulConst(0),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: Some(wit),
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
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::CheckedDivConst(2),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: Some(wit),
                },
            ),
            st(
                4,
                StreamStageKind::Distinct {
                    input: StreamStageId(3),
                },
            ),
            st_full(
                5,
                0,
                OrderTag::Lex,
                StreamEffect::Impure { port_id: 3 },
                StreamStageKind::Distinct {
                    input: StreamStageId(0),
                },
            ),
            st(
                6,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(1),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: Some(wit),
                },
            ),
            st(
                7,
                StreamStageKind::Distinct {
                    input: StreamStageId(0),
                },
            ),
            st(
                8,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                9,
                StreamStageKind::StreamSemijoin {
                    left: StreamStageId(0),
                    right: StreamStageId(8),
                    one_sided_left_ephemeral: false,
                },
            ),
            st(
                10,
                StreamStageKind::Distinct {
                    input: StreamStageId(9),
                },
            ),
            st_full(
                11,
                0,
                OrderTag::Lex,
                StreamEffect::Impure { port_id: 4 },
                StreamStageKind::Where {
                    input: StreamStageId(0),
                    pred: StreamPredOp::AlwaysTrue,
                },
            ),
            st(
                12,
                StreamStageKind::Distinct {
                    input: StreamStageId(11),
                },
            ),
        ],
        outputs: vec![
            StreamStageId(2),
            StreamStageId(4),
            StreamStageId(5),
            StreamStageId(6),
            StreamStageId(7),
            StreamStageId(10),
            StreamStageId(12),
        ],
    };
    for forged in [
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(2),
            upstream_stage: StreamStageId(1),
            witness_stage: Some(StreamStageId(1)),
            witness: Some(wit),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(4),
            upstream_stage: StreamStageId(3),
            witness_stage: Some(StreamStageId(3)),
            witness: Some(wit),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(5),
            upstream_stage: StreamStageId(0),
            witness_stage: None,
            witness: None,
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(7),
            upstream_stage: StreamStageId(0),
            witness_stage: Some(StreamStageId(6)), // off-chain witness!
            witness: Some(wit),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(10),
            upstream_stage: StreamStageId(9), // StreamSemijoin!
            witness_stage: None,
            witness: None,
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(12),
            upstream_stage: StreamStageId(11), // Impure Where!
            witness_stage: None,
            witness: None,
        },
    ] {
        let c = seal_cert(&dist_plan, &dist_plan, vec![forged]);
        assert!(matches!(
            verify_stream_fuse_cert(&dist_plan, &dist_plan, &c),
            Err(StreamFuseCheckError::InvalidDistinctElision { step: 0, .. })
        ));
    }

    // 3 & 6. PushPullFuse rejects stages after non-pair-injective Map and Pure/MayFailPure mixing.
    let pp_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: false,
                },
            ),
            st(
                1,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::KeyMod { modulus: 1 },
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            ),
            st(
                2,
                StreamStageKind::Map {
                    input: StreamStageId(1),
                    op: StreamMapOp::AddConst(1),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st(
                3,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(i64::MAX),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st_full(
                4,
                0,
                OrderTag::Lex,
                StreamEffect::MayFailPure { failure_tag: 77 },
                StreamStageKind::Map {
                    input: StreamStageId(3),
                    op: StreamMapOp::CheckedDivConst(0),
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            ),
            st_full(
                5,
                0,
                OrderTag::Lex,
                StreamEffect::MayFailPure { failure_tag: 77 },
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(i64::MAX),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st(
                6,
                StreamStageKind::Map {
                    input: StreamStageId(5),
                    op: StreamMapOp::MulConst(2),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
        ],
        outputs: vec![StreamStageId(2), StreamStageId(4), StreamStageId(6)],
    };
    for forged in [
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(1), StreamStageId(2)],
            has_terminal_fold: false,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(3), StreamStageId(4)],
            has_terminal_fold: false,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(5), StreamStageId(6)],
            has_terminal_fold: false,
        },
    ] {
        let c = seal_cert(&pp_plan, &pp_plan, vec![forged]);
        assert!(matches!(
            verify_stream_fuse_cert(&pp_plan, &pp_plan, &c),
            Err(StreamFuseCheckError::InvalidPushPullFuse { step: 0, .. })
        ));
    }

    // 4. OneSidedJoin rejects Impure/cross-region/cross-order/stateful-wrapped left arrangements
    //    and cross-region direct ephemeral streams.
    let os_plan = StreamPlan {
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
            st_full(
                2,
                0,
                OrderTag::Lex,
                StreamEffect::Impure { port_id: 5 },
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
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
                StreamStageKind::Delay {
                    input: StreamStageId(0),
                    depth: 1,
                },
            ),
            st(
                5,
                StreamStageKind::Arrangement {
                    input: StreamStageId(4),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                6,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(5),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: false,
                },
            ),
            st_full(
                7,
                1,
                OrderTag::Lex,
                StreamEffect::Pure,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            st(
                8,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(7),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: false,
                },
            ),
        ],
        outputs: vec![StreamStageId(3), StreamStageId(6), StreamStageId(8)],
    };
    for forged in [
        StreamFuseStepKind::OneSidedJoin {
            join_stage: StreamStageId(3),
            is_semijoin: false,
            ephemeral_stream: StreamStageId(0),
            indexed_arrangement: StreamStageId(1),
            eliminated_arrangement: Some(StreamStageId(2)), // Impure left arr!
        },
        StreamFuseStepKind::OneSidedJoin {
            join_stage: StreamStageId(6),
            is_semijoin: false,
            ephemeral_stream: StreamStageId(4), // Stateful Delay wrapped by left arr!
            indexed_arrangement: StreamStageId(1),
            eliminated_arrangement: Some(StreamStageId(5)),
        },
        StreamFuseStepKind::OneSidedJoin {
            join_stage: StreamStageId(8),
            is_semijoin: false,
            ephemeral_stream: StreamStageId(7), // Cross-region direct ephemeral!
            indexed_arrangement: StreamStageId(1),
            eliminated_arrangement: None,
        },
    ] {
        let c = seal_cert(&os_plan, &os_plan, vec![forged]);
        assert!(matches!(
            verify_stream_fuse_cert(&os_plan, &os_plan, &c),
            Err(StreamFuseCheckError::InvalidOneSidedJoin { step: 0, .. })
        ));
    }

    // 5. R5-U3: Forged PushPullFuse combining MayFailPure(77) AddConst(1) + Pure KeyMod(1)
    //    MUST be rejected fail-closed by tiny-TCB verifier (consolidation overflow tag drift!).
    let km_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            st_full(
                1,
                0,
                OrderTag::Lex,
                StreamEffect::MayFailPure { failure_tag: 77 },
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::AddConst(1),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st(
                2,
                StreamStageKind::Map {
                    input: StreamStageId(1),
                    op: StreamMapOp::KeyMod { modulus: 1 },
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            ),
        ],
        outputs: vec![StreamStageId(2)],
    };
    let forged_km = seal_cert(
        &km_plan,
        &km_plan,
        vec![StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(1), StreamStageId(2)],
            has_terminal_fold: false,
        }],
    );
    assert!(matches!(
        verify_stream_fuse_cert(&km_plan, &km_plan, &forged_km),
        Err(StreamFuseCheckError::InvalidPushPullFuse { step: 0, .. })
    ));
}
