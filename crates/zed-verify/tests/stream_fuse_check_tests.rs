//! Adversarial certificate-verification and canonical binary codec tests for
//! `zed-verify::stream_fuse_check` (`KIND_STREAM_FUSE_CERT = 5`, `R5-02a/stream-fuse`).
//!
//! Confirms zero false accepts across forged injectivity witnesses, mismatched
//! `OrderTag`/`WaveScopeDepth`/region CSE merges, fusion across `Impure` port
//! barriers, dual-`MayFailPure` fusion, non-pair-injective `Min`/`Max` fold
//! fusion, unsound one-sided joins, broken hash chains, and malformed binary
//! encodings.

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_verify::{
    CERT_FORMAT_VERSION, CERT_MAGIC, CertError, Grade, KIND_STREAM_FUSE_CERT,
    StreamFuseAuditReport, StreamFuseCert, StreamFuseCheckError, StreamFuseStep,
    StreamFuseStepKind, compute_stream_fuse_cert_digest, compute_stream_fuse_step_digest,
    decode_stream_fuse_cert, encode_stream_fuse_cert, verify_stream_fuse_cert,
};
use zed_zir::{
    ArrangementKey, FusedChainStep, FusedTerminalFold, KeyExtractorOp, OrderTag, StreamEffect,
    StreamFoldOp, StreamInjectivityWitness, StreamMapOp, StreamPlan, StreamPredOp, StreamStage,
    StreamStageId, StreamStageKind, WaveScopeDepth, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirProofGrade, compute_arrangement_key, compute_stage_alpha_digests,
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
fn canonical_binary_codec_round_trip_and_corruption_rejections() {
    assert_eq!(KIND_STREAM_FUSE_CERT, 5);
    let d0 = non_zero("b");
    let d1 = non_zero("a");
    let mut running = d0;
    let mut steps = Vec::new();

    let all_kinds = vec![
        StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(4),
            canonical_stage: StreamStageId(1),
            arrangement_key: ArrangementKey(non_zero("k0")),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
        },
        StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(5),
            canonical_stage: StreamStageId(2),
            arrangement_key: ArrangementKey(non_zero("k1")),
            region_id: 1,
            scope: WaveScopeDepth(2),
            order: OrderTag::Wave,
        },
        StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(6),
            canonical_stage: StreamStageId(3),
            arrangement_key: ArrangementKey(non_zero("k2")),
            region_id: 2,
            scope: WaveScopeDepth(3),
            order: OrderTag::Arrival,
        },
        StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(7),
            canonical_stage: StreamStageId(3),
            arrangement_key: ArrangementKey(non_zero("k3")),
            region_id: 3,
            scope: WaveScopeDepth(4),
            order: OrderTag::CustomComparator(0xDEAD_BEEF),
        },
        StreamFuseStepKind::OneSidedJoin {
            join_stage: StreamStageId(8),
            is_semijoin: false,
            ephemeral_stream: StreamStageId(0),
            indexed_arrangement: StreamStageId(1),
            eliminated_arrangement: Some(StreamStageId(7)),
        },
        StreamFuseStepKind::OneSidedJoin {
            join_stage: StreamStageId(9),
            is_semijoin: true,
            ephemeral_stream: StreamStageId(0),
            indexed_arrangement: StreamStageId(1),
            eliminated_arrangement: None,
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(10),
            upstream_stage: StreamStageId(9),
            witness_stage: None,
            witness: None,
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(11),
            upstream_stage: StreamStageId(10),
            witness_stage: Some(StreamStageId(2)),
            witness: Some(StreamInjectivityWitness {
                catalog_entry: ZirCatalogEntry::Identity,
                invertibility: ZirEdgeInvertibility::Bijective,
                grade: ZirProofGrade::Axiom,
                requires_collision_atom: false,
                cert_digest: non_zero("w1"),
            }),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(12),
            upstream_stage: StreamStageId(11),
            witness_stage: Some(StreamStageId(3)),
            witness: Some(StreamInjectivityWitness {
                catalog_entry: ZirCatalogEntry::TuplePermute,
                invertibility: ZirEdgeInvertibility::Injective,
                grade: ZirProofGrade::CheckedExhaustive,
                requires_collision_atom: true,
                cert_digest: non_zero("w2"),
            }),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(13),
            upstream_stage: StreamStageId(12),
            witness_stage: Some(StreamStageId(4)),
            witness: Some(StreamInjectivityWitness {
                catalog_entry: ZirCatalogEntry::VerifiedFacet,
                invertibility: ZirEdgeInvertibility::FinitelyInvertible,
                grade: ZirProofGrade::Bounded,
                requires_collision_atom: false,
                cert_digest: non_zero("w3"),
            }),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(14),
            upstream_stage: StreamStageId(13),
            witness_stage: Some(StreamStageId(5)),
            witness: Some(StreamInjectivityWitness {
                catalog_entry: ZirCatalogEntry::BitSwizzleAffine,
                invertibility: ZirEdgeInvertibility::Backlinked,
                grade: ZirProofGrade::Obligated,
                requires_collision_atom: false,
                cert_digest: non_zero("w4"),
            }),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(15),
            upstream_stage: StreamStageId(14),
            witness_stage: Some(StreamStageId(6)),
            witness: Some(StreamInjectivityWitness {
                catalog_entry: ZirCatalogEntry::StrictMonotone,
                invertibility: ZirEdgeInvertibility::Injective,
                grade: ZirProofGrade::Assumed,
                requires_collision_atom: false,
                cert_digest: non_zero("w5"),
            }),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(16),
            upstream_stage: StreamStageId(15),
            witness_stage: Some(StreamStageId(7)),
            witness: Some(StreamInjectivityWitness {
                catalog_entry: ZirCatalogEntry::StrictMonotone,
                invertibility: ZirEdgeInvertibility::Injective,
                grade: ZirProofGrade::Unknown,
                requires_collision_atom: false,
                cert_digest: non_zero("w6"),
            }),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(17),
            upstream_stage: StreamStageId(16),
            witness_stage: Some(StreamStageId(8)),
            witness: Some(sound_witness()),
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(1), StreamStageId(2), StreamStageId(3)],
            has_terminal_fold: true,
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(4), StreamStageId(5)],
            has_terminal_fold: false,
        },
    ];
    for kind in all_kinds {
        let next = compute_stream_fuse_step_digest(running, &kind);
        steps.push(StreamFuseStep {
            kind,
            before_chain_digest: running,
            after_chain_digest: next,
        });
        running = next;
    }
    let mut cert = StreamFuseCert {
        before_digest: d0,
        after_digest: d1,
        final_chain_digest: running,
        steps,
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_stream_fuse_cert_digest(&cert);

    let encoded = encode_stream_fuse_cert(&cert);
    let decoded = decode_stream_fuse_cert(&encoded).expect("canonical decode must succeed");
    assert_eq!(decoded, cert);
    assert_eq!(encode_stream_fuse_cert(&decoded), encoded);

    // Header errors: BadMagic, UnsupportedVersion, WrongKind, Truncated, TrailingBytes.
    let mut bad_magic = encoded.clone();
    bad_magic[0] ^= 0xFF;
    assert_eq!(
        decode_stream_fuse_cert(&bad_magic),
        Err(CertError::BadMagic)
    );

    let mut bad_ver = encoded.clone();
    bad_ver[CERT_MAGIC.len()] = (CERT_FORMAT_VERSION + 1) as u8;
    assert!(matches!(
        decode_stream_fuse_cert(&bad_ver),
        Err(CertError::UnsupportedVersion { .. })
    ));

    let mut bad_kind = encoded.clone();
    bad_kind[CERT_MAGIC.len() + 2] = 4;
    assert_eq!(
        decode_stream_fuse_cert(&bad_kind),
        Err(CertError::WrongKind {
            expected: KIND_STREAM_FUSE_CERT,
            found: 4
        })
    );

    assert!(matches!(
        decode_stream_fuse_cert(&encoded[..encoded.len() - 1]),
        Err(CertError::Truncated { .. })
    ));
    let mut trailing = encoded.clone();
    trailing.push(0);
    assert!(matches!(
        decode_stream_fuse_cert(&trailing),
        Err(CertError::TrailingBytes { .. })
    ));

    // Anti-OOM: absurd step count rejected before allocation.
    let mut header_base = Vec::new();
    header_base.extend_from_slice(&CERT_MAGIC);
    header_base.extend_from_slice(&CERT_FORMAT_VERSION.to_le_bytes());
    header_base.push(KIND_STREAM_FUSE_CERT);
    header_base.extend_from_slice(&[0u8; 96]); // 3 digests
    let mut huge_steps = header_base.clone();
    huge_steps.extend_from_slice(&[0xFF, 0xFF, 0x07]); // > MAX_STREAM_FUSE_STEPS
    assert!(matches!(
        decode_stream_fuse_cert(&huge_steps),
        Err(CertError::LengthExceedsInput { .. })
    ));

    // Invalid tags inside step_kind, bool, order_tag, opt_stage, opt_witness, catalog_entry,
    // invertibility, proof_grade, scope > u16::MAX, and oversized fused chain count.
    let mut bad_step_tag = header_base.clone();
    bad_step_tag.push(1); // 1 step
    bad_step_tag.push(9); // invalid step tag
    bad_step_tag.extend_from_slice(&[0u8; 96]);
    assert!(matches!(
        decode_stream_fuse_cert(&bad_step_tag),
        Err(CertError::InvalidTag { tag: 9, .. })
    ));

    // Scope overflow (> u16::MAX) in ShareArrangement.
    let mut bad_scope = header_base.clone();
    bad_scope.push(1);
    bad_scope.push(0); // ShareArrangement
    bad_scope.push(1); // dup
    bad_scope.push(0); // canon
    bad_scope.extend_from_slice(&[0u8; 32]); // key
    bad_scope.push(0); // region
    bad_scope.extend_from_slice(&[0x80, 0x80, 0x04]); // 65536 > u16::MAX
    bad_scope.extend_from_slice(&[0u8; 96]);
    assert!(matches!(
        decode_stream_fuse_cert(&bad_scope),
        Err(CertError::VarintOutOfRange { .. })
    ));

    // Invalid OrderTag inside ShareArrangement.
    let mut bad_ord = header_base.clone();
    bad_ord.push(1);
    bad_ord.push(0);
    bad_ord.push(1);
    bad_ord.push(0);
    bad_ord.extend_from_slice(&[0u8; 32]);
    bad_ord.push(0);
    bad_ord.push(0); // scope
    bad_ord.push(7); // bad OrderTag
    bad_ord.extend_from_slice(&[0u8; 96]);
    assert!(matches!(
        decode_stream_fuse_cert(&bad_ord),
        Err(CertError::InvalidTag { tag: 7, .. })
    ));

    // Invalid bool & opt_stage in OneSidedJoin.
    let mut bad_bool = header_base.clone();
    bad_bool.push(1);
    bad_bool.push(1); // OneSidedJoin
    bad_bool.push(2);
    bad_bool.push(3); // bad bool
    bad_bool.extend_from_slice(&[0u8; 96]);
    assert!(matches!(
        decode_stream_fuse_cert(&bad_bool),
        Err(CertError::InvalidTag { tag: 3, .. })
    ));

    let mut bad_opt_stage = header_base.clone();
    bad_opt_stage.push(1);
    bad_opt_stage.push(1);
    bad_opt_stage.push(2);
    bad_opt_stage.push(0);
    bad_opt_stage.push(0);
    bad_opt_stage.push(1);
    bad_opt_stage.push(5); // bad opt_stage
    bad_opt_stage.extend_from_slice(&[0u8; 96]);
    assert!(matches!(
        decode_stream_fuse_cert(&bad_opt_stage),
        Err(CertError::InvalidTag { tag: 5, .. })
    ));

    // Invalid opt_witness, catalog_entry, invertibility, grade in ElideDistinct.
    let build_elide_prefix = |tail: &[u8]| {
        let mut b = header_base.clone();
        b.push(1);
        b.push(2); // ElideDistinct
        b.push(2);
        b.push(1);
        b.push(0); // witness_stage = None
        b.extend_from_slice(tail);
        b.extend_from_slice(&[0u8; 96]);
        b
    };
    assert!(matches!(
        decode_stream_fuse_cert(&build_elide_prefix(&[9])),
        Err(CertError::InvalidTag { tag: 9, .. })
    ));
    assert!(matches!(
        decode_stream_fuse_cert(&build_elide_prefix(&[1, 0])), // entry 0 invalid
        Err(CertError::InvalidTag { tag: 0, .. })
    ));
    assert!(matches!(
        decode_stream_fuse_cert(&build_elide_prefix(&[1, 1, 9])), // invertibility 9 invalid
        Err(CertError::InvalidTag { tag: 9, .. })
    ));
    assert!(matches!(
        decode_stream_fuse_cert(&build_elide_prefix(&[1, 1, 0, 9])), // grade 9 invalid
        Err(CertError::InvalidTag { tag: 9, .. })
    ));

    // PushPullFuse chain count exceeding MAX_FUSED_CHAIN_STEPS (4096).
    let mut huge_chain = header_base;
    huge_chain.push(1);
    huge_chain.push(3); // PushPullFuse
    huge_chain.extend_from_slice(&[0x81, 0x20]); // 4097
    huge_chain.resize(huge_chain.len() + 4200, 0);
    assert!(matches!(
        decode_stream_fuse_cert(&huge_chain),
        Err(CertError::LengthExceedsInput { .. })
    ));
}

#[test]
fn verifier_accepts_valid_4phase_cert_and_rejects_all_adversarial_forgeries() {
    // Valid 4-phase transformation:
    // 0: Source(0, distinct=true)
    // 1: Arrangement(0, IdentityKey)
    // 2: Arrangement(0, IdentityKey)          <-- Phase 1 CSE merges 2 -> 1
    // 3: Source(1, distinct=true)
    // 4: Arrangement(3, IdentityKey)          <-- Phase 2 OneSidedJoin bypasses 4 -> 3
    // 5: StreamSemijoin(4, 2, one_sided=false)<-- reads 2 (remapped to 1) & 4 (bypasses to 3)
    // 6: Map(5, KeyAffine{2,1}, Injective, sound_witness)
    // 7: Distinct(6)                          <-- Phase 3 ElideDistinct elides 7 -> 6
    // 8: Where(7, ValueGt(0))                 <-- Phase 4 PushPullFuse fuses [Map(6), Where(8), Fold(9)]
    // 9: Fold(8, SumWeighted)
    let wit = sound_witness();
    let before = StreamPlan {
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
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                3,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            st(
                4,
                StreamStageKind::Arrangement {
                    input: StreamStageId(3),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                5,
                StreamStageKind::StreamSemijoin {
                    left: StreamStageId(4),
                    right: StreamStageId(2),
                    one_sided_left_ephemeral: false,
                },
            ),
            st(
                6,
                StreamStageKind::Distinct {
                    input: StreamStageId(5),
                },
            ),
            st(
                7,
                StreamStageKind::Map {
                    input: StreamStageId(6),
                    op: StreamMapOp::KeyAffine {
                        slope: 2,
                        offset: 1,
                    },
                    invertibility: ZirEdgeInvertibility::Injective,
                    witness: Some(wit),
                },
            ),
            st(
                8,
                StreamStageKind::Distinct {
                    input: StreamStageId(7),
                },
            ),
            st(
                9,
                StreamStageKind::Where {
                    input: StreamStageId(8),
                    pred: StreamPredOp::ValueGt(0),
                },
            ),
            st(
                10,
                StreamStageKind::Fold {
                    input: StreamStageId(9),
                    op: StreamFoldOp::SumWeighted,
                },
            ),
        ],
        outputs: vec![StreamStageId(10)],
    };

    // Expected compacted after-plan:
    // 0: Source(0), 1: Arr(0), 2: Source(1), 3: Semijoin(2, 1, one_sided=true), 4: Distinct(3),
    // 5: FusedPushPull(input=4, steps=[Map(KeyAffine), Where(ValueGt(0))], fold=SumWeighted)
    let after = StreamPlan {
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
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            st(
                3,
                StreamStageKind::StreamSemijoin {
                    left: StreamStageId(2),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: true,
                },
            ),
            st(
                4,
                StreamStageKind::Distinct {
                    input: StreamStageId(3),
                },
            ),
            st(
                5,
                StreamStageKind::FusedPushPull {
                    input: StreamStageId(4),
                    steps: vec![
                        FusedChainStep::Map {
                            op: StreamMapOp::KeyAffine {
                                slope: 2,
                                offset: 1,
                            },
                            effect: StreamEffect::Pure,
                        },
                        FusedChainStep::Where {
                            pred: StreamPredOp::ValueGt(0),
                            effect: StreamEffect::Pure,
                        },
                    ],
                    terminal_fold: Some(FusedTerminalFold {
                        op: StreamFoldOp::SumWeighted,
                        effect: StreamEffect::Pure,
                    }),
                },
            ),
        ],
        outputs: vec![StreamStageId(5)],
    };

    let alpha0 = compute_stage_alpha_digests(&before);
    let arr_key = compute_arrangement_key(
        0,
        WaveScopeDepth(0),
        OrderTag::Lex,
        StreamEffect::Pure,
        KeyExtractorOp::IdentityKey,
        alpha0[0],
    );
    let cert = seal_cert(
        &before,
        &after,
        vec![
            StreamFuseStepKind::ShareArrangement {
                duplicate_stage: StreamStageId(2),
                canonical_stage: StreamStageId(1),
                arrangement_key: arr_key,
                region_id: 0,
                scope: WaveScopeDepth(0),
                order: OrderTag::Lex,
            },
            // After Phase 1 compaction: 0=Src0, 1=Arr0, 2=Src1, 3=Arr1, 4=Semijoin(3,1), 5=Dist0, 6=Map, 7=Dist1, 8=Where, 9=Fold
            StreamFuseStepKind::OneSidedJoin {
                join_stage: StreamStageId(4),
                is_semijoin: true,
                ephemeral_stream: StreamStageId(2),
                indexed_arrangement: StreamStageId(1),
                eliminated_arrangement: Some(StreamStageId(3)),
            },
            // After Phase 2 compaction: 0=Src0, 1=Arr0, 2=Src1, 3=Semijoin(2,1), 4=Dist0, 5=Map, 6=Dist1, 7=Where, 8=Fold
            StreamFuseStepKind::ElideDistinct {
                distinct_stage: StreamStageId(6),
                upstream_stage: StreamStageId(5),
                witness_stage: Some(StreamStageId(5)),
                witness: Some(wit),
            },
            // After Phase 3 compaction: 0=Src0, 1=Arr0, 2=Src1, 3=Semijoin(2,1), 4=Dist0, 5=Map, 6=Where, 7=Fold
            StreamFuseStepKind::PushPullFuse {
                stage_ids: vec![StreamStageId(5), StreamStageId(6), StreamStageId(7)],
                has_terminal_fold: true,
            },
        ],
    );

    assert_eq!(
        verify_stream_fuse_cert(&before, &after, &cert),
        Ok(StreamFuseAuditReport {
            grade: Grade::Proved,
            arrangements_shared: 1,
            one_sided_joins: 1,
            distincts_elided: 1,
            chains_fused: 1,
        })
    );

    // 1. Digest & chain tampering rejections.
    let mut bad_cert_d = cert.clone();
    bad_cert_d.cert_digest = non_zero("tampered");
    assert_eq!(
        verify_stream_fuse_cert(&before, &after, &bad_cert_d),
        Err(StreamFuseCheckError::CertDigestMismatch)
    );

    let mut bad_before_d = cert.clone();
    bad_before_d.before_digest = non_zero("wrong-before");
    bad_before_d.cert_digest = compute_stream_fuse_cert_digest(&bad_before_d);
    assert_eq!(
        verify_stream_fuse_cert(&before, &after, &bad_before_d),
        Err(StreamFuseCheckError::BeforeDigestMismatch)
    );

    let mut bad_after_d = cert.clone();
    bad_after_d.after_digest = non_zero("wrong-after");
    bad_after_d.cert_digest = compute_stream_fuse_cert_digest(&bad_after_d);
    assert_eq!(
        verify_stream_fuse_cert(&before, &after, &bad_after_d),
        Err(StreamFuseCheckError::AfterDigestMismatch)
    );

    let mut broken_step_before = cert.clone();
    broken_step_before.steps[0].before_chain_digest = non_zero("broken0");
    broken_step_before.cert_digest = compute_stream_fuse_cert_digest(&broken_step_before);
    assert_eq!(
        verify_stream_fuse_cert(&before, &after, &broken_step_before),
        Err(StreamFuseCheckError::BrokenStepChain { step: 0 })
    );

    let mut broken_step_after = cert.clone();
    broken_step_after.steps[1].after_chain_digest = non_zero("broken1");
    broken_step_after.cert_digest = compute_stream_fuse_cert_digest(&broken_step_after);
    assert_eq!(
        verify_stream_fuse_cert(&before, &after, &broken_step_after),
        Err(StreamFuseCheckError::BrokenStepChain { step: 1 })
    );

    let mut broken_final = cert.clone();
    broken_final.final_chain_digest = non_zero("broken-final");
    broken_final.cert_digest = compute_stream_fuse_cert_digest(&broken_final);
    assert_eq!(
        verify_stream_fuse_cert(&before, &after, &broken_final),
        Err(StreamFuseCheckError::BrokenStepChain { step: 4 })
    );

    // Out-of-order phases rejected.
    let bad_phase = seal_cert(
        &before,
        &after,
        vec![cert.steps[3].kind.clone(), cert.steps[0].kind.clone()],
    );
    assert_eq!(
        verify_stream_fuse_cert(&before, &after, &bad_phase),
        Err(StreamFuseCheckError::OutOfOrderPhase { step: 1 })
    );

    // Valid steps but mismatched `after` plan rejected (`ReplayDigestMismatch`).
    let empty_cert = seal_cert(&before, &after, vec![]);
    assert_eq!(
        verify_stream_fuse_cert(&before, &after, &empty_cert),
        Err(StreamFuseCheckError::ReplayDigestMismatch)
    );
}

#[test]
fn canonical_codec_rejects_every_byte_prefix_truncation() {
    let wit = StreamInjectivityWitness {
        catalog_entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        grade: ZirProofGrade::Proved,
        requires_collision_atom: false,
        cert_digest: non_zero("trunc-wit"),
    };
    let steps = vec![
        StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(2),
            canonical_stage: StreamStageId(1),
            arrangement_key: ArrangementKey(non_zero("trunc-arr")),
            region_id: 7,
            scope: WaveScopeDepth(1),
            order: OrderTag::CustomComparator(99),
        },
        StreamFuseStepKind::OneSidedJoin {
            join_stage: StreamStageId(3),
            is_semijoin: true,
            ephemeral_stream: StreamStageId(0),
            indexed_arrangement: StreamStageId(1),
            eliminated_arrangement: Some(StreamStageId(2)),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(5),
            upstream_stage: StreamStageId(4),
            witness_stage: Some(StreamStageId(4)),
            witness: Some(wit),
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(6), StreamStageId(7)],
            has_terminal_fold: true,
        },
    ];
    let dummy_plan = StreamPlan {
        stages: vec![st(
            0,
            StreamStageKind::Source {
                source_id: 0,
                initially_distinct: true,
            },
        )],
        outputs: vec![StreamStageId(0)],
    };
    let cert = seal_cert(&dummy_plan, &dummy_plan, steps);
    let encoded = encode_stream_fuse_cert(&cert);
    assert_eq!(decode_stream_fuse_cert(&encoded).expect("full"), cert);
    for cut in 0..encoded.len() {
        assert!(
            decode_stream_fuse_cert(&encoded[..cut]).is_err(),
            "truncation at offset {cut}/{} must fail cleanly",
            encoded.len()
        );
    }

    // Pad step 0 past `2 * MIN_STEP_ENCODED_BYTES` so prefix truncation inside step 1
    // exercises every `read_step_kind` / `read_order_tag` / `read_opt_stage` / `read_opt_witness`
    // EOF branch after `count_min` has already accepted the declared step count.
    let pad_step = StreamFuseStepKind::PushPullFuse {
        stage_ids: (0u32..140u32).map(StreamStageId).collect(),
        has_terminal_fold: false,
    };
    for target in [
        StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(2),
            canonical_stage: StreamStageId(1),
            arrangement_key: ArrangementKey(non_zero("trunc-arr-2")),
            region_id: 7,
            scope: WaveScopeDepth(1),
            order: OrderTag::CustomComparator(99),
        },
        StreamFuseStepKind::OneSidedJoin {
            join_stage: StreamStageId(3),
            is_semijoin: true,
            ephemeral_stream: StreamStageId(0),
            indexed_arrangement: StreamStageId(1),
            eliminated_arrangement: Some(StreamStageId(2)),
        },
        StreamFuseStepKind::ElideDistinct {
            distinct_stage: StreamStageId(5),
            upstream_stage: StreamStageId(4),
            witness_stage: Some(StreamStageId(4)),
            witness: Some(wit),
        },
        StreamFuseStepKind::PushPullFuse {
            stage_ids: vec![StreamStageId(6), StreamStageId(7)],
            has_terminal_fold: true,
        },
    ] {
        let two_step = seal_cert(&dummy_plan, &dummy_plan, vec![pad_step.clone(), target]);
        let buf = encode_stream_fuse_cert(&two_step);
        assert_eq!(decode_stream_fuse_cert(&buf).expect("two_step"), two_step);
        for cut in 180..buf.len() {
            assert!(decode_stream_fuse_cert(&buf[..cut]).is_err());
        }
    }
}
