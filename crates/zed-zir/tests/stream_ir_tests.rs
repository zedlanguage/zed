//! Comprehensive tests for first-class ZIR streaming IR metadata, α-invariant
//! BLAKE3 `ArrangementKey` hashing, invertibility tiers, and `O(V + E)`
//! structural validation (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::SymId;
use zed_num::Int;
use zed_zir::{
    FusedChainStep, FusedTerminalFold, KeyExtractorOp, OrderTag, StreamEffect, StreamFoldOp,
    StreamInjectivityWitness, StreamIrError, StreamMapOp, StreamPlan, StreamPredOp, StreamStage,
    StreamStageId, StreamStageKind, WaveScopeDepth, ZirCatalogEntry, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirProofGrade, ZirWitnessDetail, compute_arrangement_key,
    compute_stage_alpha_digests, compute_stream_plan_digest, invertibility_meet,
    preserves_key_uniqueness, remap_stage_inputs, stage_inputs, stage_use_counts,
    validate_stream_plan,
};

fn stage(id: u32, kind: StreamStageKind) -> StreamStage {
    StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: WaveScopeDepth(0),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    }
}

fn non_zero_digest(label: &str) -> Digest {
    Hasher::hash_str(Domain::Cert, label)
}

fn make_cert(
    entry: ZirCatalogEntry,
    inv: ZirEdgeInvertibility,
    detail: ZirWitnessDetail,
    requires_collision_atom: bool,
    digest: Digest,
) -> ZirInjectivityCert {
    ZirInjectivityCert {
        catalog_version: 2,
        entry,
        invertibility: inv,
        requires_collision_atom,
        digest,
        detail,
        sub_witnesses: Vec::new(),
    }
}

#[test]
fn invertibility_tiers_witness_projection_and_map_op_predicates() {
    use ZirEdgeInvertibility::{Backlinked, Bijective, FinitelyInvertible, Injective};
    let tiers = [Bijective, Injective, FinitelyInvertible, Backlinked];
    for (i, &a) in tiers.iter().enumerate() {
        for (j, &b) in tiers.iter().enumerate() {
            assert_eq!(invertibility_meet(a, b), tiers[i.max(j)]);
        }
    }
    assert!(preserves_key_uniqueness(Bijective));
    assert!(preserves_key_uniqueness(Injective));
    assert!(!preserves_key_uniqueness(FinitelyInvertible));
    assert!(!preserves_key_uniqueness(Backlinked));

    // Project real ZirInjectivityCerts into StreamInjectivityWitness across all detail classes.
    let d1 = non_zero_digest("affine");
    let w_affine = StreamInjectivityWitness::from_remap_cert(&make_cert(
        ZirCatalogEntry::StrictMonotone,
        Bijective,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(1),
            offset: Int::from(5),
        },
        false,
        d1,
    ));
    assert!(w_affine.is_sound_for_distinct_elision());
    assert_eq!(w_affine.grade, ZirProofGrade::Proved);

    let w_lit = StreamInjectivityWitness::from_remap_cert(&make_cert(
        ZirCatalogEntry::Identity,
        Bijective,
        ZirWitnessDetail::ExhaustiveLiteral { entry_count: 4 },
        false,
        non_zero_digest("lit"),
    ));
    assert!(w_lit.is_sound_for_distinct_elision());
    assert_eq!(w_lit.grade, ZirProofGrade::CheckedExhaustive);

    let w_assumed = StreamInjectivityWitness::from_remap_cert(&make_cert(
        ZirCatalogEntry::VerifiedFacet,
        Injective,
        ZirWitnessDetail::VerifiedCall {
            target_id: 7,
            grade: ZirProofGrade::Assumed,
        },
        false,
        non_zero_digest("assumed"),
    ));
    assert!(!w_assumed.is_sound_for_distinct_elision());

    let w_txn = StreamInjectivityWitness::from_remap_cert(&make_cert(
        ZirCatalogEntry::VerifiedFacet,
        Injective,
        ZirWitnessDetail::UniqueField {
            field: SymId(1),
            grade: ZirProofGrade::Proved,
            transactional: true,
        },
        true,
        non_zero_digest("txn"),
    ));
    assert!(!w_txn.is_sound_for_distinct_elision());

    let mut w_zero = w_affine;
    w_zero.cert_digest = Digest::ZERO;
    assert!(!w_zero.is_sound_for_distinct_elision());

    // StreamMapOp key-injectivity & pair-injectivity classifications.
    assert!(StreamMapOp::Identity.is_provably_key_injective());
    assert!(StreamMapOp::AddConst(1).is_provably_key_injective());
    assert!(StreamMapOp::MulConst(0).is_provably_key_injective());
    assert!(StreamMapOp::CheckedDivConst(2).is_provably_key_injective());
    assert!(StreamMapOp::TagValue(3).is_provably_key_injective());
    assert!(
        StreamMapOp::KeyAffine {
            slope: -1,
            offset: 4
        }
        .is_provably_key_injective()
    );
    assert!(
        !StreamMapOp::KeyAffine {
            slope: 0,
            offset: 4
        }
        .is_provably_key_injective()
    );
    assert!(!StreamMapOp::KeyMod { modulus: 8 }.is_provably_key_injective());
    assert!(!StreamMapOp::ExternalPort { port_id: 1 }.is_provably_key_injective());
    assert!(!StreamMapOp::Identity.can_fail());
    assert!(!StreamMapOp::TagValue(1).can_fail());
    assert!(!StreamMapOp::KeyMod { modulus: 4 }.can_fail());
    assert!(!StreamMapOp::Identity.can_fail_stage());
    assert!(!StreamMapOp::TagValue(1).can_fail_stage());
    assert!(StreamMapOp::KeyMod { modulus: 4 }.can_fail_stage());
    assert!(StreamMapOp::AddConst(1).can_fail_stage());
    assert!(StreamMapOp::MulConst(0).can_fail_stage());
    assert!(StreamMapOp::AddConst(1).can_fail());
    assert!(StreamMapOp::MulConst(2).can_fail());
    assert!(StreamMapOp::CheckedDivConst(2).can_fail());
    assert!(
        StreamMapOp::KeyAffine {
            slope: 1,
            offset: 0
        }
        .can_fail()
    );
    assert!(StreamMapOp::ExternalPort { port_id: 1 }.can_fail());
    assert!(!StreamPredOp::AlwaysTrue.can_fail());
    assert!(!StreamPredOp::ValueGt(0).can_fail());
    assert!(StreamPredOp::ValueModEq { modulus: 2, rem: 0 }.can_fail());
    assert!(StreamFoldOp::SumWeighted.can_fail());
    assert!(StreamFoldOp::CountWeighted.can_fail());
    assert!(!StreamFoldOp::MinValue.can_fail());
    assert!(!StreamFoldOp::MaxValue.can_fail());

    assert!(StreamMapOp::Identity.is_pair_injective());
    assert!(StreamMapOp::AddConst(1).is_pair_injective());
    assert!(StreamMapOp::MulConst(2).is_pair_injective());
    assert!(!StreamMapOp::MulConst(0).is_pair_injective());
    assert!(
        StreamMapOp::KeyAffine {
            slope: 3,
            offset: 1
        }
        .is_pair_injective()
    );
    assert!(
        !StreamMapOp::KeyAffine {
            slope: 0,
            offset: 1
        }
        .is_pair_injective()
    );
    assert!(StreamMapOp::TagValue(9).is_pair_injective());
    assert!(!StreamMapOp::CheckedDivConst(2).is_pair_injective());
    assert!(!StreamMapOp::KeyMod { modulus: 4 }.is_pair_injective());
    assert!(!StreamMapOp::ExternalPort { port_id: 1 }.is_pair_injective());
}

#[test]
fn alpha_invariant_arrangement_keys_and_all_stage_hashing() {
    let wit = StreamInjectivityWitness {
        catalog_entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Injective,
        grade: ZirProofGrade::Proved,
        requires_collision_atom: false,
        cert_digest: non_zero_digest("wit-hash"),
    };

    // Build a plan containing two structurally α-equivalent pipelines at different stage IDs
    // PLUS every single StreamStageKind, OrderTag, StreamEffect, KeyExtractorOp, StreamMapOp,
    // StreamPredOp, and StreamFoldOp variant to exercise all canonical hashing paths.
    let mut stages = vec![
        stage(
            0,
            StreamStageKind::Source {
                source_id: 1,
                initially_distinct: true,
            },
        ),
        stage(
            1,
            StreamStageKind::Map {
                input: StreamStageId(0),
                op: StreamMapOp::AddConst(7),
                invertibility: ZirEdgeInvertibility::Bijective,
                witness: Some(wit),
            },
        ),
        stage(
            2,
            StreamStageKind::Arrangement {
                input: StreamStageId(1),
                key_extractor: KeyExtractorOp::AffineKey {
                    slope: 2,
                    offset: 1,
                },
                order: OrderTag::Lex,
                scope: WaveScopeDepth(0),
            },
        ),
        // Duplicate α-equivalent upstream pipeline with different stage indices (3 -> 4 -> 5)!
        stage(
            3,
            StreamStageKind::Source {
                source_id: 1,
                initially_distinct: true,
            },
        ),
        stage(
            4,
            StreamStageKind::Map {
                input: StreamStageId(3),
                op: StreamMapOp::AddConst(7),
                invertibility: ZirEdgeInvertibility::Bijective,
                witness: Some(wit),
            },
        ),
        stage(
            5,
            StreamStageKind::Arrangement {
                input: StreamStageId(4),
                key_extractor: KeyExtractorOp::AffineKey {
                    slope: 2,
                    offset: 1,
                },
                order: OrderTag::Lex,
                scope: WaveScopeDepth(0),
            },
        ),
    ];

    // Add distinct OrderTag / WaveScopeDepth / KeyExtractorOp / region arrangements and remaining stages.
    let mut wave_arr = stage(
        6,
        StreamStageKind::Arrangement {
            input: StreamStageId(1),
            key_extractor: KeyExtractorOp::AffineKey {
                slope: 2,
                offset: 1,
            },
            order: OrderTag::Wave,
            scope: WaveScopeDepth(0),
        },
    );
    wave_arr.order = OrderTag::Wave;
    stages.push(wave_arr);

    let mut enter_scope = stage(
        7,
        StreamStageKind::EnterScope {
            input: StreamStageId(1),
            inner_scope: 1,
        },
    );
    enter_scope.scope = WaveScopeDepth(1);
    stages.push(enter_scope);

    let mut custom_arr = stage(
        8,
        StreamStageKind::Arrangement {
            input: StreamStageId(1),
            key_extractor: KeyExtractorOp::CustomKey {
                op_hash: non_zero_digest("custom-k"),
            },
            order: OrderTag::CustomComparator(99),
            scope: WaveScopeDepth(0),
        },
    );
    custom_arr.order = OrderTag::CustomComparator(99);
    stages.push(custom_arr);

    let mut arrival_arr = stage(
        9,
        StreamStageKind::Arrangement {
            input: StreamStageId(1),
            key_extractor: KeyExtractorOp::ModBucket { modulus: 8 },
            order: OrderTag::Arrival,
            scope: WaveScopeDepth(0),
        },
    );
    arrival_arr.order = OrderTag::Arrival;
    stages.push(arrival_arr);

    stages.push(stage(
        10,
        StreamStageKind::Arrangement {
            input: StreamStageId(1),
            key_extractor: KeyExtractorOp::ValueAsKey,
            order: OrderTag::Lex,
            scope: WaveScopeDepth(0),
        },
    ));
    stages.push(stage(
        11,
        StreamStageKind::Where {
            input: StreamStageId(1),
            pred: StreamPredOp::ValueModEq { modulus: 3, rem: 1 },
        },
    ));
    stages.push(stage(
        12,
        StreamStageKind::FlatMap {
            input: StreamStageId(11),
            fanout_bound: Some(3),
            op: StreamMapOp::MulConst(2),
        },
    ));
    stages.push(stage(
        13,
        StreamStageKind::FlatMap {
            input: StreamStageId(11),
            fanout_bound: None,
            op: StreamMapOp::KeyMod { modulus: 5 },
        },
    ));
    stages.push(stage(
        14,
        StreamStageKind::Distinct {
            input: StreamStageId(12),
        },
    ));
    stages.push(stage(
        15,
        StreamStageKind::Delay {
            input: StreamStageId(14),
            depth: 2,
        },
    ));
    stages.push(stage(
        16,
        StreamStageKind::Integrate {
            input: StreamStageId(15),
        },
    ));
    stages.push(stage(
        17,
        StreamStageKind::Differentiate {
            input: StreamStageId(16),
        },
    ));
    stages.push(stage(
        18,
        StreamStageKind::StreamJoin {
            left: StreamStageId(17),
            right: StreamStageId(2),
            one_sided_left_ephemeral: true,
        },
    ));
    stages.push(stage(
        19,
        StreamStageKind::StreamSemijoin {
            left: StreamStageId(18),
            right: StreamStageId(2),
            one_sided_left_ephemeral: true,
        },
    ));
    stages.push(stage(
        20,
        StreamStageKind::TumblingWindow {
            input: StreamStageId(19),
            width: 10,
            allowed_lateness: 2,
        },
    ));
    stages.push(stage(
        21,
        StreamStageKind::Fold {
            input: StreamStageId(20),
            op: StreamFoldOp::SumWeighted,
        },
    ));
    stages.push(StreamStage {
        id: StreamStageId(22),
        region_id: 0,
        scope: WaveScopeDepth(0),
        order: OrderTag::Lex,
        effect: StreamEffect::MayFailPure { failure_tag: 7 },
        kind: StreamStageKind::FusedPushPull {
            input: StreamStageId(0),
            steps: vec![
                FusedChainStep::Map {
                    op: StreamMapOp::CheckedDivConst(2),
                    effect: StreamEffect::MayFailPure { failure_tag: 7 },
                },
                FusedChainStep::Where {
                    pred: StreamPredOp::KeyGe(0),
                    effect: StreamEffect::Pure,
                },
                FusedChainStep::Where {
                    pred: StreamPredOp::KeyLt(100),
                    effect: StreamEffect::Pure,
                },
                FusedChainStep::Where {
                    pred: StreamPredOp::ValueGt(0),
                    effect: StreamEffect::Pure,
                },
                FusedChainStep::Where {
                    pred: StreamPredOp::ValueLt(50),
                    effect: StreamEffect::Pure,
                },
                FusedChainStep::Where {
                    pred: StreamPredOp::AlwaysTrue,
                    effect: StreamEffect::Pure,
                },
                FusedChainStep::Map {
                    op: StreamMapOp::Identity,
                    effect: StreamEffect::Pure,
                },
                FusedChainStep::Map {
                    op: StreamMapOp::TagValue(11),
                    effect: StreamEffect::Pure,
                },
                FusedChainStep::Map {
                    op: StreamMapOp::KeyAffine {
                        slope: 1,
                        offset: 0,
                    },
                    effect: StreamEffect::Pure,
                },
            ],
            terminal_fold: Some(FusedTerminalFold {
                op: StreamFoldOp::CountWeighted,
                effect: StreamEffect::Pure,
            }),
        },
    });
    stages.push(StreamStage {
        id: StreamStageId(23),
        region_id: 0,
        scope: WaveScopeDepth(0),
        order: OrderTag::Lex,
        effect: StreamEffect::Impure { port_id: 4 },
        kind: StreamStageKind::Map {
            input: StreamStageId(0),
            op: StreamMapOp::ExternalPort { port_id: 4 },
            invertibility: ZirEdgeInvertibility::Backlinked,
            witness: None,
        },
    });
    stages.push(stage(
        24,
        StreamStageKind::FusedPushPull {
            input: StreamStageId(0),
            steps: vec![FusedChainStep::Map {
                op: StreamMapOp::AddConst(1),
                effect: StreamEffect::Pure,
            }],
            terminal_fold: None,
        },
    ));
    stages.push(stage(
        25,
        StreamStageKind::Fold {
            input: StreamStageId(0),
            op: StreamFoldOp::MinValue,
        },
    ));
    stages.push(stage(
        26,
        StreamStageKind::Fold {
            input: StreamStageId(0),
            op: StreamFoldOp::MaxValue,
        },
    ));

    let k_aff = KeyExtractorOp::AffineKey {
        slope: 2,
        offset: 1,
    };
    let mut scope_arr = stage(
        27,
        StreamStageKind::Arrangement {
            input: StreamStageId(7),
            key_extractor: k_aff,
            order: OrderTag::Lex,
            scope: WaveScopeDepth(1),
        },
    );
    scope_arr.scope = WaveScopeDepth(1);
    stages.push(scope_arr);

    let plan = StreamPlan {
        stages,
        outputs: vec![
            StreamStageId(21),
            StreamStageId(22),
            StreamStageId(24),
            StreamStageId(25),
            StreamStageId(26),
        ],
    };
    assert_eq!(validate_stream_plan(&plan), Ok(()));

    let alpha = compute_stage_alpha_digests(&plan);
    assert_eq!(alpha[0], alpha[3]);
    assert_eq!(alpha[1], alpha[4]);
    let k2 = compute_arrangement_key(
        0,
        WaveScopeDepth(0),
        OrderTag::Lex,
        StreamEffect::Pure,
        k_aff,
        alpha[1],
    );
    let k5 = compute_arrangement_key(
        0,
        WaveScopeDepth(0),
        OrderTag::Lex,
        StreamEffect::Pure,
        k_aff,
        alpha[4],
    );
    assert_eq!(k2, k5);
    let k_wave = compute_arrangement_key(
        0,
        WaveScopeDepth(0),
        OrderTag::Wave,
        StreamEffect::Pure,
        k_aff,
        alpha[1],
    );
    let k_scope = compute_arrangement_key(
        0,
        WaveScopeDepth(1),
        OrderTag::Lex,
        StreamEffect::Pure,
        k_aff,
        alpha[1],
    );
    let k_reg = compute_arrangement_key(
        1,
        WaveScopeDepth(0),
        OrderTag::Lex,
        StreamEffect::Pure,
        KeyExtractorOp::AffineKey {
            slope: 2,
            offset: 1,
        },
        alpha[1],
    );
    let k_id = compute_arrangement_key(
        0,
        WaveScopeDepth(0),
        OrderTag::Lex,
        StreamEffect::Pure,
        KeyExtractorOp::IdentityKey,
        alpha[1],
    );
    let k_eff = compute_arrangement_key(
        0,
        WaveScopeDepth(0),
        OrderTag::Lex,
        StreamEffect::MayFailPure { failure_tag: 10 },
        KeyExtractorOp::AffineKey {
            slope: 2,
            offset: 1,
        },
        alpha[1],
    );
    assert_ne!(k2, k_wave);
    assert_ne!(k2, k_scope);
    assert_ne!(k2, k_reg);
    assert_ne!(k2, k_id);
    assert_ne!(k2, k_eff);

    let d_plan = compute_stream_plan_digest(&plan);
    assert_ne!(d_plan, Digest::ZERO);

    // Exercise stage_inputs, remap_stage_inputs, stage_use_counts.
    let uses = stage_use_counts(&plan);
    assert_eq!(uses[2], 2); // referenced by StreamJoin(18) and StreamSemijoin(19)
    assert_eq!(stage_inputs(&plan.stages[0].kind), [None, None]);
    assert_eq!(
        stage_inputs(&plan.stages[18].kind),
        [Some(StreamStageId(17)), Some(StreamStageId(2))]
    );
    let mut join_kind = plan.stages[18].kind.clone();
    let mut remap: Vec<StreamStageId> = (0..plan.stages.len() as u32).map(StreamStageId).collect();
    remap[2] = StreamStageId(5);
    remap_stage_inputs(&mut join_kind, &remap);
    assert_eq!(
        stage_inputs(&join_kind),
        [Some(StreamStageId(17)), Some(StreamStageId(5))]
    );
    let mut src_kind = plan.stages[0].kind.clone();
    remap_stage_inputs(&mut src_kind, &remap);
    assert_eq!(src_kind, plan.stages[0].kind);
    let mut map_kind = plan.stages[1].kind.clone();
    remap_stage_inputs(&mut map_kind, &remap);
    assert_eq!(stage_inputs(&map_kind), [Some(StreamStageId(0)), None]);
}

#[test]
fn validate_stream_plan_rejects_every_structural_and_effect_violation() {
    let base_src = stage(
        0,
        StreamStageKind::Source {
            source_id: 0,
            initially_distinct: true,
        },
    );

    // 1. StageIdMismatch
    let bad_id = StreamPlan {
        stages: vec![stage(
            5,
            StreamStageKind::Source {
                source_id: 0,
                initially_distinct: true,
            },
        )],
        outputs: vec![],
    };
    assert_eq!(
        validate_stream_plan(&bad_id),
        Err(StreamIrError::StageIdMismatch { index: 0, found: 5 })
    );

    // 2. Non-topological / self input
    let bad_inp = StreamPlan {
        stages: vec![
            base_src.clone(),
            stage(
                1,
                StreamStageKind::Distinct {
                    input: StreamStageId(1),
                },
            ),
        ],
        outputs: vec![],
    };
    assert_eq!(
        validate_stream_plan(&bad_inp),
        Err(StreamIrError::InvalidStageInput { stage: 1, input: 1 })
    );

    // 3. Invalid output
    let bad_out = StreamPlan {
        stages: vec![base_src.clone()],
        outputs: vec![StreamStageId(9)],
    };
    assert_eq!(
        validate_stream_plan(&bad_out),
        Err(StreamIrError::InvalidOutput { stage: 9 })
    );

    // 4. Delay depth == 0
    let bad_delay = StreamPlan {
        stages: vec![
            base_src.clone(),
            stage(
                1,
                StreamStageKind::Delay {
                    input: StreamStageId(0),
                    depth: 0,
                },
            ),
        ],
        outputs: vec![],
    };
    assert!(matches!(
        validate_stream_plan(&bad_delay),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));

    // 5. Arrangement order/scope mismatch & ModBucket <= 0
    let bad_arr_order = StreamPlan {
        stages: vec![
            base_src.clone(),
            stage(
                1,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Wave,
                    scope: WaveScopeDepth(0),
                },
            ),
        ],
        outputs: vec![],
    };
    assert!(matches!(
        validate_stream_plan(&bad_arr_order),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));

    let bad_arr_mod = StreamPlan {
        stages: vec![
            base_src.clone(),
            stage(
                1,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::ModBucket { modulus: 0 },
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
        ],
        outputs: vec![],
    };
    assert!(matches!(
        validate_stream_plan(&bad_arr_mod),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));

    // 6. One-sided join with non-Arrangement right
    let bad_onesided = StreamPlan {
        stages: vec![
            base_src.clone(),
            stage(
                1,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(0),
                    right: StreamStageId(0),
                    one_sided_left_ephemeral: true,
                },
            ),
        ],
        outputs: vec![],
    };
    assert!(matches!(
        validate_stream_plan(&bad_onesided),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));

    // 7. TumblingWindow invalid width/lateness
    for (w, l) in [(0, 0), (5, -1)] {
        let bad_win = StreamPlan {
            stages: vec![
                base_src.clone(),
                stage(
                    1,
                    StreamStageKind::TumblingWindow {
                        input: StreamStageId(0),
                        width: w,
                        allowed_lateness: l,
                    },
                ),
            ],
            outputs: vec![],
        };
        assert!(matches!(
            validate_stream_plan(&bad_win),
            Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
        ));
    }

    // 8. KeyMod <= 0 & ExternalPort without Impure
    let bad_keymod = StreamPlan {
        stages: vec![
            base_src.clone(),
            stage(
                1,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::KeyMod { modulus: 0 },
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            ),
        ],
        outputs: vec![],
    };
    assert!(matches!(
        validate_stream_plan(&bad_keymod),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));

    let bad_port = StreamPlan {
        stages: vec![
            base_src.clone(),
            stage(
                1,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::ExternalPort { port_id: 2 },
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            ),
        ],
        outputs: vec![],
    };
    assert!(matches!(
        validate_stream_plan(&bad_port),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));

    // 9. FusedPushPull violations: empty, impure stage, impure step, dual MayFailPure,
    //    impure terminal fold, dual MayFailPure with terminal fold, mismatched stage effect.
    let bad_fused_cases = vec![
        StreamStage {
            id: StreamStageId(1),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind: StreamStageKind::FusedPushPull {
                input: StreamStageId(0),
                steps: vec![],
                terminal_fold: None,
            },
        },
        StreamStage {
            id: StreamStageId(1),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::Impure { port_id: 1 },
            kind: StreamStageKind::FusedPushPull {
                input: StreamStageId(0),
                steps: vec![FusedChainStep::Map {
                    op: StreamMapOp::Identity,
                    effect: StreamEffect::Pure,
                }],
                terminal_fold: None,
            },
        },
        StreamStage {
            id: StreamStageId(1),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind: StreamStageKind::FusedPushPull {
                input: StreamStageId(0),
                steps: vec![FusedChainStep::Map {
                    op: StreamMapOp::ExternalPort { port_id: 1 },
                    effect: StreamEffect::Impure { port_id: 1 },
                }],
                terminal_fold: None,
            },
        },
        StreamStage {
            id: StreamStageId(1),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::MayFailPure { failure_tag: 1 },
            kind: StreamStageKind::FusedPushPull {
                input: StreamStageId(0),
                steps: vec![
                    FusedChainStep::Map {
                        op: StreamMapOp::CheckedDivConst(2),
                        effect: StreamEffect::MayFailPure { failure_tag: 1 },
                    },
                    FusedChainStep::Where {
                        pred: StreamPredOp::ValueModEq { modulus: 2, rem: 0 },
                        effect: StreamEffect::MayFailPure { failure_tag: 2 },
                    },
                ],
                terminal_fold: None,
            },
        },
        StreamStage {
            id: StreamStageId(1),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind: StreamStageKind::FusedPushPull {
                input: StreamStageId(0),
                steps: vec![FusedChainStep::Map {
                    op: StreamMapOp::AddConst(1),
                    effect: StreamEffect::Pure,
                }],
                terminal_fold: Some(FusedTerminalFold {
                    op: StreamFoldOp::SumWeighted,
                    effect: StreamEffect::Impure { port_id: 3 },
                }),
            },
        },
        StreamStage {
            id: StreamStageId(1),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::MayFailPure { failure_tag: 1 },
            kind: StreamStageKind::FusedPushPull {
                input: StreamStageId(0),
                steps: vec![FusedChainStep::Map {
                    op: StreamMapOp::CheckedDivConst(2),
                    effect: StreamEffect::MayFailPure { failure_tag: 1 },
                }],
                terminal_fold: Some(FusedTerminalFold {
                    op: StreamFoldOp::SumWeighted,
                    effect: StreamEffect::MayFailPure { failure_tag: 2 },
                }),
            },
        },
        StreamStage {
            id: StreamStageId(1),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind: StreamStageKind::FusedPushPull {
                input: StreamStageId(0),
                steps: vec![FusedChainStep::Map {
                    op: StreamMapOp::CheckedDivConst(2),
                    effect: StreamEffect::MayFailPure { failure_tag: 1 },
                }],
                terminal_fold: None,
            },
        },
    ];
    for bad_stage in bad_fused_cases {
        let p = StreamPlan {
            stages: vec![base_src.clone(), bad_stage],
            outputs: vec![],
        };
        assert!(matches!(
            validate_stream_plan(&p),
            Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
        ));
    }

    // Exercise remaining ZirProofGrade hashing variants (`Axiom`, `Bounded`, `Obligated`, `Assumed`, `Unknown`).
    for (i, grade) in [
        ZirProofGrade::Axiom,
        ZirProofGrade::Bounded,
        ZirProofGrade::Obligated,
        ZirProofGrade::Assumed,
        ZirProofGrade::Unknown,
    ]
    .into_iter()
    .enumerate()
    {
        let p = StreamPlan {
            stages: vec![
                base_src.clone(),
                stage(
                    1,
                    StreamStageKind::Map {
                        input: StreamStageId(0),
                        op: StreamMapOp::AddConst(i as i64),
                        invertibility: ZirEdgeInvertibility::FinitelyInvertible,
                        witness: Some(StreamInjectivityWitness {
                            catalog_entry: ZirCatalogEntry::Identity,
                            invertibility: ZirEdgeInvertibility::FinitelyInvertible,
                            grade,
                            requires_collision_atom: false,
                            cert_digest: non_zero_digest("g"),
                        }),
                    },
                ),
            ],
            outputs: vec![StreamStageId(1)],
        };
        assert_eq!(validate_stream_plan(&p), Ok(()));
        assert_ne!(compute_stream_plan_digest(&p), Digest::ZERO);
    }
}
