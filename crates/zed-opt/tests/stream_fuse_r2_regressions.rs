//! Round-2 `#1077` soundness & multi-wave parity regression tests for
//! `zed-opt::stream_fuse` (`R5-02a/stream-fuse`):
//! 1. `ShareArrangement` CSE effect sensitivity (`MayFailPure` differing tags & `Impure`),
//! 2. `ElideDistinct` pair-injectivity (`MulConst(0)`, `CheckedDivConst(2)`) & `Impure` `Distinct`,
//! 3. `PushPullFuse` non-pair-injective Z-set cancellation barrier & exact 256-bit `FoldAcc`
//!    invariance across `KeyAffine(-1, 0)` re-sorting,
//! 4. `OneSidedJoin` `Impure`/cross-region/cross-order/stateful-wrapped left arrangement refusal,
//! 5. 3-wave `StreamSemijoin` non-preservation of multi-wave `Distinct`,
//! 6. `Pure` checked-arithmetic ops vs non-default `MayFailPure` failure-atom ordering barrier.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::{Domain, Hasher};
use zed_opt::{
    DEFAULT_OVERFLOW_ATOM, StreamEvalOutcome, StreamFuseConfig, StreamRow, StreamValue,
    optimize_stream_plan, verify_stream_fuse_parity,
};
use zed_verify::{Grade, verify_stream_fuse_cert};
use zed_zir::{
    KeyExtractorOp, OrderTag, StreamEffect, StreamFoldOp, StreamInjectivityWitness, StreamMapOp,
    StreamPlan, StreamPredOp, StreamStage, StreamStageId, StreamStageKind, WaveScopeDepth,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirProofGrade,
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

fn st_full(
    id: u32,
    region_id: u32,
    order: OrderTag,
    effect: StreamEffect,
    kind: StreamStageKind,
) -> StreamStage {
    StreamStage {
        id: StreamStageId(id),
        region_id,
        scope: WaveScopeDepth(0),
        order,
        effect,
        kind,
    }
}

fn wave_map(entries: &[(u32, Vec<StreamRow>)]) -> BTreeMap<u32, Vec<StreamRow>> {
    entries.iter().cloned().collect()
}

fn proved_wit(tag: &str) -> StreamInjectivityWitness {
    StreamInjectivityWitness {
        catalog_entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        grade: ZirProofGrade::Proved,
        requires_collision_atom: false,
        cert_digest: Hasher::hash_str(Domain::Cert, tag),
    }
}

#[test]
fn r2_defect1_share_arrangement_respects_may_fail_tags_and_impure() {
    let plan = StreamPlan {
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
            // Same MayFailPure tag DOES share!
            st_full(
                3,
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
            // Two identical Impure arrangements MUST NOT share!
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
            st_full(
                5,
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
            StreamStageId(5),
        ],
    };

    let res = optimize_stream_plan(&plan, &StreamFuseConfig::all()).expect("opt");
    assert_eq!(res.stats.arrangements_shared, 1); // ONLY stage 3 -> 1!
    let rep = verify_stream_fuse_cert(&plan, &res.optimized, &res.cert).expect("cert");
    assert_eq!(rep.grade, Grade::Proved);

    let waves = vec![wave_map(&[(0, vec![StreamRow::new(i64::MAX, 1, 1)])])];
    let par = verify_stream_fuse_parity(&plan, &res.optimized, &waves).expect("parity");
    assert_eq!(par.final_outputs[0], StreamEvalOutcome::FailureAtom(100));
    assert_eq!(par.final_outputs[1], StreamEvalOutcome::FailureAtom(200));
    assert_eq!(par.final_outputs[2], StreamEvalOutcome::FailureAtom(100));
}

#[test]
fn r2_defect2_and_5_elide_distinct_requires_pair_injective_and_rejects_semijoin_and_impure() {
    let wit = proved_wit("r2-distinct");
    let plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            // Non-pair-injective MulConst(0) MUST NOT allow Distinct elision!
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
            // Non-pair-injective CheckedDivConst(2) MUST NOT allow Distinct elision!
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
            // Impure Distinct MUST NOT be elided!
            st_full(
                5,
                0,
                OrderTag::Lex,
                StreamEffect::Impure { port_id: 9 },
                StreamStageKind::Distinct {
                    input: StreamStageId(0),
                },
            ),
            // StreamSemijoin does NOT preserve multi-wave Distinct!
            st(
                6,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            st(
                7,
                StreamStageKind::Arrangement {
                    input: StreamStageId(6),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                8,
                StreamStageKind::StreamSemijoin {
                    left: StreamStageId(0),
                    right: StreamStageId(7),
                    one_sided_left_ephemeral: false,
                },
            ),
            st(
                9,
                StreamStageKind::Distinct {
                    input: StreamStageId(8),
                },
            ),
        ],
        outputs: vec![
            StreamStageId(2),
            StreamStageId(4),
            StreamStageId(5),
            StreamStageId(9),
        ],
    };

    let res = optimize_stream_plan(&plan, &StreamFuseConfig::all()).expect("opt");
    assert_eq!(res.stats.distincts_elided, 0);

    // Counterexample wave for MulConst(0) & CheckedDivConst(2): [(1, 2, +1), (1, 3, +1)].
    let w_pair = vec![wave_map(&[(
        0,
        vec![StreamRow::new(1, 2, 1), StreamRow::new(1, 3, 1)],
    )])];
    let p_pair = verify_stream_fuse_parity(&plan, &res.optimized, &w_pair).expect("pair parity");
    assert_eq!(
        p_pair.final_outputs[0],
        StreamEvalOutcome::Value(StreamValue::Batch(vec![StreamRow::new(1, 0, 1)]))
    );
    assert_eq!(
        p_pair.final_outputs[1],
        StreamEvalOutcome::Value(StreamValue::Batch(vec![StreamRow::new(1, 1, 1)]))
    );

    // 3-wave StreamSemijoin counterexample:
    // W0: left=(1,10,+1), right=(1,0,+1) -> emits (1,10,+1)
    // W1: left=(1,10,-1), right=[] -> semijoin drops retraction!
    // W2: left=(1,10,+1), right=(1,0,+1) -> Distinct keeps [] while elided would emit (1,10,+1)!
    let w_semi = vec![
        wave_map(&[
            (0, vec![StreamRow::new(1, 10, 1)]),
            (1, vec![StreamRow::new(1, 0, 1)]),
        ]),
        wave_map(&[(0, vec![StreamRow::new(1, 10, -1)]), (1, vec![])]),
        wave_map(&[
            (0, vec![StreamRow::new(1, 10, 1)]),
            (1, vec![StreamRow::new(1, 0, 1)]),
        ]),
    ];
    let p_semi = verify_stream_fuse_parity(&plan, &res.optimized, &w_semi).expect("semi parity");
    assert_eq!(
        p_semi.final_outputs[3],
        StreamEvalOutcome::Value(StreamValue::Batch(vec![]))
    );
}

#[test]
fn r2_defect3_and_6_push_pull_cancellation_exact_fold_and_pure_mayfail_ordering() {
    // 3A: KeyMod(1) before CheckedDivConst(0) or AddConst(1) or Where(ValueGt(0)) MUST NOT fuse!
    let cancel_plan = StreamPlan {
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
            st_full(
                2,
                0,
                OrderTag::Lex,
                StreamEffect::MayFailPure { failure_tag: 42 },
                StreamStageKind::Map {
                    input: StreamStageId(1),
                    op: StreamMapOp::CheckedDivConst(0),
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            ),
            st(
                3,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::KeyMod { modulus: 1 },
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            ),
            st(
                4,
                StreamStageKind::Map {
                    input: StreamStageId(3),
                    op: StreamMapOp::AddConst(1),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st(
                5,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::KeyMod { modulus: 1 },
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            ),
            st(
                6,
                StreamStageKind::Where {
                    input: StreamStageId(5),
                    pred: StreamPredOp::ValueGt(0),
                },
            ),
        ],
        outputs: vec![StreamStageId(2), StreamStageId(4), StreamStageId(6)],
    };
    let res_c = optimize_stream_plan(&cancel_plan, &StreamFuseConfig::all()).expect("cancel opt");
    assert_eq!(res_c.stats.chains_fused, 0);
    let w_cancel = vec![wave_map(&[(
        0,
        vec![
            StreamRow::new(1, i64::MAX, 1),
            StreamRow::new(2, i64::MAX, -1),
        ],
    )])];
    let p_c = verify_stream_fuse_parity(&cancel_plan, &res_c.optimized, &w_cancel).expect("p_c");
    assert_eq!(
        p_c.final_outputs[0],
        StreamEvalOutcome::Value(StreamValue::Batch(vec![]))
    );
    assert_eq!(
        p_c.final_outputs[1],
        StreamEvalOutcome::Value(StreamValue::Batch(vec![]))
    );

    // 3B: KeyAffine(-1, 0) -> Fold(SumWeighted) fuses cleanly AND exact 256-bit FoldAcc yields
    //     bit-exact Scalar(i64::MAX) despite order reversal on [(1,MAX,+1),(2,MAX,+1),(3,MAX,-1)]!
    let fold_plan = StreamPlan {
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
                    op: StreamMapOp::KeyAffine {
                        slope: -1,
                        offset: 0,
                    },
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st(
                2,
                StreamStageKind::Fold {
                    input: StreamStageId(1),
                    op: StreamFoldOp::SumWeighted,
                },
            ),
        ],
        outputs: vec![StreamStageId(2)],
    };
    let res_f = optimize_stream_plan(&fold_plan, &StreamFuseConfig::all()).expect("fold opt");
    assert_eq!(res_f.stats.chains_fused, 1);
    let w_fold = [
        wave_map(&[(
            0,
            vec![
                StreamRow::new(1, i64::MAX, 1),
                StreamRow::new(2, i64::MAX, 1),
                StreamRow::new(3, i64::MAX, -1),
            ],
        )]),
        // Negative exact sum cancellation across i64::MIN * i64::MIN (exceeds i128 without 256-bit!):
        wave_map(&[(
            0,
            vec![
                StreamRow::new(1, i64::MIN, i64::MIN),
                StreamRow::new(2, i64::MIN, i64::MIN),
                StreamRow::new(3, i64::MIN, i64::MAX),
                StreamRow::new(4, i64::MIN, i64::MAX),
                StreamRow::new(5, i64::MIN, 2),
            ],
        )]),
        // True >i128 negative overflow (`sum_hi == -1 && sum_lo < 2^127` / `sum_hi < -1`) fails cleanly!
        wave_map(&[(
            0,
            vec![
                StreamRow::new(1, i64::MIN, i64::MAX),
                StreamRow::new(2, i64::MIN, i64::MAX),
                StreamRow::new(3, i64::MIN, i64::MAX),
            ],
        )]),
    ];
    let p_f = verify_stream_fuse_parity(&fold_plan, &res_f.optimized, &w_fold[..1]).expect("pf1");
    assert_eq!(
        p_f.final_outputs[0],
        StreamEvalOutcome::Value(StreamValue::Scalar(i64::MAX))
    );
    let p_f2 = verify_stream_fuse_parity(&fold_plan, &res_f.optimized, &w_fold[1..2]).expect("pf2");
    assert_eq!(
        p_f2.final_outputs[0],
        StreamEvalOutcome::Value(StreamValue::Scalar(0))
    );
    let p_f3 = verify_stream_fuse_parity(&fold_plan, &res_f.optimized, &w_fold[2..3]).expect("pf3");
    assert_eq!(
        p_f3.final_outputs[0],
        StreamEvalOutcome::FailureAtom(DEFAULT_OVERFLOW_ATOM)
    );

    // 6: Pure AddConst(MAX) -> MayFailPure(77) CheckedDivConst(0) MUST NOT fuse (atom 1 vs 77)!
    let mix_plan = StreamPlan {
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
                    op: StreamMapOp::AddConst(i64::MAX),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st_full(
                2,
                0,
                OrderTag::Lex,
                StreamEffect::MayFailPure { failure_tag: 77 },
                StreamStageKind::Map {
                    input: StreamStageId(1),
                    op: StreamMapOp::CheckedDivConst(0),
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            ),
            // Reverse order: MayFailPure(77) AddConst(MAX) -> Pure MulConst(2) MUST NOT fuse!
            st_full(
                3,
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
                4,
                StreamStageKind::Map {
                    input: StreamStageId(3),
                    op: StreamMapOp::MulConst(2),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
        ],
        outputs: vec![StreamStageId(2), StreamStageId(4)],
    };
    let res_m = optimize_stream_plan(&mix_plan, &StreamFuseConfig::all()).expect("mix opt");
    assert_eq!(res_m.stats.chains_fused, 0);
    let w_mix = vec![wave_map(&[(
        0,
        vec![StreamRow::new(0, 0, 1), StreamRow::new(1, 1, 1)],
    )])];
    let p_m = verify_stream_fuse_parity(&mix_plan, &res_m.optimized, &w_mix).expect("mix par");
    assert_eq!(
        p_m.final_outputs[0],
        StreamEvalOutcome::FailureAtom(DEFAULT_OVERFLOW_ATOM)
    );
    assert_eq!(p_m.final_outputs[1], StreamEvalOutcome::FailureAtom(77));
}

#[test]
fn r2_defect4_one_sided_join_refuses_impure_cross_order_cross_region_and_stateful_left() {
    let plan = StreamPlan {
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
            // Case A: Impure left IdentityKey arrangement MUST NOT be dropped!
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
            // Case B: Cross-order left IdentityKey arrangement MUST NOT be dropped!
            st_full(
                4,
                0,
                OrderTag::Wave,
                StreamEffect::Pure,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Wave,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                5,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(4),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: false,
                },
            ),
            // Case C: Cross-region left IdentityKey arrangement MUST NOT be dropped!
            st_full(
                6,
                1,
                OrderTag::Lex,
                StreamEffect::Pure,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                7,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(6),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: false,
                },
            ),
            // Case D: Stateful Delay wrapped by IdentityKey arrangement MUST NOT become ephemeral!
            st(
                8,
                StreamStageKind::Delay {
                    input: StreamStageId(0),
                    depth: 1,
                },
            ),
            st(
                9,
                StreamStageKind::Arrangement {
                    input: StreamStageId(8),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                10,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(9),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: false,
                },
            ),
            // Case E: Cross-region direct ephemeral Source MUST NOT become one-sided!
            st_full(
                11,
                1,
                OrderTag::Lex,
                StreamEffect::Pure,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: true,
                },
            ),
            st(
                12,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(11),
                    right: StreamStageId(1),
                    one_sided_left_ephemeral: false,
                },
            ),
        ],
        outputs: vec![
            StreamStageId(3),
            StreamStageId(5),
            StreamStageId(7),
            StreamStageId(10),
            StreamStageId(12),
        ],
    };

    let res = optimize_stream_plan(&plan, &StreamFuseConfig::all()).expect("os opt");
    assert_eq!(res.stats.one_sided_joins_lowered, 0);
    let waves = vec![wave_map(&[
        (0, vec![StreamRow::new(1, 5, 1)]),
        (1, vec![StreamRow::new(1, 2, 1)]),
    ])];
    let _ = verify_stream_fuse_parity(&plan, &res.optimized, &waves).expect("os par");
}

#[test]
fn r5_u3_keymod_pure_after_may_fail_pure_preserves_consolidation_failure_atom() {
    // Reproducer for R5-O-B2:
    // Stage 1: Map(AddConst(1), MayFailPure { failure_tag: 77 })
    // Stage 2: Map(KeyMod { modulus: 1 }, Pure)
    // Colliding rows [(0, 5, i64::MAX), (1, 5, i64::MAX)] overflow Z-set consolidation
    // in Stage 2 and MUST emit FailureAtom(1) (DEFAULT_OVERFLOW_ATOM), NEVER FailureAtom(77)!
    let plan = StreamPlan {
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

    let res = optimize_stream_plan(&plan, &StreamFuseConfig::all()).expect("opt keymod");
    assert_eq!(
        res.stats.chains_fused, 0,
        "Pure KeyMod MUST NOT fuse with non-default MayFailPure stage"
    );
    let waves = vec![wave_map(&[(
        1,
        vec![
            StreamRow::new(0, 5, i64::MAX),
            StreamRow::new(1, 5, i64::MAX),
        ],
    )])];
    let parity = verify_stream_fuse_parity(&plan, &res.optimized, &waves).expect("parity keymod");
    assert_eq!(
        parity.final_outputs[0],
        StreamEvalOutcome::FailureAtom(DEFAULT_OVERFLOW_ATOM)
    );

    // Positive control: Pure Identity (infallible, pair-injective) -> MayFailPure(77) KeyMod
    // DOES fuse cleanly and attributes consolidation overflow to FailureAtom(77)!
    let ok_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            st(
                1,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::Identity,
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            st_full(
                2,
                0,
                OrderTag::Lex,
                StreamEffect::MayFailPure { failure_tag: 77 },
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
    let ok_res = optimize_stream_plan(&ok_plan, &StreamFuseConfig::all()).expect("opt ok keymod");
    assert_eq!(ok_res.stats.chains_fused, 1);
    let ok_parity =
        verify_stream_fuse_parity(&ok_plan, &ok_res.optimized, &waves).expect("ok parity");
    assert_eq!(
        ok_parity.final_outputs[0],
        StreamEvalOutcome::FailureAtom(77)
    );
}
