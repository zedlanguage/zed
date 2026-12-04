//! Exhaustive evaluator operator, stateful stage, and error-path tests for
//! `zed-opt::stream_fuse` (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::Digest;
use zed_opt::{
    DEFAULT_OVERFLOW_ATOM, StreamEvalError, StreamEvalOutcome, StreamFuseConfig,
    StreamPlanExecutor, StreamRow, canonicalize_rows, eval_fused_push_pull_fold_zero_alloc,
    optimize_stream_plan, verify_stream_fuse_parity,
};
use zed_verify::verify_stream_fuse_cert;
use zed_zir::{
    KeyExtractorOp, OrderTag, StreamEffect, StreamFoldOp, StreamMapOp, StreamPlan, StreamPredOp,
    StreamStage, StreamStageId, StreamStageKind, WaveScopeDepth, ZirEdgeInvertibility,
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

fn wave_map(entries: &[(u32, Vec<StreamRow>)]) -> BTreeMap<u32, Vec<StreamRow>> {
    entries.iter().cloned().collect()
}

#[test]
fn evaluator_covers_all_operators_stateful_stages_and_error_paths() {
    // Exercise FlatMap, Delay, Integrate, Differentiate, all PredOps, all FoldOps, all KeyExtractors,
    // failure propagation, ExpectedBatchInput, ParityMismatch, and overflow checks.
    let full_plan = StreamPlan {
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
                StreamStageKind::FlatMap {
                    input: StreamStageId(0),
                    fanout_bound: Some(2),
                    op: StreamMapOp::AddConst(1),
                },
            ),
            st(
                2,
                StreamStageKind::Delay {
                    input: StreamStageId(1),
                    depth: 1,
                },
            ),
            st(
                3,
                StreamStageKind::Integrate {
                    input: StreamStageId(2),
                },
            ),
            st(
                4,
                StreamStageKind::Differentiate {
                    input: StreamStageId(3),
                },
            ),
            st(
                5,
                StreamStageKind::Where {
                    input: StreamStageId(4),
                    pred: StreamPredOp::AlwaysTrue,
                },
            ),
            st(
                6,
                StreamStageKind::Where {
                    input: StreamStageId(5),
                    pred: StreamPredOp::ValueLt(100),
                },
            ),
            st(
                7,
                StreamStageKind::Where {
                    input: StreamStageId(6),
                    pred: StreamPredOp::KeyGe(0),
                },
            ),
            st(
                8,
                StreamStageKind::Where {
                    input: StreamStageId(7),
                    pred: StreamPredOp::KeyLt(50),
                },
            ),
            st(
                9,
                StreamStageKind::Fold {
                    input: StreamStageId(8),
                    op: StreamFoldOp::CountWeighted,
                },
            ),
            st(
                10,
                StreamStageKind::Fold {
                    input: StreamStageId(8),
                    op: StreamFoldOp::MinValue,
                },
            ),
            st(
                11,
                StreamStageKind::Fold {
                    input: StreamStageId(8),
                    op: StreamFoldOp::MaxValue,
                },
            ),
            st(
                12,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::ModBucket { modulus: 3 },
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                13,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::ValueAsKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st(
                14,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::CustomKey {
                        op_hash: Digest::ZERO,
                    },
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
        ],
        outputs: vec![
            StreamStageId(9),
            StreamStageId(10),
            StreamStageId(11),
            StreamStageId(12),
            StreamStageId(13),
            StreamStageId(14),
        ],
    };
    let mut cfg_no_self = StreamFuseConfig::all();
    cfg_no_self.self_verify_cert = false;
    let res = optimize_stream_plan(&full_plan, &cfg_no_self).expect("opt full");
    let _ = verify_stream_fuse_cert(&full_plan, &res.optimized, &res.cert).expect("verify");

    let waves = vec![
        wave_map(&[(
            0,
            vec![
                StreamRow::new(1, 10, 1),
                StreamRow::new(2, 20, 1),
                StreamRow::new(3, 5, 0), // zero weight ignored by canonicalize
            ],
        )]),
        wave_map(&[(0, vec![StreamRow::new(1, 10, -1), StreamRow::new(4, 15, 1)])]),
    ];
    let _ = verify_stream_fuse_parity(&full_plan, &res.optimized, &waves).expect("full parity");

    // ExpectedBatchInput error when a Map consumes a Fold scalar.
    let bad_scalar_plan = StreamPlan {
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
                StreamStageKind::Fold {
                    input: StreamStageId(0),
                    op: StreamFoldOp::CountWeighted,
                },
            ),
            st(
                2,
                StreamStageKind::Map {
                    input: StreamStageId(1),
                    op: StreamMapOp::Identity,
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
        ],
        outputs: vec![StreamStageId(2)],
    };
    let mut bad_exec = StreamPlanExecutor::new(bad_scalar_plan).expect("valid ir");
    assert_eq!(
        bad_exec.step_wave(&waves[0]),
        Err(StreamEvalError::ExpectedBatchInput { stage: 2 })
    );

    // ParityMismatch detection (both value mismatch and output-count mismatch).
    let p_a = StreamPlan {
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
                StreamStageKind::Fold {
                    input: StreamStageId(0),
                    op: StreamFoldOp::CountWeighted,
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    };
    let p_b = StreamPlan {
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
                StreamStageKind::Fold {
                    input: StreamStageId(0),
                    op: StreamFoldOp::SumWeighted,
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    };
    assert_eq!(
        verify_stream_fuse_parity(&p_a, &p_b, &waves),
        Err(StreamEvalError::ParityMismatch {
            wave: 0,
            output_index: 0
        })
    );
    let mut p_c = p_a.clone();
    p_c.outputs.push(StreamStageId(1));
    assert_eq!(
        verify_stream_fuse_parity(&p_a, &p_c, &waves),
        Err(StreamEvalError::ParityMismatch {
            wave: 0,
            output_index: 0
        })
    );

    // Overflow & division-by-zero failure atoms in canonicalize_rows, zero-alloc fold, and stages.
    assert_eq!(
        canonicalize_rows(
            &[StreamRow::new(1, 1, i64::MAX), StreamRow::new(1, 1, 1)],
            DEFAULT_OVERFLOW_ATOM
        ),
        Err(DEFAULT_OVERFLOW_ATOM)
    );
    assert_eq!(
        eval_fused_push_pull_fold_zero_alloc(
            &[StreamRow::new(1, 0, 0), StreamRow::new(1, 5, 1)],
            &[zed_zir::FusedChainStep::Map {
                op: StreamMapOp::CheckedDivConst(0),
                effect: StreamEffect::MayFailPure { failure_tag: 77 },
            }],
            zed_zir::FusedTerminalFold {
                op: StreamFoldOp::SumWeighted,
                effect: StreamEffect::Pure,
            },
        ),
        StreamEvalOutcome::FailureAtom(77)
    );
    assert_eq!(
        eval_fused_push_pull_fold_zero_alloc(
            &[StreamRow::new(1, 5, 1)],
            &[zed_zir::FusedChainStep::Where {
                pred: StreamPredOp::ValueModEq { modulus: 0, rem: 0 },
                effect: StreamEffect::MayFailPure { failure_tag: 88 },
            }],
            zed_zir::FusedTerminalFold {
                op: StreamFoldOp::SumWeighted,
                effect: StreamEffect::Pure,
            },
        ),
        StreamEvalOutcome::FailureAtom(88)
    );
    assert_eq!(
        eval_fused_push_pull_fold_zero_alloc(
            &[StreamRow::new(1, i64::MAX, 2)],
            &[],
            zed_zir::FusedTerminalFold {
                op: StreamFoldOp::SumWeighted,
                effect: StreamEffect::MayFailPure { failure_tag: 99 },
            },
        ),
        StreamEvalOutcome::FailureAtom(99)
    );

    // Downstream failure-atom propagation across all remaining stage kinds.
    let prop_plan = StreamPlan {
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
                effect: StreamEffect::MayFailPure { failure_tag: 44 },
                kind: StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::CheckedDivConst(0),
                    invertibility: ZirEdgeInvertibility::Injective,
                    witness: None,
                },
            },
            st(
                2,
                StreamStageKind::Distinct {
                    input: StreamStageId(1),
                },
            ),
            st(
                3,
                StreamStageKind::Delay {
                    input: StreamStageId(2),
                    depth: 1,
                },
            ),
            st(
                4,
                StreamStageKind::Integrate {
                    input: StreamStageId(3),
                },
            ),
            st(
                5,
                StreamStageKind::Differentiate {
                    input: StreamStageId(4),
                },
            ),
            st(
                6,
                StreamStageKind::TumblingWindow {
                    input: StreamStageId(5),
                    width: 5,
                    allowed_lateness: 0,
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
                StreamStageKind::StreamJoin {
                    left: StreamStageId(0),
                    right: StreamStageId(7),
                    one_sided_left_ephemeral: false,
                },
            ),
            st(
                9,
                StreamStageKind::Fold {
                    input: StreamStageId(8),
                    op: StreamFoldOp::SumWeighted,
                },
            ),
        ],
        outputs: vec![StreamStageId(9)],
    };
    let mut prop_exec = StreamPlanExecutor::new(prop_plan).expect("prop exec");
    let out = prop_exec.step_wave(&waves[0]).expect("prop step");
    assert_eq!(out[0], StreamEvalOutcome::FailureAtom(44));
}

#[test]
fn evaluator_overflows_failure_propagation_and_parity_error_paths() {
    let tag_eff = |tag: u32| StreamEffect::MayFailPure { failure_tag: tag };
    let st_eff = |id: u32, effect: StreamEffect, kind: StreamStageKind| StreamStage {
        id: StreamStageId(id),
        region_id: 0,
        scope: WaveScopeDepth(0),
        order: OrderTag::Lex,
        effect,
        kind,
    };

    // 1. Source canonicalize overflow propagates through EVERY stateless/stateful stage kind.
    let overflow_src_plan = StreamPlan {
        stages: vec![
            st_eff(
                0,
                tag_eff(88),
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: false,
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
            st(
                2,
                StreamStageKind::Where {
                    input: StreamStageId(1),
                    pred: StreamPredOp::AlwaysTrue,
                },
            ),
            st(
                3,
                StreamStageKind::FlatMap {
                    input: StreamStageId(2),
                    fanout_bound: Some(2),
                    op: StreamMapOp::Identity,
                },
            ),
            st(
                4,
                StreamStageKind::FusedPushPull {
                    input: StreamStageId(3),
                    steps: vec![zed_zir::FusedChainStep::Map {
                        op: StreamMapOp::AddConst(1),
                        effect: StreamEffect::Pure,
                    }],
                    terminal_fold: None,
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
                    left: StreamStageId(4),
                    right: StreamStageId(5),
                    one_sided_left_ephemeral: false,
                },
            ),
            st(
                7,
                StreamStageKind::StreamSemijoin {
                    left: StreamStageId(0),
                    right: StreamStageId(5),
                    one_sided_left_ephemeral: false,
                },
            ),
            st(
                8,
                StreamStageKind::Fold {
                    input: StreamStageId(6),
                    op: StreamFoldOp::CountWeighted,
                },
            ),
        ],
        outputs: vec![StreamStageId(7), StreamStageId(8)],
    };
    let mut exec_ov = StreamPlanExecutor::new(overflow_src_plan).expect("ov exec");
    let ov_wave = wave_map(&[(
        0,
        vec![StreamRow::new(1, 1, i64::MAX), StreamRow::new(1, 1, 1)],
    )]);
    let ov_out = exec_ov.step_wave(&ov_wave).expect("ov step");
    assert_eq!(
        ov_out,
        vec![
            StreamEvalOutcome::FailureAtom(88),
            StreamEvalOutcome::FailureAtom(88)
        ]
    );

    // 2. Operator-specific arithmetic overflows & predicate failures across eval_ops kernels.
    let ops_cases: Vec<(StreamStageKind, StreamEffect, Vec<StreamRow>, u32)> = vec![
        (
            StreamStageKind::Map {
                input: StreamStageId(0),
                op: StreamMapOp::MulConst(2),
                invertibility: ZirEdgeInvertibility::Bijective,
                witness: None,
            },
            tag_eff(101),
            vec![StreamRow::new(1, i64::MAX, 1)],
            101,
        ),
        (
            StreamStageKind::Map {
                input: StreamStageId(0),
                op: StreamMapOp::CheckedDivConst(-1),
                invertibility: ZirEdgeInvertibility::Backlinked,
                witness: None,
            },
            tag_eff(102),
            vec![StreamRow::new(1, i64::MIN, 1)],
            102,
        ),
        (
            StreamStageKind::Map {
                input: StreamStageId(0),
                op: StreamMapOp::KeyAffine {
                    slope: 2,
                    offset: 0,
                },
                invertibility: ZirEdgeInvertibility::Injective,
                witness: None,
            },
            tag_eff(103),
            vec![StreamRow::new(i64::MAX, 1, 1)],
            103,
        ),
        (
            StreamStageKind::Map {
                input: StreamStageId(0),
                op: StreamMapOp::ExternalPort { port_id: 1 },
                invertibility: ZirEdgeInvertibility::Backlinked,
                witness: None,
            },
            StreamEffect::Impure { port_id: 1 },
            vec![StreamRow::new(1, i64::MAX, 1)],
            DEFAULT_OVERFLOW_ATOM,
        ),
        (
            StreamStageKind::Map {
                input: StreamStageId(0),
                op: StreamMapOp::KeyMod { modulus: 1 },
                invertibility: ZirEdgeInvertibility::Backlinked,
                witness: None,
            },
            tag_eff(104),
            vec![StreamRow::new(1, 5, i64::MAX), StreamRow::new(2, 5, 1)],
            104,
        ),
        (
            StreamStageKind::Where {
                input: StreamStageId(0),
                pred: StreamPredOp::ValueModEq { modulus: 0, rem: 0 },
            },
            tag_eff(105),
            vec![StreamRow::new(1, 5, 1)],
            105,
        ),
        (
            StreamStageKind::FlatMap {
                input: StreamStageId(0),
                fanout_bound: Some(2),
                op: StreamMapOp::AddConst(1),
            },
            tag_eff(106),
            vec![StreamRow::new(1, i64::MAX, 1)],
            106,
        ),
        (
            StreamStageKind::FlatMap {
                input: StreamStageId(0),
                fanout_bound: Some(2),
                op: StreamMapOp::Identity,
            },
            tag_eff(107),
            vec![StreamRow::new(1, i64::MAX, 1)],
            107,
        ),
        (
            StreamStageKind::FlatMap {
                input: StreamStageId(0),
                fanout_bound: Some(2),
                op: StreamMapOp::KeyMod { modulus: 1 },
            },
            tag_eff(108),
            vec![StreamRow::new(1, 5, i64::MAX), StreamRow::new(2, 5, 1)],
            108,
        ),
        (
            StreamStageKind::FusedPushPull {
                input: StreamStageId(0),
                steps: vec![zed_zir::FusedChainStep::Map {
                    op: StreamMapOp::AddConst(1),
                    effect: tag_eff(109),
                }],
                terminal_fold: None,
            },
            tag_eff(109),
            vec![StreamRow::new(1, i64::MAX, 1)],
            109,
        ),
        (
            StreamStageKind::FusedPushPull {
                input: StreamStageId(0),
                steps: vec![zed_zir::FusedChainStep::Where {
                    pred: StreamPredOp::ValueModEq { modulus: 0, rem: 0 },
                    effect: tag_eff(110),
                }],
                terminal_fold: None,
            },
            tag_eff(110),
            vec![StreamRow::new(1, 5, 1)],
            110,
        ),
        (
            StreamStageKind::FusedPushPull {
                input: StreamStageId(0),
                steps: vec![zed_zir::FusedChainStep::Map {
                    op: StreamMapOp::KeyMod { modulus: 1 },
                    effect: tag_eff(111),
                }],
                terminal_fold: None,
            },
            tag_eff(111),
            vec![StreamRow::new(1, 5, i64::MAX), StreamRow::new(2, 5, 1)],
            111,
        ),
        (
            StreamStageKind::Arrangement {
                input: StreamStageId(0),
                key_extractor: KeyExtractorOp::AffineKey {
                    slope: 2,
                    offset: 0,
                },
                order: OrderTag::Lex,
                scope: WaveScopeDepth(0),
            },
            tag_eff(112),
            vec![StreamRow::new(i64::MAX, 1, 1)],
            112,
        ),
        (
            StreamStageKind::Arrangement {
                input: StreamStageId(0),
                key_extractor: KeyExtractorOp::ModBucket { modulus: 1 },
                order: OrderTag::Lex,
                scope: WaveScopeDepth(0),
            },
            tag_eff(113),
            vec![StreamRow::new(1, 5, i64::MAX), StreamRow::new(2, 5, 1)],
            113,
        ),
    ];
    for (kind, eff, rows, expected_atom) in ops_cases {
        let p = StreamPlan {
            stages: vec![
                st(
                    0,
                    StreamStageKind::Source {
                        source_id: 0,
                        initially_distinct: false,
                    },
                ),
                st_eff(1, eff, kind),
            ],
            outputs: vec![StreamStageId(1)],
        };
        let mut ex = StreamPlanExecutor::new(p).expect("op case exec");
        let res = ex.step_wave(&wave_map(&[(0, rows)])).expect("op case step");
        assert_eq!(res[0], StreamEvalOutcome::FailureAtom(expected_atom));
    }

    // 3. Stateful operator edge/overflow paths: Distinct overflow, Integrate cancellation + overflow,
    //    Differentiate prev subtraction + i64::MIN neg overflow + canonicalize overflow,
    //    TumblingWindow empty initial wave + closed-window canonicalize overflow,
    //    StreamJoin weight/value/canonicalize overflow + StreamSemijoin non-positive right match.
    let stateful_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: false,
                },
            ),
            st_eff(
                1,
                tag_eff(201),
                StreamStageKind::Distinct {
                    input: StreamStageId(0),
                },
            ),
            st_eff(
                2,
                tag_eff(202),
                StreamStageKind::Integrate {
                    input: StreamStageId(0),
                },
            ),
            st_eff(
                3,
                tag_eff(203),
                StreamStageKind::Differentiate {
                    input: StreamStageId(0),
                },
            ),
            st_eff(
                4,
                tag_eff(204),
                StreamStageKind::TumblingWindow {
                    input: StreamStageId(0),
                    width: 10,
                    allowed_lateness: 0,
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
    let mut sx = StreamPlanExecutor::new(stateful_plan).expect("stateful");
    // Empty first wave triggers TumblingWindow max_time==None early return.
    let empty_out = sx.step_wave(&wave_map(&[(0, vec![])])).expect("empty");
    assert_eq!(
        empty_out[3],
        StreamEvalOutcome::Value(zed_opt::StreamValue::Batch(vec![]))
    );
    // Insert +1 then cancel -1 in Integrate, while Differentiate exercises prev subtraction.
    let _ = sx
        .step_wave(&wave_map(&[(0, vec![StreamRow::new(1, 10, 1)])]))
        .expect("w1");
    let w2 = sx
        .step_wave(&wave_map(&[(0, vec![StreamRow::new(1, 10, -1)])]))
        .expect("w2");
    assert_eq!(
        w2[1],
        StreamEvalOutcome::Value(zed_opt::StreamValue::Batch(vec![]))
    );
    // Overflow Distinct, Integrate, and close a TumblingWindow whose bucket sums overflow.
    let _ = sx
        .step_wave(&wave_map(&[(0, vec![StreamRow::new(2, 20, i64::MAX)])]))
        .expect("w3");
    let w4 = sx
        .step_wave(&wave_map(&[(
            0,
            vec![StreamRow::new(2, 20, 1), StreamRow::new(25, 20, 1)],
        )]))
        .expect("w4");
    assert_eq!(w4[0], StreamEvalOutcome::FailureAtom(201));
    assert_eq!(w4[1], StreamEvalOutcome::FailureAtom(202));
    assert_eq!(w4[3], StreamEvalOutcome::FailureAtom(204));

    // Differentiate i64::MIN checked_neg overflow and canonicalize overflow.
    let diff_plan = StreamPlan {
        stages: vec![
            st(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: false,
                },
            ),
            st_eff(
                1,
                tag_eff(205),
                StreamStageKind::Differentiate {
                    input: StreamStageId(0),
                },
            ),
        ],
        outputs: vec![StreamStageId(1)],
    };
    let mut dx = StreamPlanExecutor::new(diff_plan.clone()).expect("dx");
    let _ = dx
        .step_wave(&wave_map(&[(0, vec![StreamRow::new(1, 1, i64::MIN)])]))
        .expect("d1");
    let d2 = dx.step_wave(&wave_map(&[(0, vec![])])).expect("d2");
    assert_eq!(d2[0], StreamEvalOutcome::FailureAtom(205));
    let mut dx2 = StreamPlanExecutor::new(diff_plan).expect("dx2");
    let _ = dx2
        .step_wave(&wave_map(&[(0, vec![StreamRow::new(1, 1, -1)])]))
        .expect("d3");
    let d4 = dx2
        .step_wave(&wave_map(&[(0, vec![StreamRow::new(1, 1, i64::MAX)])]))
        .expect("d4");
    assert_eq!(d4[0], StreamEvalOutcome::FailureAtom(205));

    // StreamJoin weight overflow, value overflow, canonicalize overflow, and StreamSemijoin w <= 0.
    let join_plan = StreamPlan {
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
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            st(
                2,
                StreamStageKind::Arrangement {
                    input: StreamStageId(1),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
                },
            ),
            st_eff(
                3,
                tag_eff(206),
                StreamStageKind::StreamJoin {
                    left: StreamStageId(0),
                    right: StreamStageId(2),
                    one_sided_left_ephemeral: true,
                },
            ),
            st(
                4,
                StreamStageKind::StreamSemijoin {
                    left: StreamStageId(0),
                    right: StreamStageId(2),
                    one_sided_left_ephemeral: true,
                },
            ),
        ],
        outputs: vec![StreamStageId(3), StreamStageId(4)],
    };
    let mut jx = StreamPlanExecutor::new(join_plan).expect("jx");
    let j_w = jx
        .step_wave(&wave_map(&[
            (0, vec![StreamRow::new(1, 1, i64::MAX)]),
            (1, vec![StreamRow::new(1, 1, 2)]),
        ]))
        .expect("jw");
    assert_eq!(j_w[0], StreamEvalOutcome::FailureAtom(206));
    let j_v = jx
        .step_wave(&wave_map(&[
            (0, vec![StreamRow::new(1, i64::MAX, 1)]),
            (1, vec![StreamRow::new(1, 1, 1)]),
        ]))
        .expect("jv");
    assert_eq!(j_v[0], StreamEvalOutcome::FailureAtom(206));
    let j_c = jx
        .step_wave(&wave_map(&[
            (0, vec![StreamRow::new(1, 5, 1), StreamRow::new(1, 6, 1)]),
            (
                1,
                vec![StreamRow::new(1, 1, i64::MAX), StreamRow::new(1, 0, 1)],
            ),
        ]))
        .expect("jc");
    assert_eq!(j_c[0], StreamEvalOutcome::FailureAtom(206));
    let j_semi = jx
        .step_wave(&wave_map(&[
            (0, vec![StreamRow::new(1, 5, 1)]),
            (1, vec![StreamRow::new(1, 1, -2)]),
        ]))
        .expect("jsemi");
    assert_eq!(
        j_semi[1],
        StreamEvalOutcome::Value(zed_opt::StreamValue::Batch(vec![]))
    );

    // 4. verify_stream_fuse_parity error paths (invalid before/after, step_wave errors).
    let valid_plan = StreamPlan {
        stages: vec![st(
            0,
            StreamStageKind::Source {
                source_id: 0,
                initially_distinct: true,
            },
        )],
        outputs: vec![StreamStageId(0)],
    };
    let bad_plan = StreamPlan {
        stages: vec![],
        outputs: vec![StreamStageId(0)],
    };
    let scalar_feed_plan = StreamPlan {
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
                StreamStageKind::Fold {
                    input: StreamStageId(0),
                    op: StreamFoldOp::CountWeighted,
                },
            ),
            st(
                2,
                StreamStageKind::Where {
                    input: StreamStageId(1),
                    pred: StreamPredOp::AlwaysTrue,
                },
            ),
        ],
        outputs: vec![StreamStageId(2)],
    };
    assert!(matches!(
        verify_stream_fuse_parity(&bad_plan, &valid_plan, &[]),
        Err(StreamEvalError::InvalidPlan(_))
    ));
    assert!(matches!(
        verify_stream_fuse_parity(&valid_plan, &bad_plan, &[]),
        Err(StreamEvalError::InvalidPlan(_))
    ));
    let one_wave = vec![wave_map(&[(0, vec![StreamRow::new(1, 1, 1)])])];
    assert!(matches!(
        verify_stream_fuse_parity(&scalar_feed_plan, &valid_plan, &one_wave),
        Err(StreamEvalError::ExpectedBatchInput { stage: 2 })
    ));
    assert!(matches!(
        verify_stream_fuse_parity(&valid_plan, &scalar_feed_plan, &one_wave),
        Err(StreamEvalError::ExpectedBatchInput { stage: 2 })
    ));
}
