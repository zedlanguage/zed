//! Optimizer, certificate, and wave-by-wave parity tests for scoped & cyclic
//! `StreamPlan` graphs (`EnterScope`, `LeaveScope`, `NestedFixFeedback`, cyclic
//! `Delay` feedback) in `zed-opt::stream_fuse` (`F-16`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_opt::{
    StreamEvalOutcome, StreamFuseConfig, StreamPlanExecutor, StreamRow, StreamValue,
    optimize_stream_plan, verify_stream_fuse_parity,
};
use zed_zir::{
    KeyExtractorOp, OrderTag, StreamEffect, StreamMapOp, StreamPlan, StreamPredOp, StreamStage,
    StreamStageId, StreamStageKind, WaveScopeDepth, ZirEdgeInvertibility,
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

#[test]
fn f16_opt_cyclic_delay_and_scoped_fix_parity() -> TestResult {
    // Cyclic Delay + duplicate Arrangement CSE + push-pull Map/Where fusion + EnterScope/LeaveScope/NestedFixFeedback.
    let plan = StreamPlan {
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
                    input: StreamStageId(9),
                    depth: 1,
                },
            ),
            mk(
                2,
                0,
                StreamStageKind::Arrangement {
                    input: StreamStageId(0),
                    key_extractor: KeyExtractorOp::IdentityKey,
                    order: OrderTag::Lex,
                    scope: WaveScopeDepth(0),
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
                StreamStageKind::Map {
                    input: StreamStageId(1),
                    op: StreamMapOp::AddConst(1),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            mk(
                5,
                0,
                StreamStageKind::Where {
                    input: StreamStageId(4),
                    pred: StreamPredOp::ValueGt(0),
                },
            ),
            mk(
                6,
                1,
                StreamStageKind::EnterScope {
                    input: StreamStageId(3),
                    inner_scope: 1,
                },
            ),
            mk(
                7,
                1,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(8),
                    step_inc: 1,
                },
            ),
            mk(
                8,
                1,
                StreamStageKind::Map {
                    input: StreamStageId(6),
                    op: StreamMapOp::AddConst(2),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            mk(
                9,
                0,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(8),
                },
            ),
            mk(
                10,
                0,
                StreamStageKind::StreamJoin {
                    left: StreamStageId(5),
                    right: StreamStageId(2),
                    one_sided_left_ephemeral: false,
                },
            ),
        ],
        outputs: vec![StreamStageId(10), StreamStageId(9), StreamStageId(7)],
    };

    let res = optimize_stream_plan(&plan, &StreamFuseConfig::all())?;
    assert_eq!(res.stats.arrangements_shared, 1);
    assert_eq!(res.stats.chains_fused, 1);

    let w0 = BTreeMap::from([(1u32, vec![StreamRow::new(10, 5, 1)])]);
    let w1 = BTreeMap::from([(1u32, vec![StreamRow::new(10, 7, 1)])]);
    let w2 = BTreeMap::from([(1u32, vec![StreamRow::new(10, 7, -1)])]);
    let report = verify_stream_fuse_parity(&plan, &res.optimized, &[w0.clone(), w1.clone(), w2])?;
    assert_eq!(report.waves_verified, 3);

    // Verify cyclic Delay emits empty on wave 0 and wave 0's LeaveScope output on wave 1.
    let mut exec = StreamPlanExecutor::new(res.optimized)?;
    let out0 = exec.step_wave(&w0)?;
    assert_eq!(
        out0[1],
        StreamEvalOutcome::Value(StreamValue::Batch(vec![StreamRow::new(10, 7, 1)]))
    );
    assert_eq!(
        out0[2],
        StreamEvalOutcome::Value(StreamValue::Batch(vec![]))
    );
    let out1 = exec.step_wave(&w1)?;
    assert_eq!(
        out1[2],
        StreamEvalOutcome::Value(StreamValue::Batch(vec![StreamRow::new(10, 7, 1)]))
    );
    Ok(())
}

#[test]
fn f16_r2_distinct_cycles_do_not_collide_under_arrangement_cse() -> TestResult {
    // Regression: Cycle A (+2) vs Cycle B (+99) must NEVER share arrangements!
    let plan = StreamPlan {
        stages: vec![
            mk(
                0,
                0,
                StreamStageKind::Source {
                    source_id: 1,
                    initially_distinct: false,
                },
            ),
            // Cycle A: Delay(s4) -> Map(+1) -> Map(+2) -> StreamJoin(s0, s3)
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
            // Cycle B: Delay(s9) -> Map(+1) -> Map(+99) -> StreamJoin(s0, s8)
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

    let res = optimize_stream_plan(&plan, &StreamFuseConfig::all())?;
    assert_eq!(res.stats.arrangements_shared, 0);

    let waves = vec![
        BTreeMap::from([(1u32, vec![StreamRow::new(1, 10, 1)])]),
        BTreeMap::from([(1u32, vec![StreamRow::new(1, 20, 1)])]),
        BTreeMap::from([(1u32, vec![StreamRow::new(1, 30, 1)])]),
    ];
    let rep = verify_stream_fuse_parity(&plan, &res.optimized, &waves)?;
    assert_eq!(rep.waves_verified, 3);
    Ok(())
}

#[test]
fn f16_r2_cyclic_delay_failure_atom_propagation_and_step_inc_depth() -> TestResult {
    // Back-edge yields FailureAtom(77) on wave 0 (CheckedDivConst(0)), while step_inc = 2.
    // Ring must preserve depth 2 (never shrink) and surface FailureAtom(77) on wave 2!
    let plan = StreamPlan {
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
                1,
                StreamStageKind::NestedFixFeedback {
                    input: StreamStageId(3),
                    step_inc: 2,
                },
            ),
            StreamStage {
                id: StreamStageId(3),
                region_id: 0,
                scope: WaveScopeDepth(1),
                order: OrderTag::Lex,
                effect: StreamEffect::MayFailPure { failure_tag: 77 },
                kind: StreamStageKind::Map {
                    input: StreamStageId(1),
                    op: StreamMapOp::CheckedDivConst(0),
                    invertibility: ZirEdgeInvertibility::Backlinked,
                    witness: None,
                },
            },
            mk(
                4,
                0,
                StreamStageKind::LeaveScope {
                    input: StreamStageId(2),
                },
            ),
        ],
        outputs: vec![StreamStageId(4)],
    };

    let mut exec = StreamPlanExecutor::new(plan)?;
    let fail_wave = BTreeMap::from([(1u32, vec![StreamRow::new(1, 10, 1)])]);
    let ok_wave = BTreeMap::from([(1u32, vec![])]);

    // Wave 0 & Wave 1 emit the 2 initial empty slots of step_inc=2.
    assert_eq!(
        exec.step_wave(&fail_wave)?[0],
        StreamEvalOutcome::Value(StreamValue::Batch(vec![]))
    );
    assert_eq!(
        exec.step_wave(&ok_wave)?[0],
        StreamEvalOutcome::Value(StreamValue::Batch(vec![]))
    );
    // Wave 2 MUST emit FailureAtom(77) queued from wave 0, and Wave 3 recovers cleanly with empty batch (ring depth stayed 2!).
    assert_eq!(
        exec.step_wave(&ok_wave)?[0],
        StreamEvalOutcome::FailureAtom(77)
    );
    assert_eq!(
        exec.step_wave(&ok_wave)?[0],
        StreamEvalOutcome::Value(StreamValue::Batch(vec![]))
    );
    Ok(())
}
