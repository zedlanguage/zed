//! Port effects, scope limits, and attached-plan diagnostic locations.
#![forbid(unsafe_code)]
use zed_intern::Interner;
use zed_zir::{
    CodecError, OrderTag, StreamEffect, StreamIrError, StreamMapOp, StreamPlan, StreamStage,
    StreamStageId, StreamStageKind, WaveScopeDepth, ZirError, ZirModule, decode_binary,
    encode_binary, validate_stream_plan,
};

fn source() -> StreamStage {
    StreamStage {
        id: StreamStageId(0),
        region_id: 0,
        scope: WaveScopeDepth(0),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind: StreamStageKind::Source {
            source_id: 0,
            initially_distinct: true,
        },
    }
}

#[test]
fn wave_scope_bound_is_checked_before_peeling() {
    let mut stage = source();
    stage.scope = WaveScopeDepth(64);
    let mut plan = StreamPlan {
        stages: vec![stage],
        outputs: vec![StreamStageId(0)],
    };
    assert!(validate_stream_plan(&plan).is_ok());
    plan.stages[0].scope = WaveScopeDepth(65);
    assert!(matches!(
        validate_stream_plan(&plan),
        Err(StreamIrError::InvalidStageConfig { stage: 0, .. })
    ));
}

#[test]
fn external_port_and_effect_must_agree() {
    let mut stage = source();
    stage.id = StreamStageId(1);
    stage.kind = StreamStageKind::Map {
        input: StreamStageId(0),
        op: StreamMapOp::ExternalPort { port_id: 1 },
        invertibility: zed_zir::ZirEdgeInvertibility::Backlinked,
        witness: None,
    };
    stage.effect = StreamEffect::Impure { port_id: 1 };
    let mut plan = StreamPlan {
        stages: vec![source(), stage],
        outputs: vec![StreamStageId(1)],
    };
    assert!(validate_stream_plan(&plan).is_ok());
    plan.stages[1].effect = StreamEffect::Impure { port_id: 2 };
    assert!(matches!(
        validate_stream_plan(&plan),
        Err(StreamIrError::InvalidStageConfig { stage: 1, .. })
    ));
}

#[test]
fn binary_decode_reports_the_attached_plan_index() -> Result<(), CodecError> {
    let mut module = ZirModule::new();
    let plan = StreamPlan {
        stages: vec![source()],
        outputs: vec![StreamStageId(0)],
    };
    module.stream_plans.push(plan.clone());
    let mut invalid = plan;
    invalid.outputs[0] = StreamStageId(9);
    module.stream_plans.push(invalid);
    let mut interner = Interner::new();
    let bytes = encode_binary(&module, &interner)?;
    assert!(matches!(
        decode_binary(&bytes, &mut interner),
        Err(CodecError::Validation(ZirError::InvalidAttachedPlan {
            kind: "stream_plan",
            index: 1,
            ..
        }))
    ));
    Ok(())
}
