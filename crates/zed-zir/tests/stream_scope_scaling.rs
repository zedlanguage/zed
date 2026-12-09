//! Hardware instruction and allocation scaling for valid nested feedback components.
#![forbid(unsafe_code)]
use std::error::Error;
use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_allocating,
};
use zed_zir::{
    OrderTag, StreamEffect, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
    WaveScopeDepth, validate_stream_plan,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn push(plan: &mut StreamPlan, depth: u16, kind: StreamStageKind) -> StreamStageId {
    let id = StreamStageId(plan.stages.len() as u32);
    plan.stages.push(StreamStage {
        id,
        region_id: 0,
        scope: WaveScopeDepth(depth),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind,
    });
    id
}

fn nested_plan(components: usize, levels: u16) -> StreamPlan {
    let mut plan = StreamPlan {
        stages: vec![],
        outputs: vec![],
    };
    for _ in 0..components {
        let mut input = push(
            &mut plan,
            0,
            StreamStageKind::Source {
                source_id: 0,
                initially_distinct: true,
            },
        );
        let mut delays = Vec::new();
        for depth in 0..levels {
            let delay = push(&mut plan, depth, StreamStageKind::Delay { input, depth: 1 });
            delays.push(delay);
            input = push(
                &mut plan,
                depth,
                StreamStageKind::StreamJoin {
                    left: input,
                    right: delay,
                    one_sided_left_ephemeral: false,
                },
            );
            input = push(
                &mut plan,
                depth + 1,
                StreamStageKind::EnterScope {
                    input,
                    inner_scope: depth + 1,
                },
            );
        }
        for (depth, delay) in delays.into_iter().enumerate().rev() {
            input = push(
                &mut plan,
                depth as u16,
                StreamStageKind::LeaveScope { input },
            );
            plan.stages[delay.0 as usize].kind = StreamStageKind::Delay { input, depth: 1 };
        }
        plan.outputs.push(input);
    }
    plan
}

#[test]
fn nested_feedback_validation_scales_with_stage_count() -> Result<(), Box<dyn Error>> {
    let report = check_scaling_allocating(
        "nested_feedback",
        8,
        5,
        |n| nested_plan(n, 16),
        |plan| {
            assert!(black_box(validate_stream_plan(black_box(plan))).is_ok());
        },
    )?;
    println!(
        "nested_feedback metric={:?} work={:.3} bytes={:?}",
        report.metric, report.work_ratio, report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(report.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(
        report
            .assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })
            .is_err()
    );
    Ok(())
}

#[test]
fn excessive_nesting_has_constant_cost() -> Result<(), Box<dyn Error>> {
    let report = check_scaling(
        "nested_feedback_depth_limit",
        128,
        5,
        |levels| nested_plan(1, levels as u16),
        |plan| assert!(black_box(validate_stream_plan(black_box(plan))).is_err()),
    )?;
    println!(
        "depth_limit metric={:?} work={:.3} bytes={} -> {}",
        report.metric, report.work_ratio, report.bytes_small, report.bytes_large
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(report.assert_bytes(BytesExpectation::MustAllocate).is_err());
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    Ok(())
}
