//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed-opt::stream_fuse`
//! (`R5-02a/stream-fuse`, `ZED_BENCH_REQUIRE_PMU=1`):
//! 1. `O(V + E)` sibling indexed `Arrangement` CSE (`RegionArrangementIndex`),
//! 2. `O(V + E)` full 4-phase stream fusion + `StreamFuseCert` emission,
//! 3. Zero-allocation (`0 -> 0` B, `BytesExpectation::ExpectZero`) fused
//!    `map -> where -> map -> fold` stream execution,
//! 4. Mandatory negative controls rejecting `O(N^2)` pairwise CSE (`WorkLimitExceeded`)
//!    and unexpected intermediate batch allocation (`UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_hash::{Domain, Hasher};
use zed_opt::{
    StreamEvalOutcome, StreamFuseConfig, StreamPlanExecutor, StreamRow, StreamValue,
    eval_fused_push_pull_fold_zero_alloc, optimize_stream_plan,
};
use zed_zir::{
    FusedChainStep, FusedTerminalFold, KeyExtractorOp, OrderTag, StreamEffect, StreamFoldOp,
    StreamInjectivityWitness, StreamMapOp, StreamPlan, StreamPredOp, StreamStage, StreamStageId,
    StreamStageKind, WaveScopeDepth, ZirCatalogEntry, ZirEdgeInvertibility, ZirProofGrade,
    compute_arrangement_key, compute_stage_alpha_digests,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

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

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestResult {
    eprintln!(
        "[stream_fuse_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

/// Builds a plan with `n` sibling consumers creating identical arrangements over Source 0.
fn build_sibling_cse_plan(n: usize) -> StreamPlan {
    let mut stages = Vec::with_capacity(1 + 2 * n);
    stages.push(stage(
        0,
        StreamStageKind::Source {
            source_id: 0,
            initially_distinct: true,
        },
    ));
    let mut outputs = Vec::with_capacity(n);
    for i in 0..n {
        let arr_id = 1 + 2 * i as u32;
        stages.push(stage(
            arr_id,
            StreamStageKind::Arrangement {
                input: StreamStageId(0),
                key_extractor: KeyExtractorOp::AffineKey {
                    slope: 2,
                    offset: 1,
                },
                order: OrderTag::Lex,
                scope: WaveScopeDepth(0),
            },
        ));
        let sj_id = arr_id + 1;
        stages.push(stage(
            sj_id,
            StreamStageKind::StreamSemijoin {
                left: StreamStageId(0),
                right: StreamStageId(arr_id),
                one_sided_left_ephemeral: false,
            },
        ));
        outputs.push(StreamStageId(sj_id));
    }
    StreamPlan { stages, outputs }
}

/// Builds `n` independent 4-phase pipelines exercising CSE, one-sided join, distinct elision,
/// and push-pull `map -> where -> map -> fold` fusion.
fn build_full_4phase_plan(n: usize) -> StreamPlan {
    let wit = StreamInjectivityWitness {
        catalog_entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Injective,
        grade: ZirProofGrade::Proved,
        requires_collision_atom: false,
        cert_digest: Hasher::hash_str(Domain::Cert, "bench-inj"),
    };
    let mut stages = Vec::with_capacity(2 + 8 * n);
    stages.push(stage(
        0,
        StreamStageKind::Source {
            source_id: 0,
            initially_distinct: true,
        },
    ));
    stages.push(stage(
        1,
        StreamStageKind::Arrangement {
            input: StreamStageId(0),
            key_extractor: KeyExtractorOp::IdentityKey,
            order: OrderTag::Lex,
            scope: WaveScopeDepth(0),
        },
    ));
    let mut outputs = Vec::with_capacity(n);
    for i in 0..n {
        let base = stages.len() as u32;
        stages.push(stage(
            base,
            StreamStageKind::Arrangement {
                input: StreamStageId(0),
                key_extractor: KeyExtractorOp::IdentityKey,
                order: OrderTag::Lex,
                scope: WaveScopeDepth(0),
            },
        ));
        stages.push(stage(
            base + 1,
            StreamStageKind::Source {
                source_id: (i + 1) as u32,
                initially_distinct: true,
            },
        ));
        stages.push(stage(
            base + 2,
            StreamStageKind::StreamSemijoin {
                left: StreamStageId(base + 1),
                right: StreamStageId(base),
                one_sided_left_ephemeral: false,
            },
        ));
        stages.push(stage(
            base + 3,
            StreamStageKind::Distinct {
                input: StreamStageId(base + 2),
            },
        ));
        stages.push(stage(
            base + 4,
            StreamStageKind::Map {
                input: StreamStageId(base + 3),
                op: StreamMapOp::KeyAffine {
                    slope: 2,
                    offset: 1,
                },
                invertibility: ZirEdgeInvertibility::Injective,
                witness: Some(wit),
            },
        ));
        stages.push(stage(
            base + 5,
            StreamStageKind::Distinct {
                input: StreamStageId(base + 4),
            },
        ));
        stages.push(stage(
            base + 6,
            StreamStageKind::Where {
                input: StreamStageId(base + 5),
                pred: StreamPredOp::ValueGt(0),
            },
        ));
        stages.push(stage(
            base + 7,
            StreamStageKind::Map {
                input: StreamStageId(base + 6),
                op: StreamMapOp::AddConst(10),
                invertibility: ZirEdgeInvertibility::Bijective,
                witness: None,
            },
        ));
        stages.push(stage(
            base + 8,
            StreamStageKind::Fold {
                input: StreamStageId(base + 7),
                op: StreamFoldOp::SumWeighted,
            },
        ));
        outputs.push(StreamStageId(base + 8));
    }
    StreamPlan { stages, outputs }
}

fn build_rows(n: usize) -> Vec<StreamRow> {
    (0..n as i64)
        .map(|k| StreamRow::new(k, (k * 3) + 1, if k % 5 == 0 { -1 } else { 1 }))
        .collect()
}

#[test]
fn stream_fuse_hardware_pmu_scaling_suite() -> TestResult {
    let opt_cfg = StreamFuseConfig::all();

    // 1. Sibling Arrangement CSE: O(V + E) via RegionArrangementIndex (128 -> 1,024 siblings).
    let cse_rep = check_scaling_fresh(
        "stream_fuse_cse_sibling_arrangements_128_to_1024",
        128,
        3,
        build_sibling_cse_plan,
        |plan| {
            let res = optimize_stream_plan(&plan, &opt_cfg).expect("CSE optimize");
            assert_eq!(res.stats.arrangements_shared + 1, plan.outputs.len());
            black_box((plan, res))
        },
    )?;
    assert_linear(&cse_rep, BytesExpectation::MustAllocate)?;

    // 2. Full 4-phase optimization + independent cert self-verification (64 -> 512 pipelines).
    let full_rep = check_scaling_fresh(
        "stream_fuse_full_4phase_pipeline_64_to_512",
        64,
        3,
        build_full_4phase_plan,
        |plan| {
            let res = optimize_stream_plan(&plan, &opt_cfg).expect("4-phase optimize");
            assert_eq!(res.stats.chains_fused, plan.outputs.len());
            black_box((plan, res))
        },
    )?;
    assert_linear(&full_rep, BytesExpectation::MustAllocate)?;

    // 3. Fused map -> where -> map -> fold execution: linear work AND 0 -> 0 B ExpectZero!
    let fused_steps = [
        FusedChainStep::Map {
            op: StreamMapOp::MulConst(2),
            effect: StreamEffect::Pure,
        },
        FusedChainStep::Where {
            pred: StreamPredOp::ValueGt(10),
            effect: StreamEffect::Pure,
        },
        FusedChainStep::Map {
            op: StreamMapOp::AddConst(7),
            effect: StreamEffect::Pure,
        },
    ];
    let fused_fold = FusedTerminalFold {
        op: StreamFoldOp::SumWeighted,
        effect: StreamEffect::Pure,
    };
    let eval_rep = check_scaling(
        "stream_fuse_eval_map_where_fold_zero_alloc_1024_to_8192",
        1_024,
        3,
        build_rows,
        |rows| {
            let out = eval_fused_push_pull_fold_zero_alloc(rows, &fused_steps, fused_fold);
            assert!(matches!(
                out,
                StreamEvalOutcome::Value(StreamValue::Scalar(_))
            ));
            black_box(out)
        },
    )?;
    assert_linear(&eval_rep, BytesExpectation::ExpectZero)?;

    // 4. Negative Control A: O(N^2) pairwise Arrangement CSE scan MUST fail with WorkLimitExceeded!
    let quad_res = check_scaling(
        "stream_fuse_quadratic_cse_negative_control",
        128,
        3,
        |n| {
            let plan = build_sibling_cse_plan(n);
            let alpha = compute_stage_alpha_digests(&plan);
            let mut keys = Vec::with_capacity(plan.outputs.len());
            for s in &plan.stages {
                if let StreamStageKind::Arrangement {
                    input,
                    key_extractor,
                    order,
                    scope,
                } = s.kind
                {
                    keys.push(compute_arrangement_key(
                        s.region_id,
                        scope,
                        order,
                        s.effect,
                        key_extractor,
                        alpha[input.index()],
                    ));
                }
            }
            keys
        },
        |keys| {
            let mut matches = 0usize;
            for i in 0..keys.len() {
                for j in 0..i {
                    if keys[i] == keys[j] {
                        matches += 1;
                    }
                }
            }
            black_box(matches)
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[stream_fuse_scaling] quadratic pairwise CSE rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 5. Negative Control B: Unfused intermediate-batch execution under ExpectZero MUST fail
    //    with UnexpectedAllocation (proving ExpectZero catches intermediate materialization)!
    let unfused_plan = StreamPlan {
        stages: vec![
            stage(
                0,
                StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: true,
                },
            ),
            stage(
                1,
                StreamStageKind::Map {
                    input: StreamStageId(0),
                    op: StreamMapOp::MulConst(2),
                    invertibility: ZirEdgeInvertibility::Bijective,
                    witness: None,
                },
            ),
            stage(
                2,
                StreamStageKind::Where {
                    input: StreamStageId(1),
                    pred: StreamPredOp::ValueGt(10),
                },
            ),
            stage(
                3,
                StreamStageKind::Fold {
                    input: StreamStageId(2),
                    op: StreamFoldOp::SumWeighted,
                },
            ),
        ],
        outputs: vec![StreamStageId(3)],
    };
    let alloc_neg_rep = check_scaling_fresh(
        "stream_fuse_unfused_alloc_negative_control",
        128,
        3,
        |n| {
            let mut src = BTreeMap::new();
            let _ = src.insert(0u32, build_rows(n));
            (
                StreamPlanExecutor::new(unfused_plan.clone()).expect("exec"),
                src,
            )
        },
        |(mut exec, src)| {
            let out = exec.step_wave(&src).expect("unfused step");
            black_box((exec, src, out))
        },
    )?;
    assert!(matches!(
        alloc_neg_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
