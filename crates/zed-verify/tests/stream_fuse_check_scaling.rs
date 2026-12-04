//! Hardware-PMU `1x -> 8x` scaling benchmarks for `StreamFuseCert` canonical
//! binary codec and independent `O(V + E + |steps|)` verification (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_hash::Digest;
use zed_verify::{
    Grade, StreamFuseCert, StreamFuseStep, StreamFuseStepKind, compute_stream_fuse_cert_digest,
    compute_stream_fuse_step_digest, decode_stream_fuse_cert, encode_stream_fuse_cert,
    verify_stream_fuse_cert,
};
use zed_zir::{
    KeyExtractorOp, OrderTag, StreamEffect, StreamPlan, StreamStage, StreamStageId,
    StreamStageKind, WaveScopeDepth, compute_arrangement_key, compute_stage_alpha_digests,
    compute_stream_plan_digest,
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
        "[stream_fuse_check_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

/// Builds a valid `N`-consumer arrangement CSE fixture `(before, after, cert)`.
fn build_cse_fixture(n: usize) -> (StreamPlan, StreamPlan, StreamFuseCert) {
    let mut before_stages = Vec::with_capacity(2 + 2 * n);
    before_stages.push(stage(
        0,
        StreamStageKind::Source {
            source_id: 0,
            initially_distinct: true,
        },
    ));
    before_stages.push(stage(
        1,
        StreamStageKind::Arrangement {
            input: StreamStageId(0),
            key_extractor: KeyExtractorOp::IdentityKey,
            order: OrderTag::Lex,
            scope: WaveScopeDepth(0),
        },
    ));
    let mut before_outputs = Vec::with_capacity(n);
    for i in 0..n {
        let dup_id = 2 + 2 * i as u32;
        before_stages.push(stage(
            dup_id,
            StreamStageKind::Arrangement {
                input: StreamStageId(0),
                key_extractor: KeyExtractorOp::IdentityKey,
                order: OrderTag::Lex,
                scope: WaveScopeDepth(0),
            },
        ));
        let semijoin_id = dup_id + 1;
        before_stages.push(stage(
            semijoin_id,
            StreamStageKind::StreamSemijoin {
                left: StreamStageId(0),
                right: StreamStageId(dup_id),
                one_sided_left_ephemeral: false,
            },
        ));
        before_outputs.push(StreamStageId(semijoin_id));
    }
    let before = StreamPlan {
        stages: before_stages,
        outputs: before_outputs,
    };

    let mut after_stages = Vec::with_capacity(2 + n);
    after_stages.push(stage(
        0,
        StreamStageKind::Source {
            source_id: 0,
            initially_distinct: true,
        },
    ));
    after_stages.push(stage(
        1,
        StreamStageKind::Arrangement {
            input: StreamStageId(0),
            key_extractor: KeyExtractorOp::IdentityKey,
            order: OrderTag::Lex,
            scope: WaveScopeDepth(0),
        },
    ));
    let mut after_outputs = Vec::with_capacity(n);
    for i in 0..n {
        let sj_id = 2 + i as u32;
        after_stages.push(stage(
            sj_id,
            StreamStageKind::StreamSemijoin {
                left: StreamStageId(0),
                right: StreamStageId(1),
                one_sided_left_ephemeral: false,
            },
        ));
        after_outputs.push(StreamStageId(sj_id));
    }
    let after = StreamPlan {
        stages: after_stages,
        outputs: after_outputs,
    };

    let alpha = compute_stage_alpha_digests(&before);
    let key = compute_arrangement_key(
        0,
        WaveScopeDepth(0),
        OrderTag::Lex,
        StreamEffect::Pure,
        KeyExtractorOp::IdentityKey,
        alpha[0],
    );
    let before_digest = compute_stream_plan_digest(&before);
    let after_digest = compute_stream_plan_digest(&after);
    let mut running = before_digest;
    let mut steps = Vec::with_capacity(n);
    for i in 0..n {
        let kind = StreamFuseStepKind::ShareArrangement {
            duplicate_stage: StreamStageId(2 + 2 * i as u32),
            canonical_stage: StreamStageId(1),
            arrangement_key: key,
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
        };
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
    (before, after, cert)
}

#[test]
fn stream_fuse_cert_hardware_pmu_scaling_suite() -> TestResult {
    let rep = check_scaling_fresh(
        "stream_fuse_cert_codec_and_verify_128_to_1024",
        128,
        3,
        build_cse_fixture,
        |(before, after, cert)| {
            let encoded = encode_stream_fuse_cert(&cert);
            let decoded = decode_stream_fuse_cert(&encoded).expect("valid cert decode");
            let audit = verify_stream_fuse_cert(&before, &after, &decoded).expect("valid cert");
            assert_eq!(audit.grade, Grade::Proved);
            assert_eq!(audit.arrangements_shared, decoded.steps.len());
            black_box((before, after, cert, encoded, decoded, audit))
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)?;

    // Negative control 1: quadratic O(N^2) work MUST fail with WorkLimitExceeded!
    let quad_res = check_scaling(
        "stream_fuse_cert_quadratic_negative_control",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!(
                "[stream_fuse_check_scaling] quadratic negative control rejected at {ratio:.2}x"
            );
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // Negative control 2: allocating cert encode under ExpectZero MUST fail!
    let alloc_rep = check_scaling_fresh(
        "stream_fuse_cert_expect_zero_negative_control",
        16,
        3,
        build_cse_fixture,
        |(before, after, cert)| {
            let encoded = encode_stream_fuse_cert(&cert);
            black_box((before, after, cert, encoded))
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
