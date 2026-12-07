#![forbid(unsafe_code)]
//! Hardware-PMU `1x`-vs-`8x` scaling benchmarks for `zed_verify::trace_order`
//! (`R5-03/ddg-trace-cert`):
//! 1. `verify_trace_order_cert` across Tiers 1, 2, and 3 (`O(V + E)`, `MustAllocate`).
//! 2. `encode_trace_order_cert` + `decode_trace_order_cert` round-trip (`O(n)`, `MustAllocate`).
//! 3. `check_version_rank_order` `O(1)` query loop (`O(n)`, `BytesExpectation::ExpectZero`).
//! 4. Quadratic `O(n^2)` and `ExpectZero` negative controls proving every check can fail.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    DisjointWriteWitness, GenLagWitness, GenPlanRef, Grade, HyperplaneWitness, TraceOrderCert,
    WaveDelayWitness, check_version_rank_order, decode_trace_order_cert, encode_trace_order_cert,
    verify_trace_order_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, OrderTag, ParamSpec, PrimOp,
    RegionId, RegionKind, StreamEffect, StreamMapOp, StreamPlan, StreamStage, StreamStageId,
    StreamStageKind, ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan,
    ThetaRetentionSpec, ThetaStepCountSpec, ValueDdgRank, ValueId, VersionRank, WaveScopeDepth,
    ZirEdgeInvertibility, ZirModule, ZirType, alpha_hash_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
type FixtureRes = Result<(ZirModule, Interner, TraceOrderCert), Box<dyn Error>>;

fn build_scaling_fixture(n: usize) -> FixtureRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let (_, body, _) = b.begin_function(interner.intern("scale_tiers"), &[], true, sp)?;
    let (_, mut prev) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, flag) = b.emit_const(body, ConstVal::Bool(true), bool_f.clone(), sp)?;

    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f, sp)?;
    b.set_region_results(tb, &[cf, tp[0]])?;
    let (theta_nid, theta_outs) =
        b.emit_theta(body, tb, &[prev], std::slice::from_ref(&int_f), sp)?;
    let v_loop = theta_outs[0];

    let (_, mut m_cur) = b.emit_prim(
        body,
        PrimOp::MapMake,
        &[],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    let mut ranks = Vec::with_capacity(n * 5 + 12);
    ranks.push(ValueDdgRank::new(
        m_cur,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    ranks.push(ValueDdgRank::new(
        prev,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    ranks.push(ValueDdgRank::new(
        one,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    ranks.push(ValueDdgRank::new(
        flag,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    ranks.push(ValueDdgRank::new(
        tp[0],
        Some(prev),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    ranks.push(ValueDdgRank::new(
        cf,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    ranks.push(ValueDdgRank::new(
        v_loop,
        Some(prev),
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 2),
    ));

    let mut disjoints = Vec::with_capacity(n);
    let mut hyperplanes = Vec::with_capacity(n);
    let mut gen_lags = Vec::with_capacity(n);
    let mut wave_delays = Vec::with_capacity(n);

    for i in 0..n {
        let ep = (i as u64) * 2 + 1;
        let (_, v_t1) = b.emit_prim(body, PrimOp::Add, &[prev, one], int_f.clone(), sp)?;
        ranks.push(ValueDdgRank::new(
            v_t1,
            Some(prev),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(ep, 1),
        ));

        let (_, v_rd) = b.emit_prim(body, PrimOp::Add, &[v_t1, one], int_f.clone(), sp)?;
        ranks.push(ValueDdgRank::new(
            v_rd,
            Some(v_t1),
            DdgEdgeRank::Tier2VersionedRead { ver_epoch: ep },
            VersionRank::new(ep + 1, 0),
        ));

        let (_, k_i) = b.emit_const(body, ConstVal::Int(Int::from(i as i64)), int_f.clone(), sp)?;
        ranks.push(ValueDdgRank::new(
            k_i,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(ep, 1),
        ));
        let (_, v_dw) = b.emit_prim(
            body,
            PrimOp::MapSet,
            &[m_cur, k_i, v_rd],
            EdgeFact::typed(ZirType::Unknown),
            sp,
        )?;
        m_cur = v_dw;
        let wid = i as u32;
        let dw_rank = if i + 1 == n {
            disjoints.push(DisjointWriteWitness {
                witness_id: 0,
                target_value: v_dw,
                region: body,
                partition_keys: (0..n as u64).collect(),
            });
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 0 }
        } else {
            DdgEdgeRank::Tier1Static
        };
        ranks.push(ValueDdgRank::new(
            v_dw,
            Some(v_rd),
            dw_rank,
            VersionRank::new(ep + 1, 1),
        ));

        let (_, v_t3) = b.emit_prim(body, PrimOp::Add, &[v_loop, v_rd], int_f.clone(), sp)?;
        let edge_rank = match i % 3 {
            0 => {
                hyperplanes.push(HyperplaneWitness {
                    schedule_id: wid,
                    target_value: v_t3,
                    region: body,
                    normal: vec![1, 1],
                    deps: vec![vec![1, 0], vec![0, 1]],
                });
                DdgEdgeRank::Tier3Hyperplane { schedule_id: wid }
            }
            1 => {
                gen_lags.push(GenLagWitness {
                    target_value: v_t3,
                    theta_node: theta_nid,
                    plan: GenPlanRef::ThetaPlan(0),
                    var_slot: 0,
                });
                DdgEdgeRank::Tier3GenLag {
                    min_lag: 1,
                    max_window: 2,
                }
            }
            _ => {
                wave_delays.push(WaveDelayWitness {
                    target_value: v_t3,
                    plan_index: 0,
                    stage_id: 1,
                });
                DdgEdgeRank::Tier3WaveDelay {
                    delta_scope: 0,
                    min_delay: 1,
                }
            }
        };
        ranks.push(ValueDdgRank::new(
            v_t3,
            Some(v_dw),
            edge_rank,
            VersionRank::new(ep + 1, 2),
        ));
        prev = v_t3;
    }

    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_const(br0, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(br0, &[c0])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(br1, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    b.set_region_results(br1, &[c1])?;
    let (_, gout) = b.emit_gamma(body, flag, &[], &[br0, br1], &[int_f], sp)?;
    ranks.push(ValueDdgRank::new(
        c0,
        None,
        DdgEdgeRank::Tier2BranchInduced,
        VersionRank::new(0, 1),
    ));
    ranks.push(ValueDdgRank::new(
        c1,
        None,
        DdgEdgeRank::Tier2BranchInduced,
        VersionRank::new(0, 1),
    ));
    ranks.push(ValueDdgRank::new(
        gout[0],
        Some(prev),
        DdgEdgeRank::Tier2BranchInduced,
        VersionRank::new((n as u64) * 2 + 3, 0),
    ));
    b.set_region_results(body, &gout)?;

    let mut module = b.finish();
    module.ddg_ranks = ranks;
    module.theta_plans.push(ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![ThetaGenVarSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            carry_forward: false,
            max_lookback: 2,
            retention: ThetaRetentionSpec::FixedRing(2),
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        Vec::new(),
        Vec::new(),
        Vec::new(),
        ThetaStepCountSpec::ExactConst(4),
        None,
        ThetaKeyOnlySplit::default(),
        false,
        None,
        sp,
        &interner,
    ));

    let mut stages = Vec::with_capacity(n + 3);
    stages.push(StreamStage {
        id: StreamStageId(0),
        region_id: 0,
        scope: WaveScopeDepth(0),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind: StreamStageKind::Source {
            source_id: 1,
            initially_distinct: true,
        },
    });
    let last_id = (n + 1) as u32;
    stages.push(StreamStage {
        id: StreamStageId(1),
        region_id: 0,
        scope: WaveScopeDepth(0),
        order: OrderTag::Lex,
        effect: StreamEffect::Pure,
        kind: StreamStageKind::Delay {
            input: StreamStageId(last_id),
            depth: 1,
        },
    });
    for k in 0..n {
        let sid = (k + 2) as u32;
        stages.push(StreamStage {
            id: StreamStageId(sid),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind: StreamStageKind::Map {
                input: StreamStageId(sid - 1),
                op: StreamMapOp::AddConst(1),
                invertibility: ZirEdgeInvertibility::Bijective,
                witness: None,
            },
        });
    }
    module.stream_plans.push(StreamPlan {
        stages,
        outputs: vec![StreamStageId(last_id)],
    });

    let alpha = alpha_hash_module(&module, &interner)?;
    let cert = TraceOrderCert::new_with_bindings(
        alpha,
        disjoints,
        hyperplanes,
        gen_lags,
        wave_delays,
        Vec::new(),
    );
    Ok((module, interner, cert))
}

fn assert_linear_report(label: &str, report: &ScalingReport) -> BenchRes {
    let bytes_ratio = report.bytes_ratio.unwrap_or(0.0);
    eprintln!(
        "[{label}] work={:.2}x ({} -> {} {:?}), bytes={:.2}x ({} -> {} B)",
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.metric,
        bytes_ratio,
        report.bytes_small,
        report.bytes_large
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio <= HARD_LIMIT_RATIO,
        "[{label}] work ratio {:.2}x exceeded hard cap {HARD_LIMIT_RATIO:.1}x",
        report.work_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "[{label}] work ratio {:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
        report.work_ratio
    );
    assert!(
        bytes_ratio <= PREFERRED_RATIO,
        "[{label}] bytes ratio {bytes_ratio:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
    );
    Ok(())
}

#[test]
fn verify_trace_order_cert_tiers_1_2_3_scales_linearly() -> BenchRes {
    let report = check_scaling(
        "verify_trace_order_cert_tiers_1_2_3",
        128,
        3,
        build_scaling_fixture,
        |fixture| {
            assert!(fixture.is_ok());
            if let Ok((module, interner, cert)) = fixture {
                let rep = verify_trace_order_cert(module, cert, interner);
                assert!(matches!(rep, Ok(r) if r.grade == Grade::Proved));
                let _ = black_box(rep);
            }
        },
    )?;
    assert_linear_report("verify_trace_order_cert_tiers_1_2_3", &report)?;
    assert!(
        report.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "ExpectZero MUST reject allocating verify_trace_order_cert benchmark"
    );
    Ok(())
}

fn build_lambda_graph_fixture(n: usize) -> FixtureRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let (_, body, _) = b.begin_function(interner.intern("scale_lambdas"), &[], true, sp)?;
    let (_, mut prev) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let mut ranks = Vec::with_capacity(n * 6 + 1);
    ranks.push(ValueDdgRank::new(
        prev,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    for i in 0..n {
        let ep = (i as u64) + 1;
        let (lbody, lparams) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        )?;
        let (_, lp) = b.emit_load_param(lbody, 0, int_f.clone(), sp)?;
        let (_, sum) = b.emit_prim(lbody, PrimOp::Add, &[lp, lparams[1]], int_f.clone(), sp)?;
        b.set_region_results(lbody, &[sum])?;
        let (_, lam_val) = b.emit_lambda(body, lbody, 1, 1, &[prev], unk_f.clone(), sp)?;
        let (_, outs) = b.emit_apply(
            body,
            ApplyTarget::Indirect,
            &[lam_val, prev],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        ranks.extend([
            ValueDdgRank::new(
                lparams[0],
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(ep, 1),
            ),
            ValueDdgRank::new(
                lparams[1],
                Some(prev),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(ep, 1),
            ),
            ValueDdgRank::new(
                lp,
                Some(lparams[0]),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(ep, 2),
            ),
            ValueDdgRank::new(
                sum,
                Some(lp),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(ep, 3),
            ),
            ValueDdgRank::new(
                lam_val,
                Some(prev),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(ep, 1),
            ),
            ValueDdgRank::new(
                outs[0],
                Some(lam_val),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(ep, 4),
            ),
        ]);
        prev = outs[0];
    }
    b.set_region_results(body, &[prev])?;
    let mut module = b.finish();
    module.ddg_ranks = ranks;
    let alpha = alpha_hash_module(&module, &interner)?;
    let cert = TraceOrderCert::new(alpha, Vec::new(), Vec::new(), Vec::new());
    Ok((module, interner, cert))
}

#[test]
fn verify_lambda_indirect_call_graph_scales_linearly() -> BenchRes {
    let report = check_scaling(
        "verify_lambda_indirect_call_graph",
        64,
        5,
        build_lambda_graph_fixture,
        |fixture| {
            assert!(fixture.is_ok());
            if let Ok((module, interner, cert)) = fixture {
                let rep = verify_trace_order_cert(module, cert, interner);
                assert!(matches!(rep, Ok(r) if r.grade == Grade::Proved));
                let _ = black_box(rep);
            }
        },
    )?;
    assert_linear_report("verify_lambda_indirect_call_graph", &report)
}

#[test]
fn trace_order_cert_codec_roundtrip_scales_linearly() -> BenchRes {
    let report = check_scaling(
        "trace_order_cert_codec_roundtrip",
        256,
        3,
        |n| {
            let mut disjoints = Vec::with_capacity(n);
            let mut hyperplanes = Vec::with_capacity(n);
            for i in 0..n {
                let id = i as u32;
                let base = (i as u64) * 2;
                disjoints.push(DisjointWriteWitness {
                    witness_id: id,
                    target_value: ValueId(id),
                    region: RegionId(0),
                    partition_keys: vec![base, base + 1],
                });
                hyperplanes.push(HyperplaneWitness {
                    schedule_id: id,
                    target_value: ValueId(id),
                    region: RegionId(0),
                    normal: vec![1, 2],
                    deps: vec![vec![1, 0], vec![0, 1]],
                });
            }
            TraceOrderCert::new(zed_hash::Digest::ZERO, disjoints, hyperplanes, Vec::new())
        },
        |cert| {
            let bytes = encode_trace_order_cert(cert);
            let decoded = decode_trace_order_cert(&bytes);
            assert!(
                decoded
                    .as_ref()
                    .is_ok_and(|d| d.cert_digest == cert.cert_digest)
            );
            black_box((bytes, decoded))
        },
    )?;
    assert_linear_report("trace_order_cert_codec_roundtrip", &report)
}

#[test]
fn version_rank_order_query_zero_alloc_scales_linearly() -> BenchRes {
    let report = check_scaling(
        "version_rank_order_query_zero_alloc",
        4_096,
        3,
        |n| {
            (0..n as u64)
                .map(|i| (VersionRank::new(i, 0), VersionRank::new(i, 1)))
                .collect::<Vec<_>>()
        },
        |pairs| {
            let mut ok = 0u64;
            for &(src, dst) in pairs {
                ok += u64::from(check_version_rank_order(src, dst));
            }
            black_box(ok)
        },
    )?;
    eprintln!(
        "[version_rank_order_query_zero_alloc] work={:.2}x ({} -> {} {:?}), bytes={} -> {} B",
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.metric,
        report.bytes_small,
        report.bytes_large
    );
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_eq!(report.bytes_small, 0);
    assert_eq!(report.bytes_large, 0);
    assert!(report.work_ratio <= PREFERRED_RATIO);
    Ok(())
}

#[test]
fn negative_controls_prove_scaling_and_zero_alloc_checks_can_fail() -> BenchRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        160,
        3,
        |n| vec![1u64; n],
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad {
        Err(err) => eprintln!("[neg_ctrl_quadratic] rejected as expected: {err}"),
        Ok(rep) => {
            assert!(
                rep.work_ratio > HARD_LIMIT_RATIO,
                "quadratic negative control must exceed hard cap {HARD_LIMIT_RATIO:.1}x, got {:.2}x",
                rep.work_ratio
            );
        }
    }

    let alloc_rep = check_scaling(
        "neg_ctrl_expect_zero_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v = vec![1u8; n];
            black_box(v)
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "heap allocation under ExpectZero MUST fail assert_bytes"
    );
    Ok(())
}
