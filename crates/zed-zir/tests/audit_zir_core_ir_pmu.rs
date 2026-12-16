//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls
//! for `crates/zed-zir` Core IR Builder, Contification, DDG/Plan Codec, and
//! `O(1)` zero-allocation `CpuTierSpec` / `intrinsics_tiers` lookups (Slice C).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::intrinsics::IntrinsicId;
use zed_zir::intrinsics_tiers::{CpuTierSpec, TargetArch, required_feature_mask};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, OrderTag, ParamSpec, PrimOp,
    RegionKind, StreamEffect, StreamMapOp, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
    ValueDdgRank, VersionRank, WaveScopeDepth, ZirEdgeInvertibility, ZirError, ZirModule, ZirType,
    contify_module, decode_binary, decode_stream_plan, encode_binary, encode_stream_plan,
    validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn report_and_assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[pmu-slice-c] {}: n={}..{} metric={:?} work={:.2}x ({}->{}) bytes={:.2}x ({}->{})",
        rep.name,
        rep.small_n,
        rep.large_n,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    assert!(
        !rep.above_preferred,
        "{} exceeded {PREFERRED_RATIO:.1}x preferred ratio: work={:.2}x, bytes={:?}",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
    Ok(())
}

fn build_ssa_chain_with_ddg_res(n: usize) -> Result<(ZirModule, Interner), ZirError> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, reg, ps) = b.begin_function(
        interner.intern("ssa_chain"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let mut cur = ps[0];
    let mut ranks = Vec::with_capacity(2 * n + 1);
    ranks.push(ValueDdgRank::new(
        cur,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    let mut step = 1u64;
    for i in 0..n {
        let (_, c) = b.emit_const(reg, ConstVal::Int(Int::from(i as i64)), int_f.clone(), sp)?;
        ranks.push(ValueDdgRank::new(
            c,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, step),
        ));
        step += 1;
        let (_, nxt) = b.emit_prim(reg, PrimOp::Add, &[cur, c], int_f.clone(), sp)?;
        ranks.push(ValueDdgRank::new(
            nxt,
            Some(cur),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, step),
        ));
        step += 1;
        cur = nxt;
    }
    b.set_region_results(reg, &[cur])?;
    b.set_entry(fid);
    let mut m = b.finish();
    m.ddg_ranks = ranks;
    Ok((m, interner))
}

fn build_ssa_chain_with_ddg(n: usize) -> (ZirModule, Interner) {
    let res = build_ssa_chain_with_ddg_res(n);
    assert!(res.is_ok(), "build_ssa_chain_with_ddg failed: {res:?}");
    res.unwrap_or_else(|_| (ZirModule::new(), Interner::new()))
}

fn build_tail_lambda_chain_res(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("lam_chain"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);

    let (base_r, bp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c1) = b.emit_const(base_r, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(base_r, PrimOp::Add, &[bp[0], c1], int_f.clone(), sp)?;
    b.set_region_results(base_r, &[sum])?;
    let (_, mut prev) = b.emit_lambda(r0, base_r, 1, 1, &[], fn_f.clone(), sp)?;

    for i in 1..n {
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(fn_f.clone())],
        )?;
        let (_, ci) = b.emit_const(lr, ConstVal::Int(Int::from(i as i64)), int_f.clone(), sp)?;
        let (_, inc) = b.emit_prim(lr, PrimOp::Add, &[lp[0], ci], int_f.clone(), sp)?;
        let (_, out) = b.emit_apply(
            lr,
            ApplyTarget::Indirect,
            &[lp[1], inc],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(lr, &out)?;
        let (_, lv) = b.emit_lambda(r0, lr, 1, 1, &[prev], fn_f.clone(), sp)?;
        prev = lv;
    }
    let (_, call) = b.emit_apply(r0, ApplyTarget::Indirect, &[prev, ps[0]], &[int_f], sp)?;
    b.set_region_results(r0, &call)?;
    Ok(b.finish())
}

fn build_tail_lambda_chain(n: usize) -> ZirModule {
    let res = build_tail_lambda_chain_res(n);
    assert!(res.is_ok(), "build_tail_lambda_chain failed: {res:?}");
    res.unwrap_or_else(|_| ZirModule::new())
}

fn build_stream_plan(n: usize) -> StreamPlan {
    let mut stages = Vec::with_capacity(n + 1);
    stages.push(StreamStage {
        id: StreamStageId(0),
        region_id: 0,
        scope: WaveScopeDepth(0),
        order: OrderTag::Lex,
        kind: StreamStageKind::Source {
            source_id: 0,
            initially_distinct: true,
        },
        effect: StreamEffect::Pure,
    });
    for i in 1..=n {
        stages.push(StreamStage {
            id: StreamStageId(i as u32),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            kind: StreamStageKind::Map {
                input: StreamStageId((i - 1) as u32),
                op: StreamMapOp::Identity,
                invertibility: ZirEdgeInvertibility::Bijective,
                witness: None,
            },
            effect: StreamEffect::Pure,
        });
    }
    StreamPlan {
        stages,
        outputs: vec![StreamStageId(n as u32)],
    }
}

fn check_builder_and_validate() -> TestRes {
    let rep = check_scaling(
        "zir_builder_and_validate_1x_8x",
        128,
        1024,
        |n| n,
        |&n| {
            let (m, _) = build_ssa_chain_with_ddg(n);
            let ok = validate_module(&m).is_ok();
            black_box((m.nodes.len(), ok));
        },
    )?;
    report_and_assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn check_contify_tail_chain() -> TestRes {
    let rep = check_scaling(
        "zir_contify_tail_chain_1x_8x",
        32,
        256,
        build_tail_lambda_chain,
        |m| {
            let res = contify_module(m);
            assert!(res.is_ok());
            if let Ok((rewritten, stats)) = res {
                black_box((rewritten.nodes.len(), stats.lambdas_contified));
            }
        },
    )?;
    report_and_assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn check_ddg_and_stream_codecs() -> TestRes {
    let rep_mod = check_scaling(
        "zir_ddg_module_bin_roundtrip_1x_8x",
        128,
        1024,
        build_ssa_chain_with_ddg,
        |(m, interner)| {
            let enc = encode_binary(m, interner);
            assert!(enc.is_ok());
            if let Ok(bytes) = enc {
                let mut dec_i = Interner::new();
                let dec = decode_binary(&bytes, &mut dec_i);
                assert!(dec.is_ok());
                if let Ok(decoded) = dec {
                    black_box((bytes.len(), decoded.ddg_ranks.len()));
                }
            }
        },
    )?;
    report_and_assert_linear(&rep_mod, BytesExpectation::MustAllocate)?;

    let rep_stream = check_scaling(
        "zir_stream_plan_bin_roundtrip_1x_8x",
        256,
        2048,
        build_stream_plan,
        |plan| {
            let bytes = encode_stream_plan(plan);
            let dec = decode_stream_plan(&bytes);
            assert!(dec.is_ok());
            if let Ok(decoded) = dec {
                black_box((bytes.len(), decoded.stages.len()));
            }
        },
    )?;
    report_and_assert_linear(&rep_stream, BytesExpectation::MustAllocate)
}

fn check_intrinsics_tier_lookup_o1() -> TestRes {
    let tiers = CpuTierSpec::parse_tier_list("multi", TargetArch::X86_64)?;
    let rep = check_scaling(
        "zir_intrinsics_tier_lookup_o1",
        1024,
        8192,
        |n| (n, tiers.clone()),
        |(n, ts)| {
            let mut acc = 0u64;
            let idx = *n % ts.len();
            for &id in IntrinsicId::ALL {
                let mask = required_feature_mask(TargetArch::X86_64, id);
                let sup = ts[idx].supports_intrinsic(id);
                acc = acc.wrapping_add(mask ^ u64::from(sup));
            }
            black_box(acc);
        },
    )?;
    eprintln!(
        "[pmu-slice-c] {}: work={:.2}x ({}->{}) bytes={}->{}",
        rep.name, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_small, rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn check_negative_controls() -> TestRes {
    let quad_res = check_scaling(
        "neg_control_quadratic",
        128,
        1024,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail closed, got {quad_res:?}"
    );

    let alloc_rep = check_scaling(
        "neg_control_unexpected_alloc",
        128,
        1024,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "unexpected heap allocation must fail ExpectZero"
    );
    Ok(())
}

/// Runs all Slice C PMU `1x -> 8x` scaling benchmarks and negative controls
/// sequentially inside a single test so the global `CountingAllocator` is never
/// contended even under parallel `cargo test`.
#[test]
fn audit_zir_core_ir_pmu_scaling_suite() -> TestRes {
    check_builder_and_validate()?;
    check_contify_tail_chain()?;
    check_ddg_and_stream_codecs()?;
    check_intrinsics_tier_lookup_o1()?;
    check_negative_controls()?;
    Ok(())
}
