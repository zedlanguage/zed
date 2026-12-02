//! Hardware-PMU `1x -> 8x` compile-time scaling benchmarks for the Weld builder
//! loop fusion engine and `FusionCert` emission (`ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Runs sequentially in one test entry point so [`CountingAllocator`] has zero
//! cross-thread contamination, keeps all fixture setup/teardown outside measured
//! closures, and includes an explicit quadratic negative control proving the
//! scaling assertion rejects `O(n^2)` regressions.

#![forbid(unsafe_code)]

use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{FuseConfig, fuse_module};
use zed_span::Span;
use zed_verify::validate_verify_cert;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct FuseBenchFixture {
    module: ZirModule,
    interner: Interner,
    config: FuseConfig,
}

fn assert_linear_scaling(
    report: &ScalingReport,
    bytes: BytesExpectation,
) -> Result<(), BenchError> {
    println!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn emit_bench_map_stage(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    sp: Span,
) -> Option<ValueId> {
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (_, len) = b
        .emit_prim(rid, PrimOp::ArrayLen, &[src], f_int.clone(), sp)
        .ok()?;
    let (_, zero) = b
        .emit_const(rid, ConstVal::Int(Int::zero()), f_int.clone(), sp)
        .ok()?;
    let (_, has) = b
        .emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool.clone(), sp)
        .ok()?;
    let (_, init) = b
        .emit_prim(rid, PrimOp::ArrayMake, &[], f_arr.clone(), sp)
        .ok()?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[]).ok()?;
    b.set_region_results(eb, &[init]).ok()?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[]).ok()?;
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int.clone()), ParamSpec::new(f_arr.clone())],
        )
        .ok()?;
    let (_, x) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int.clone(), sp)
        .ok()?;
    let (_, c2) = b
        .emit_const(tb, ConstVal::Int(Int::from(2)), f_int.clone(), sp)
        .ok()?;
    let (_, y) = b
        .emit_prim(tb, PrimOp::Mul, &[x, c2], f_int.clone(), sp)
        .ok()?;
    let (_, pushed) = b
        .emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr.clone(), sp)
        .ok()?;
    let (_, one) = b
        .emit_const(tb, ConstVal::Int(Int::one()), f_int.clone(), sp)
        .ok()?;
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int.clone(), sp)
        .ok()?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool, sp).ok()?;
    b.set_region_results(tb, &[cont, ni, pushed]).ok()?;
    let (_, touts) = b
        .emit_theta(lb, tb, &[zero, init], &[f_int, f_arr.clone()], sp)
        .ok()?;
    b.set_region_results(lb, &[touts[1]]).ok()?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr], sp).ok()?;
    Some(gouts[0])
}

fn emit_bench_fold_stage(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    sp: Span,
) -> Option<ValueId> {
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let (_, len) = b
        .emit_prim(rid, PrimOp::ArrayLen, &[src], f_int.clone(), sp)
        .ok()?;
    let (_, zero) = b
        .emit_const(rid, ConstVal::Int(Int::zero()), f_int.clone(), sp)
        .ok()?;
    let (_, has) = b
        .emit_prim(rid, PrimOp::Lt, &[zero, len], f_bool.clone(), sp)
        .ok()?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[]).ok()?;
    b.set_region_results(eb, &[zero]).ok()?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[]).ok()?;
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int.clone()), ParamSpec::new(f_int.clone())],
        )
        .ok()?;
    let (_, x) = b
        .emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int.clone(), sp)
        .ok()?;
    let (_, acc) = b
        .emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int.clone(), sp)
        .ok()?;
    let (_, one) = b
        .emit_const(tb, ConstVal::Int(Int::one()), f_int.clone(), sp)
        .ok()?;
    let (_, ni) = b
        .emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int.clone(), sp)
        .ok()?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool, sp).ok()?;
    b.set_region_results(tb, &[cont, ni, acc]).ok()?;
    let (_, touts) = b
        .emit_theta(lb, tb, &[zero, zero], &[f_int.clone(), f_int.clone()], sp)
        .ok()?;
    b.set_region_results(lb, &[touts[1]]).ok()?;
    let (_, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int], sp).ok()?;
    Some(gouts[0])
}

fn build_multi_pipeline_fixture(n: usize) -> FuseBenchFixture {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let Ok((fid, root, ps)) = b.begin_function(
        interner.intern("bench_fuse"),
        &[ParamSpec::new(f_arr), ParamSpec::new(f_int.clone())],
        true,
        sp,
    ) else {
        return FuseBenchFixture {
            module: ZirModule::new(),
            interner,
            config: FuseConfig::release(),
        };
    };
    b.set_entry(fid);
    let mut total = ps[1];
    for _ in 0..n {
        if let Some(m1) = emit_bench_map_stage(&mut b, root, ps[0], sp)
            && let Some(m2) = emit_bench_map_stage(&mut b, root, m1, sp)
            && let Some(s1) = emit_bench_fold_stage(&mut b, root, m2, sp)
            && let Ok((_, next_tot)) =
                b.emit_prim(root, PrimOp::Add, &[total, s1], f_int.clone(), sp)
        {
            total = next_tot;
        }
    }
    let _ = b.set_region_results(root, &[total]);
    let mut config = FuseConfig::release();
    config.enable_horizontal = false;
    config.max_fusions = n.saturating_mul(8).max(4_096);
    FuseBenchFixture {
        module: b.finish(),
        interner,
        config,
    }
}

fn bench_weld_fuse_linear() -> Result<(), BenchError> {
    let sanity = build_multi_pipeline_fixture(4);
    let sanity_res = fuse_module(&sanity.module, &sanity.interner, &sanity.config);
    assert!(sanity_res.is_ok(), "sanity fusion failed: {sanity_res:?}");
    if let Ok(res) = sanity_res {
        assert!(validate_verify_cert(&res.cert).is_ok());
        assert_eq!(res.stats.fusions_applied, 4);
        assert_eq!(res.stats.deforested_intermediates, 8);
    }

    let report = check_scaling(
        "zed_opt_weld_fuse_vertical_pipelines",
        16,
        3,
        build_multi_pipeline_fixture,
        |fix| {
            let res = fuse_module(&fix.module, &fix.interner, &fix.config);
            black_box(
                res.map(|r| (r.stats.fusions_applied, r.cert.steps.len()))
                    .ok(),
            );
        },
    )?;
    assert_linear_scaling(&report, BytesExpectation::MustAllocate)
}

fn build_horizontal_cluster_fixture(k: usize) -> FuseBenchFixture {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let Ok((fid, root, ps)) = b.begin_function(
        interner.intern("bench_horiz_fuse"),
        &[ParamSpec::new(f_arr), ParamSpec::new(f_int.clone())],
        true,
        sp,
    ) else {
        return FuseBenchFixture {
            module: ZirModule::new(),
            interner,
            config: FuseConfig::release(),
        };
    };
    b.set_entry(fid);
    // Emit `k` sibling fold loops over the SAME root source `ps[0]` with zero barriers
    // between them so all `k` loops coalesce into a single horizontal cluster in one sweep.
    let mut loop_outs = Vec::with_capacity(k);
    for _ in 0..k {
        if let Some(s) = emit_bench_fold_stage(&mut b, root, ps[0], sp) {
            loop_outs.push(s);
        }
    }
    let mut total = ps[1];
    for s in loop_outs {
        if let Ok((_, next_tot)) = b.emit_prim(root, PrimOp::Add, &[total, s], f_int.clone(), sp) {
            total = next_tot;
        }
    }
    let _ = b.set_region_results(root, &[total]);
    let mut config = FuseConfig::release();
    config.enable_horizontal = true;
    config.max_fusions = k.saturating_mul(8).max(4_096);
    FuseBenchFixture {
        module: b.finish(),
        interner,
        config,
    }
}

fn bench_weld_fuse_horizontal_linear() -> Result<(), BenchError> {
    let sanity = build_horizontal_cluster_fixture(8);
    let sanity_res = fuse_module(&sanity.module, &sanity.interner, &sanity.config);
    assert!(
        sanity_res.is_ok(),
        "horizontal sanity fusion failed: {sanity_res:?}"
    );
    if let Ok(res) = sanity_res {
        assert!(validate_verify_cert(&res.cert).is_ok());
        assert_eq!(res.stats.horizontal_fusions, 1);
        assert_eq!(res.stats.fusions_applied, 1);
    }

    let report = check_scaling(
        "zed_opt_weld_fuse_horizontal_cluster",
        16,
        3,
        build_horizontal_cluster_fixture,
        |fix| {
            let res = fuse_module(&fix.module, &fix.interner, &fix.config);
            black_box(
                res.map(|r| (r.stats.horizontal_fusions, r.cert.steps.len()))
                    .ok(),
            );
        },
    )?;
    assert_linear_scaling(&report, BytesExpectation::MustAllocate)
}

fn bench_quadratic_negative_control() -> Result<(), BenchError> {
    let result = check_scaling(
        "zed_opt_weld_fuse_negative_control_quadratic",
        128,
        3,
        |n| (0..n).map(|i| i as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc);
        },
    );
    let rejected = match result {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => ratio >= zed_benchkit::HARD_LIMIT_RATIO,
        Ok(report) => {
            report
                .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
                .is_err()
                || report.work_ratio >= zed_benchkit::HARD_LIMIT_RATIO
        }
        Err(other) => return Err(other),
    };
    assert!(
        rejected,
        "negative control MUST reject O(n^2) quadratic workload"
    );
    Ok(())
}

#[test]
fn weld_fuse_pmu_scaling_suite() -> Result<(), BenchError> {
    bench_weld_fuse_linear()?;
    bench_weld_fuse_horizontal_linear()?;
    bench_quadratic_negative_control()?;
    Ok(())
}
