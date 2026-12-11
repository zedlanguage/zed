//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for Phase C
//! `zed-opt` algorithmic complexity fixes:
//! - E2: `emit_egraph_cert_for_extracted` over wide `AcMulti` operands (`O(k)` bucketing)
//! - O6: `plan_placement` over `n` antichain levels with large `cpu_workers` (`4096`),
//!   previously `O(L * cpu_workers)` instead of `O(L * min(cpu_workers, width))`

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::egraph::cert::{CertEmitConfig, emit_egraph_cert_for_extracted};
use zed_opt::egraph::{
    DefaultCostModel, EAcOp, EClassId, EGraph, ENode, ExtractConfig, ExtractedDag, ProofLawSet,
    extract_acyclic, standard_algebraic_rules,
};
use zed_opt::placement::{PlacementConfig, PlacementProfile, plan_placement};
use zed_span::Span;
use zed_zir::{
    ConstVal, CostHint, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ValueDdgRank,
    VersionRank, ZirError, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn assert_linear(report: &ScalingReport, allow_hard_cap: bool) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    let limit = if allow_hard_cap {
        HARD_LIMIT_RATIO
    } else {
        PREFERRED_RATIO
    };
    assert!(
        report.work_ratio <= limit,
        "{} work_ratio {:.2}x exceeded {:.1}x",
        report.name,
        report.work_ratio,
        limit,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report.bytes_ratio.ok_or("expected bytes ratio")?;
    assert!(
        br <= limit,
        "{} bytes_ratio {:.2}x exceeded {:.1}x",
        report.name,
        br,
        limit,
    );
    Ok(())
}

struct WideAcFixture {
    eg: EGraph,
    root: EClassId,
    extracted: ExtractedDag,
}

fn build_wide_ac_fixture(n: usize) -> Result<WideAcFixture, Box<dyn Error>> {
    let mut eg = EGraph::new();
    let mut args = Vec::with_capacity(n);
    for i in 0..n {
        let v = eg.add(ENode::Var(i as u32))?;
        args.push(v);
    }
    let root = eg.add(ENode::AcMulti(EAcOp::Add, args))?;
    eg.rebuild()?;
    let extracted = extract_acyclic(
        &eg,
        root,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    Ok(WideAcFixture {
        eg,
        root,
        extracted,
    })
}

#[test]
fn e2_emit_egraph_cert_wide_ac_multi_linear() -> TestRes {
    let rules = standard_algebraic_rules();
    let cfg = CertEmitConfig::from_law_set(ProofLawSet::EXACT_DEFAULT);
    let report = check_scaling(
        "e2_emit_egraph_cert_wide_ac",
        64,
        RUNS,
        build_wide_ac_fixture,
        |res| {
            let fx = res.as_ref().ok()?;
            emit_egraph_cert_for_extracted(
                black_box(&fx.eg),
                fx.root,
                black_box(&fx.extracted),
                &rules,
                &cfg,
            )
            .ok()
        },
    )?;
    assert_linear(&report, true)
}

struct HighWorkerPlaceFixture {
    module: ZirModule,
    config: PlacementConfig,
}

fn build_high_worker_place_fixture(n_layers: usize) -> Result<HighWorkerPlaceFixture, ZirError> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (reg, params) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(
            EdgeFact::typed(ZirType::Int).with_cost(CostHint::Constant(50)),
        )],
    )?;
    let mut prev = [params[0]; 2];
    let mut ranks = Vec::with_capacity(n_layers * 2 + 1);
    ranks.push(ValueDdgRank::new(
        params[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    for layer in 0..n_layers {
        let mut next = [params[0]; 2];
        for lane in 0..2usize {
            let fact = EdgeFact::typed(ZirType::Int).with_cost(CostHint::Bounded {
                work: 500,
                alloc_bytes: 256,
            });
            let (_, v) = b.emit_const(
                reg,
                ConstVal::Int(Int::from((layer * 2 + lane) as i64)),
                fact,
                Span::synthetic(),
            )?;
            next[lane] = v;
            ranks.push(ValueDdgRank::new(
                v,
                Some(prev[lane]),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, (layer as u64) + 1),
            ));
        }
        prev = next;
    }
    b.set_region_results(reg, &[prev[0]])?;
    let fid = b.add_function(
        interner.intern("high_workers"),
        reg,
        true,
        Span::synthetic(),
    )?;
    b.set_entry(fid);
    let mut module = b.finish();
    module.ddg_ranks = ranks;
    let config = PlacementConfig::new(PlacementProfile::multicore_cpu(4_096));
    Ok(HighWorkerPlaceFixture { module, config })
}

#[test]
fn o6_placement_high_cpu_workers_linear() -> TestRes {
    let report = check_scaling(
        "o6_placement_high_cpu_workers",
        64,
        RUNS,
        build_high_worker_place_fixture,
        |res| {
            let fx = res.as_ref().ok()?;
            plan_placement(black_box(&fx.module), None, &fx.config).ok()
        },
    )?;
    assert_linear(&report, false)
}

#[test]
fn negative_control_quadratic_rejected() -> TestRes {
    let quad = check_scaling(
        "neg_opt_phase_c_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * 19 + j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
