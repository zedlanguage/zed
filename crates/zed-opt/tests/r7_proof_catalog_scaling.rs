//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R7-00/zed-trivial-proofs`
//! (`crates/zed-opt/src/proof_catalog`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Runs sequentially in a single `#[test]` entry point so [`CountingAllocator`]
//! has zero cross-thread contamination, uses borrowed fixtures (`check_scaling`)
//! with ZERO setup or fixture-teardown (`Drop`) noise inside measured closures,
//! and verifies:
//! 1. `analyze_ddg_proof_unlocks` (`O(V + E)` with `zed_ds::tarjan_scc`) over
//!    `N = 256 -> 2,048` DDG ranks + hyperplane witnesses + bounded lookback sites (`MustAllocate`),
//! 2. `O(N)` zero-allocation `classify_niche_unboxing` sweep over `N = 2,048 -> 16,384`
//!    types/domains (`ExpectZero` `0 -> 0 B`),
//! 3. `O(1)` zero-allocation `unlock_entry` + `has_proof_unlock_for_pass` catalog lookup
//!    (`Sublinear <= 1.5x`, `ExpectZero` `0 -> 0 B`),
//! 4. Explicit quadratic (`WorkLimitExceeded`) & `ExpectZero` (`UnexpectedAllocation`)
//!    negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::proof_catalog::{
    ALL_OPTIMIZATION_UNLOCKS, NicheContext, analyze_ddg_proof_unlocks, classify_niche_unboxing,
    has_proof_unlock_for_pass, unlock_entry,
};
use zed_opt::strategy::ALL_CLASSICAL_PASSES;
use zed_span::Span;
use zed_verify::{DisjointWriteWitness, HyperplaneWitness, TraceOrderCert};
use zed_zir::{
    ConstVal, DdgEdgeRank, DomainSummary, EdgeFact, FrameAccessKind, FrameAccessSite,
    FrameBoundsProof, FrameVarWindowSpec, FrameWindowPlan, IntInterval, ModuleBuilder, ParamSpec,
    RegionKind, ThetaRetentionSpec, ThetaStepCountSpec, ValueDdgRank, VersionRank, ZirModule,
    ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct DdgBenchFixture {
    module: ZirModule,
    cert: TraceOrderCert,
}

fn build_ddg_bench_fixture(n: usize) -> DdgBenchFixture {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let Ok((region, params)) = b.create_region(
        RegionKind::Function,
        &[ParamSpec {
            fact: EdgeFact::typed(ZirType::Int),
            name: None,
        }],
    ) else {
        return DdgBenchFixture {
            module: ZirModule::new(),
            cert: TraceOrderCert::new(Digest::ZERO, Vec::new(), Vec::new(), Vec::new()),
        };
    };
    let root_param = params[0];
    let mut ranks = Vec::with_capacity(n);
    let mut disjoint_witnesses = Vec::with_capacity(n / 4 + 1);
    let mut hp_witnesses = Vec::with_capacity(n / 8 + 1);
    let mut sites = Vec::with_capacity(n / 4 + 1);
    let mut prev_val = root_param;

    let mut step = 1u64;
    for i in 0..n {
        let vid = if i == 0 {
            root_param
        } else if i % 8 == 7 || i % 4 == 2 {
            let Ok((body, body_params)) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec {
                    fact: EdgeFact::typed(ZirType::Int),
                    name: None,
                }],
            ) else {
                break;
            };
            let Ok((_, cond)) = b.emit_const(
                body,
                ConstVal::Bool(false),
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            ) else {
                break;
            };
            let _ = b.set_region_results(body, &[cond, body_params[0]]);
            let Ok((_, outs)) = b.emit_theta(
                region,
                body,
                &[root_param],
                &[EdgeFact::typed(ZirType::Int)],
                Span::synthetic(),
            ) else {
                break;
            };
            step += 1;
            ranks.push(ValueDdgRank::new(
                body_params[0],
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, step),
            ));
            ranks.push(ValueDdgRank::new(
                cond,
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, step),
            ));
            outs[0]
        } else {
            let Ok((_, v)) = b.emit_const(
                region,
                ConstVal::Int(Int::from(i as i64)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            ) else {
                break;
            };
            v
        };
        let src = if i == 0 { None } else { Some(prev_val) };
        prev_val = vid;

        let rank = if i % 8 == 7 {
            let sid = u32::try_from(i / 8).unwrap_or(u32::MAX);
            hp_witnesses.push(HyperplaneWitness {
                schedule_id: sid,
                target_value: vid,
                region,
                normal: vec![1, 1],
                deps: vec![vec![1, 0], vec![0, 1]],
            });
            DdgEdgeRank::Tier3Hyperplane { schedule_id: sid }
        } else if i % 4 == 2 {
            let wid = u32::try_from(i).unwrap_or(u32::MAX);
            disjoint_witnesses.push(DisjointWriteWitness {
                witness_id: wid,
                target_value: vid,
                region,
                partition_keys: vec![0, 1],
            });
            DdgEdgeRank::Tier2DisjointWrite { witness_id: wid }
        } else {
            DdgEdgeRank::Tier1Static
        };
        step += 1;
        ranks.push(ValueDdgRank::new(vid, src, rank, VersionRank::new(0, step)));
        if i % 4 == 0 {
            sites.push(FrameAccessSite {
                var_slot: 0,
                kind: FrameAccessKind::DynamicLookback { max_window: 3 },
                bounds: FrameBoundsProof::StaticallyProved,
                min_step_at_site: 4,
                span: Span::synthetic(),
            });
        }
    }

    let _ = b.set_region_results(region, &[prev_val]);
    if let Ok(fid) = b.add_function(
        interner.intern("bench_ddg"),
        region,
        true,
        Span::synthetic(),
    ) {
        b.set_entry(fid);
    }
    let mut module = b.finish();
    module.ddg_ranks = ranks;
    module.frame_plans.push(FrameWindowPlan {
        vars: vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 4,
            retention: ThetaRetentionSpec::FixedRing(4),
            sentinel_depth: 4,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        step_count: ThetaStepCountSpec::ExactConst(n as u64),
        demanded_bound: Some(4),
        has_break_checkpoints: false,
        access_sites: sites,
        digest: Digest::ZERO,
        span: Span::synthetic(),
    });

    let cert = TraceOrderCert::new(Digest::ZERO, disjoint_witnesses, hp_witnesses, Vec::new());
    DdgBenchFixture { module, cert }
}

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    println!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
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

fn assert_constant(report: &ScalingReport) -> Result<(), BenchError> {
    println!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

struct NicheSweepFixture {
    n: usize,
    types: [ZirType; 4],
    nonneg_dom: DomainSummary,
}

fn build_niche_fixture(n: usize) -> NicheSweepFixture {
    let a1 = ZirType::Atom(Some(SymId(1)));
    let a2 = ZirType::Atom(Some(SymId(2)));
    NicheSweepFixture {
        n,
        types: [
            ZirType::Union(vec![ZirType::Int, a1.clone(), a2.clone()]),
            ZirType::Union(vec![ZirType::Str, a1.clone(), a2]),
            ZirType::Union(vec![ZirType::F64, a1]),
            ZirType::Int,
        ],
        nonneg_dom: DomainSummary::from_interval(IntInterval::closed(
            Int::from(0),
            Int::from(i64::MAX),
        )),
    }
}

#[test]
fn r7_proof_catalog_pmu_scaling_suite() -> BenchRes {
    // Upfront correctness & non-triviality validation outside all timed regions.
    let probe = build_ddg_bench_fixture(32);
    let probe_rep = analyze_ddg_proof_unlocks(&probe.module, Some(&probe.cert))?;
    assert!(probe_rep.alias_free_vectorize_eligible);
    assert_eq!(probe_rep.hyperplane_unlocks.len(), 4);
    assert_eq!(probe_rep.bounded_lookback_unlocks.len(), 8);

    // 1. O(V + E) DDG proof-unlock analyzer (borrowed fixture, MustAllocate).
    let r_ddg = check_scaling(
        "proof_catalog_analyze_ddg_unlocks_256_to_2048",
        256,
        8,
        build_ddg_bench_fixture,
        |fix| {
            let res = analyze_ddg_proof_unlocks(&fix.module, Some(&fix.cert));
            assert!(res.is_ok());
            black_box(res.ok())
        },
    )?;
    assert_linear(&r_ddg, BytesExpectation::MustAllocate)?;

    // 2. O(N) zero-allocation niche classification sweep (ExpectZero 0 -> 0 B).
    let r_niche = check_scaling(
        "proof_catalog_niche_classify_zero_alloc_2048_to_16384",
        2_048,
        8,
        build_niche_fixture,
        |fix| {
            let ctx = NicheContext {
                non_nan_proved: true,
                sole_singleton_wrapper: false,
            };
            let mut acc = 0u64;
            for i in 0..fix.n {
                let ty = &fix.types[i & 3];
                let dom = if (i & 3) == 0 {
                    Some(&fix.nonneg_dom)
                } else {
                    None
                };
                let p = classify_niche_unboxing(ty, dom, ctx);
                acc = acc
                    .wrapping_add(u64::from(p.kind.tag()))
                    .wrapping_add(u64::from(p.register_bytes));
            }
            black_box(acc)
        },
    )?;
    assert_linear(&r_niche, BytesExpectation::ExpectZero)?;

    // 3. O(1) zero-allocation catalog lookup independent of DDG size (<= 1.5x, ExpectZero).
    let r_o1 = check_scaling(
        "proof_catalog_unlock_entry_o1_lookup_1024_to_8192",
        1_024,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for step in 0..256usize {
                let u = ALL_OPTIMIZATION_UNLOCKS[(n + step) % ALL_OPTIMIZATION_UNLOCKS.len()];
                let cp = ALL_CLASSICAL_PASSES[(n + step * 3) % ALL_CLASSICAL_PASSES.len()];
                let e = unlock_entry(u);
                acc = acc
                    .wrapping_add(u64::from(e.primary_proof.tag()))
                    .wrapping_add(u64::from(e.zed_cost.tag()))
                    .wrapping_add(u64::from(has_proof_unlock_for_pass(cp)));
            }
            black_box(acc)
        },
    )?;
    assert_constant(&r_o1)?;

    // 4. Negative control A: quadratic loop MUST fail with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_proof_catalog",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 5. Negative control B: allocating closure MUST fail ExpectZero with UnexpectedAllocation.
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_proof_catalog",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
