//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R7-02b/place-solver`
//! Dual-Strategy Lowering & Safe Niche Unboxing (`crates/zed-codegen/src/abi_dual`,
//! `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Uses borrowed pre-built fixtures (`check_scaling`) with ZERO setup/teardown
//! noise inside measured closures and verifies:
//! 1. `O(V + E)` `plan_module_dual_lowering` + `verify_dual_lowering_plan` (`64 -> 512` funcs, `MustAllocate`),
//! 2. `O(N)` zero-allocation batch `encode_niche_word` + `decode_niche_word` (`1,024 -> 8,192` words, `ExpectZero`),
//! 3. `O(1)` zero-allocation `classify_dual_niche` (`<= 1.5x`, `ExpectZero` `0 -> 0 B`),
//! 4. Quadratic (`WorkLimitExceeded`) & `ExpectZero` (`UnexpectedAllocation`) negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::abi_dual::{
    BuildProfile, DualLoweringConfig, DualNicheContext, DualNichePlan, TaggedWord,
    classify_dual_niche, decode_niche_word, encode_niche_word, plan_module_dual_lowering,
    verify_dual_lowering_plan,
};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, RegionKind,
    ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct DualModuleFixture {
    module: ZirModule,
    config: DualLoweringConfig,
}

fn build_dual_module_fixture(n_funcs: usize) -> DualModuleFixture {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let dom = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(100_000)));
    let u_i64 = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(SymId(4)))]);
    let u_ptr = ZirType::Union(vec![ZirType::Str, ZirType::Atom(Some(SymId(4)))]);
    let mut cfg = DualLoweringConfig::new(BuildProfile::Fast);
    for idx in 0..n_funcs {
        let Ok((reg, _)) = b.create_region(
            RegionKind::Function,
            &[ParamSpec {
                fact: EdgeFact::typed(ZirType::Str),
                name: None,
            }],
        ) else {
            break;
        };
        let Ok((_, v0)) = b.emit_const(
            reg,
            ConstVal::Int(Int::from(idx as i64)),
            EdgeFact::typed(u_i64.clone()).with_domain(dom.clone()),
            Span::synthetic(),
        ) else {
            break;
        };
        let Ok((_, _v1)) = b.emit_const(
            reg,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(u_ptr.clone()),
            Span::synthetic(),
        ) else {
            break;
        };
        let _ = b.set_region_results(reg, &[v0]);
        let name = interner.intern(&format!("f_{idx}"));
        if let Ok(fid) = b.add_function(name, reg, true, Span::synthetic()) {
            if idx % 2 == 0 {
                cfg.polymorphic_funcs.insert(fid);
            }
            if idx == 0 {
                b.set_entry(fid);
            }
        }
    }
    DualModuleFixture {
        module: b.finish(),
        config: cfg,
    }
}

struct NicheBatchFixture {
    plan_i64: DualNichePlan,
    plan_ptr: DualNichePlan,
    words_i64: Vec<TaggedWord>,
    words_ptr: Vec<TaggedWord>,
}

fn build_niche_batch_fixture(n: usize) -> NicheBatchFixture {
    let dom = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(i64::MAX)));
    let plan_i64 = classify_dual_niche(
        &ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(SymId(4))),
            ZirType::Atom(Some(SymId(8))),
        ]),
        Some(&dom),
        DualNicheContext::default(),
    );
    let plan_ptr = classify_dual_niche(
        &ZirType::Union(vec![
            ZirType::Str,
            ZirType::Atom(Some(SymId(4))),
            ZirType::Atom(Some(SymId(8))),
        ]),
        None,
        DualNicheContext::default(),
    );
    let mut words_i64 = Vec::with_capacity(n);
    let mut words_ptr = Vec::with_capacity(n);
    for i in 0..n {
        if i % 4 == 0 {
            let aid = if i % 8 == 0 { 4 } else { 8 };
            words_i64.push(TaggedWord::atom(aid));
            words_ptr.push(TaggedWord::atom(aid));
        } else {
            words_i64.push(TaggedWord::int(i as i64));
            words_ptr.push(TaggedWord::heap_ptr(((i as u64) + 1) * 16));
        }
    }
    NicheBatchFixture {
        plan_i64,
        plan_ptr,
        words_i64,
        words_ptr,
    }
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

#[test]
fn r7_abi_dual_pmu_scaling_and_negative_controls() -> BenchRes {
    // 1. O(V + E) Dual-Strategy module planning + verification (64 -> 512 funcs).
    let probe = build_dual_module_fixture(4);
    let probe_plan = plan_module_dual_lowering(&probe.module, &probe.config)?;
    verify_dual_lowering_plan(&probe.module, &probe_plan, &probe.config)?;
    let r_plan = check_scaling(
        "abi_dual_module_plan_64_to_512",
        64,
        8,
        build_dual_module_fixture,
        |fix| {
            let plan = plan_module_dual_lowering(&fix.module, &fix.config);
            assert!(plan.is_ok());
            if let Ok(ref p) = plan {
                assert!(verify_dual_lowering_plan(&fix.module, p, &fix.config).is_ok());
            }
            black_box(plan)
        },
    )?;
    assert_linear(&r_plan, BytesExpectation::MustAllocate)?;

    // 2. O(N) zero-allocation batch niche encode/decode round-trip (1,024 -> 8,192 words).
    let r_codec = check_scaling(
        "abi_dual_niche_codec_zero_alloc_1024_to_8192",
        1_024,
        8,
        build_niche_batch_fixture,
        |fix| {
            let mut acc = 0u64;
            for (&wi, &wp) in fix.words_i64.iter().zip(fix.words_ptr.iter()) {
                if let Ok(ri) = encode_niche_word(&fix.plan_i64, wi)
                    && let Ok(di) = decode_niche_word(&fix.plan_i64, ri)
                {
                    acc = acc.wrapping_add(di.payload);
                }
                if let Ok(rp) = encode_niche_word(&fix.plan_ptr, wp)
                    && let Ok(dp) = decode_niche_word(&fix.plan_ptr, rp)
                {
                    acc = acc.wrapping_add(dp.payload);
                }
            }
            black_box(acc)
        },
    )?;
    assert_linear(&r_codec, BytesExpectation::ExpectZero)?;

    // 3. O(1) zero-allocation safe niche classification (`<= 1.5x`, `ExpectZero` 0 -> 0 B).
    let r_o1 = check_scaling(
        "abi_dual_classify_niche_o1_zero_alloc",
        1_024,
        8,
        |n| {
            let dom = DomainSummary::from_interval(IntInterval::closed(
                Int::from(0),
                Int::from(n as i64),
            ));
            let ty = ZirType::Union(vec![
                ZirType::Int,
                ZirType::Atom(Some(SymId(4))),
                ZirType::Atom(Some(SymId(7))),
            ]);
            (ty, dom)
        },
        |(ty, dom)| {
            let mut acc = 0u64;
            for _ in 0..256 {
                let p = classify_dual_niche(ty, Some(dom), DualNicheContext::default());
                acc = acc.wrapping_add(u64::from(p.register_bytes));
            }
            black_box(acc)
        },
    )?;
    assert_constant(&r_o1)?;

    // 4. Negative controls: quadratic & unexpected allocation under ExpectZero.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_abi_dual",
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

    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_abi_dual",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
