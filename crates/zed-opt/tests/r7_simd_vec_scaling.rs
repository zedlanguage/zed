//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R7-02b/simd-vec` planners
//! (`crates/zed-opt/src/vectorize`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Uses borrowed fixtures (`check_scaling`) with ZERO setup/teardown noise inside
//! measured closures and verifies:
//! 1. `O(V + E)` `plan_module_loop_vectorization` (`64 -> 512` `Theta` loops, `MustAllocate`),
//! 2. `O(V + E)` `plan_module_slp_packs` (`64 -> 512` 4-lane straight-line packs, `MustAllocate`),
//! 3. `O(1)` zero-allocation `FastDivPlan::compute` + `tile_middle_unswitch_boundaries` (`<= 1.5x`, `ExpectZero` `0 -> 0 B`),
//! 4. Quadratic (`WorkLimitExceeded`) & `ExpectZero` (`UnexpectedAllocation`) negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::vectorize::{
    FastDivPlan, SimdElemKind, SimdTargetSpec, plan_module_loop_vectorization,
    plan_module_slp_packs, tile_middle_unswitch_boundaries,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind,
    ValueDdgRank, VersionRank, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn build_loop_module(n_loops: usize) -> ZirModule {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let Ok((fn_reg, fn_params)) = b.create_region(
        RegionKind::Function,
        &[ParamSpec {
            fact: EdgeFact::typed(ZirType::Int),
            name: None,
        }],
    ) else {
        return ZirModule::new();
    };
    let init = fn_params[0];
    let mut cur = init;
    let mut ranked = Vec::with_capacity(n_loops);
    for idx in 0..n_loops {
        let Ok((body, body_params)) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec {
                fact: EdgeFact::typed(ZirType::Int),
                name: None,
            }],
        ) else {
            return ZirModule::new();
        };
        let Ok((_, c1)) = b.emit_const(
            body,
            ConstVal::Int(Int::from(1i64)),
            EdgeFact::typed(ZirType::Int),
            Span::synthetic(),
        ) else {
            return ZirModule::new();
        };
        let Ok((_, outs)) = b.emit_node(
            body,
            NodeKind::Prim(PrimOp::Add),
            &[body_params[0], c1],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        ) else {
            return ZirModule::new();
        };
        let Ok((_, cf)) = b.emit_const(
            body,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        ) else {
            return ZirModule::new();
        };
        let _ = b.set_region_results(body, &[cf, outs[0]]);
        let Ok((_, t_outs)) = b.emit_node(
            fn_reg,
            NodeKind::Theta { body },
            &[cur],
            &[EdgeFact::typed(ZirType::Int)],
            Span::synthetic(),
        ) else {
            return ZirModule::new();
        };
        let prev = cur;
        cur = t_outs[0];
        ranked.push((body_params[0], c1, outs[0], cf, cur, prev, idx as u64));
    }
    let _ = b.set_region_results(fn_reg, &[cur]);
    if let Ok(fid) = b.add_function(
        interner.intern("bench_loops"),
        fn_reg,
        true,
        Span::synthetic(),
    ) {
        b.set_entry(fid);
    }
    let mut m = b.finish();
    m.ddg_ranks.push(ValueDdgRank::new(
        init,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    ));
    for (bp, c1, add_o, cf, tv, prev, idx) in ranked {
        let base = idx * 4 + 1;
        m.ddg_ranks.extend([
            ValueDdgRank::new(
                bp,
                Some(prev),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, base),
            ),
            ValueDdgRank::new(
                c1,
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, base),
            ),
            ValueDdgRank::new(
                cf,
                None,
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, base),
            ),
            ValueDdgRank::new(
                add_o,
                Some(bp),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, base + 1),
            ),
            ValueDdgRank::new(
                tv,
                Some(add_o),
                DdgEdgeRank::Tier1Static,
                VersionRank::new(0, base + 2),
            ),
        ]);
    }
    m
}

fn build_slp_module(n_packs: usize) -> ZirModule {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let Ok((r, params)) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec {
                fact: EdgeFact::typed(ZirType::F64),
                name: None,
            },
            ParamSpec {
                fact: EdgeFact::typed(ZirType::F64),
                name: None,
            },
        ],
    ) else {
        return ZirModule::new();
    };
    let (x, y) = (params[0], params[1]);
    let mut last = x;
    for _ in 0..n_packs {
        let mut group = [x; 4];
        for slot in &mut group {
            if let Ok((_, outs)) = b.emit_node(
                r,
                NodeKind::Prim(PrimOp::Add),
                &[last, y],
                &[EdgeFact::typed(ZirType::F64)],
                Span::synthetic(),
            ) {
                *slot = outs[0];
            }
        }
        last = group[0];
    }
    let _ = b.set_region_results(r, &[last]);
    if let Ok(fid) = b.add_function(interner.intern("bench_slp"), r, true, Span::synthetic()) {
        b.set_entry(fid);
    }
    b.finish()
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
fn r7_opt_simd_vec_pmu_scaling_suite() -> BenchRes {
    let avx512 = SimdTargetSpec::avx512_evl();

    // 1. O(V + E) loop vectorization planner (borrowed module, MustAllocate).
    let r_loop = check_scaling(
        "opt_loop_vectorize_plan_64_to_512",
        64,
        8,
        build_loop_module,
        |m| {
            let plan = plan_module_loop_vectorization(m, None, avx512, SimdElemKind::F64, false);
            assert!(plan.as_ref().is_ok_and(|p| p.vectorized_loops.len() >= 64));
            black_box(plan.ok())
        },
    )?;
    assert_linear(&r_loop, BytesExpectation::MustAllocate)?;

    // 2. O(V + E) SLP pack planner (borrowed module, MustAllocate).
    let r_slp = check_scaling(
        "opt_slp_pack_plan_64_to_512",
        64,
        8,
        build_slp_module,
        |m| {
            let plan = plan_module_slp_packs(m, avx512, false);
            assert!(plan.as_ref().is_ok_and(|p| p.packs.len() >= 64));
            black_box(plan.ok())
        },
    )?;
    assert_linear(&r_slp, BytesExpectation::MustAllocate)?;

    // 3. O(1) zero-allocation FastDivPlan::compute + tile_middle_unswitch_boundaries (<= 1.5x, ExpectZero).
    let r_o1 = check_scaling(
        "opt_fastdiv_and_unswitch_o1_zero_alloc_1024_to_8192",
        1_024,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for step in 0..256usize {
                let d = ((n + step) as i64) * 2 + 3;
                let fd = FastDivPlan::compute(d);
                let regions = tile_middle_unswitch_boundaries(n + step, 1, 1, 8);
                if let (Ok(p), Ok(r)) = (fd, regions) {
                    acc = acc
                        .wrapping_add(p.magic_mul)
                        .wrapping_add(r.interior_vec_end as u64);
                }
            }
            black_box(acc)
        },
    )?;
    assert_constant(&r_o1)?;

    // 4. Negative controls (quadratic & ExpectZero violation).
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_opt_simd_vec",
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
        "neg_ctrl_alloc_under_expect_zero_opt_simd_vec",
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
