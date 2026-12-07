#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and `3/3` negative
//! controls for pipeline-wide IR reachability and post-specialization
//! tree-shaking (`R9-04b/tree-shake-pipeline-cg`).

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::elab::reach::ElabReachRoots;
use zed_check::{TypedUnit, check_module_source, compute_live_top_decls};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::ResolvedUnit;
use zed_span::{FileId, Span};
use zed_stage::{
    ResidualZir, TreeShakeRoots, TreeShakeStats, build_residual_zir, shake_residual_zir,
};
use zed_syntax::ParseOutput;
use zed_zir::{ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, ZirType};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct ElabReachFixture {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    typed: TypedUnit,
    interner: Interner,
    expected_live: usize,
    expected_skipped: usize,
}

fn build_elab_reach_fixture(n: usize) -> ElabReachFixture {
    let mut src = String::with_capacity(n * 160);
    for i in 0..n {
        if i == 0 {
            src.push_str("local live_0(x: int) -> int = x + 1;\n");
        } else {
            let prev = i - 1;
            src.push_str(&format!(
                "local live_{i}(x: int) -> int = live_{prev}(x) + 1;\n"
            ));
        }
    }
    for i in 0..n {
        src.push_str(&format!("local _dead_{i}(x: int) -> int = x + {i};\n"));
    }
    for i in 0..n {
        if i == 0 {
            src.push_str("local dbranch_0(x: int) -> int = x * 2;\n");
        } else {
            let prev = i - 1;
            src.push_str(&format!(
                "local dbranch_{i}(x: int) -> int = dbranch_{prev}(x) + 2;\n"
            ));
        }
    }
    let last = n - 1;
    src.push_str(&format!(
        "main() -> int = if false {{ dbranch_{last}(1) }} else {{ live_{last}(0) }};\n"
    ));

    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty() && resolved.errors.is_empty() && !typed.has_errors());
    ElabReachFixture {
        parsed,
        resolved,
        typed,
        interner,
        expected_live: n + 1,
        expected_skipped: 2 * n,
    }
}

struct StageShakeFixture {
    residual: Option<ResidualZir>,
    roots: TreeShakeRoots,
    live_expected: usize,
    dead_expected: usize,
}

fn append_chain(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    prefix: &str,
    n: usize,
) -> Option<FuncId> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut prev: Option<FuncId> = None;
    for i in 0..n {
        let name = interner.intern(&format!("{prefix}_{i}"));
        if let Ok((fid, rid, ps)) =
            b.begin_function(name, &[ParamSpec::new(int_f.clone())], true, sp)
        {
            let out = match prev {
                None => b
                    .emit_const(
                        rid,
                        ConstVal::Int(Int::from(i as i64 + 1)),
                        int_f.clone(),
                        sp,
                    )
                    .and_then(|(_, c)| {
                        b.emit_prim(rid, PrimOp::Add, &[ps[0], c], int_f.clone(), sp)
                    })
                    .map(|(_, v)| v),
                Some(callee) => b
                    .emit_apply(
                        rid,
                        ApplyTarget::Direct(callee),
                        &[ps[0]],
                        std::slice::from_ref(&int_f),
                        sp,
                    )
                    .map(|(_, outs)| outs[0]),
            };
            if let Ok(v) = out {
                let _ = b.set_region_results(rid, &[v]);
            }
            prev = Some(fid);
        }
    }
    prev
}

fn build_stage_shake_fixture(n: usize) -> StageShakeFixture {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    // Mark all functions `exported: true` in PreSpecZir so `build_residual_zir` keeps them
    // untouched, then measure `shake_residual_zir` with `TreeShakeRoots::Explicit([entry])`
    // pruning all `n` dead functions and densely compacting the `n` live functions.
    let _ = append_chain(&mut b, &mut interner, "dead", n);
    let entry = append_chain(&mut b, &mut interner, "live", n);
    let mut pre_spec = b.finish();
    if let Some(e) = entry {
        pre_spec.entry = Some(e);
    }
    let residual = build_residual_zir(&pre_spec, &FastHashMap::default(), &interner).ok();
    let entry_id = residual
        .as_ref()
        .and_then(|r| r.residual_module.entry)
        .unwrap_or(FuncId(0));
    StageShakeFixture {
        residual,
        roots: TreeShakeRoots::Explicit(vec![entry_id]),
        live_expected: n,
        dead_expected: n,
    }
}

struct QueryFixture {
    stats: TreeShakeStats,
    queries: Vec<FuncId>,
}

fn build_query_fixture(n: usize) -> QueryFixture {
    let mut func_remap = Vec::with_capacity(n);
    let mut next: u32 = 0;
    for i in 0..n {
        if i % 2 == 0 {
            func_remap.push(Some(FuncId(next)));
            next += 1;
        } else {
            func_remap.push(None);
        }
    }
    let funcs_after = next as usize;
    let stats = TreeShakeStats {
        funcs_before: n,
        funcs_after,
        funcs_removed: n - funcs_after,
        regions_removed: n - funcs_after,
        nodes_removed: n - funcs_after,
        func_remap,
    };
    let stride = (n / 256).max(1);
    let queries = (0..256)
        .map(|j| FuncId(((j * stride) % n) as u32))
        .collect();
    QueryFixture { stats, queries }
}

fn assert_linear(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED_RATIO,
        "{} exceeded preferred {:.1}x: {:.2}x",
        rep.name,
        PREFERRED_RATIO,
        rep.work_ratio,
    );
    Ok(())
}

fn assert_constant_zero_alloc(rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn elab_live_reachability_linear_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "r9_elab_live_reachability_linear_1x_to_8x",
        32,
        256,
        build_elab_reach_fixture,
        |fx| {
            let summary = compute_live_top_decls(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &fx.typed,
                &fx.interner,
                &ElabReachRoots::EntryAndExported,
            );
            assert_eq!(summary.callables_live, fx.expected_live);
            assert_eq!(summary.callables_skipped, fx.expected_skipped);
            black_box(summary.callables_live)
        },
    )?;
    assert_linear(&rep)
}

#[test]
fn stage_residual_tree_shake_linear_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "r9_stage_residual_tree_shake_linear_1x_to_8x",
        32,
        256,
        build_stage_shake_fixture,
        |fx| {
            assert!(fx.residual.is_some());
            if let Some(res) = fx.residual.as_ref() {
                let out = shake_residual_zir(res, &fx.roots);
                assert!(out.is_ok());
                if let Ok((_, stats)) = out {
                    assert_eq!(stats.funcs_after, fx.live_expected);
                    assert_eq!(stats.funcs_removed, fx.dead_expected);
                    let _ = black_box(stats.funcs_after);
                }
            }
        },
    )?;
    assert_linear(&rep)
}

#[test]
fn stage_tree_shake_stats_query_constant_o1_expect_zero() -> TestRes {
    let rep = check_scaling(
        "r9_stage_tree_shake_stats_query_o1",
        512,
        4096,
        build_query_fixture,
        |fx| {
            let mut acc = 0usize;
            for _ in 0..64 {
                for &fid in &fx.queries {
                    if fx.stats.is_reachable(fid) {
                        acc = acc
                            .wrapping_add(fx.stats.remapped_func(fid).map_or(0, |f| f.0 as usize));
                    }
                }
            }
            black_box(acc)
        },
    )?;
    assert_constant_zero_alloc(&rep)
}

#[test]
fn negative_controls_detect_quadratic_alloc_and_non_constant() -> TestRes {
    // 1. Quadratic `O(N^2)` work MUST fail `check_scaling` (`WorkLimitExceeded`).
    let quad = check_scaling(
        "neg_ctrl_quadratic_pipeline_shake",
        64,
        512,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(sum)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 2. Unexpected heap allocation MUST fail `BytesExpectation::ExpectZero`.
    let leak = check_scaling(
        "neg_ctrl_unexpected_alloc_shake",
        16,
        128,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        leak.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear growth MUST fail `O(1)` (`Sublinear { max_ratio: 1.5 }`).
    let lin = check_scaling(
        "neg_ctrl_linear_fails_o1_shake",
        512,
        4096,
        |n| vec![1u64; n],
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                acc = acc.wrapping_add(x);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
