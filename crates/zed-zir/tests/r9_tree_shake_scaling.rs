#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling benchmarks and `3/3` negative controls for
//! `zed_zir::tree_shake` (`R9-04b/tree-shake-zir-core`).

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, EdgeFact, FuncId, KeyPath, KeyStep, ModuleBuilder,
    OriginDescriptor, ParamSpec, PrimOp, TreeShakeRoots, TreeShakeStats, ValueDdgRank, ValueId,
    ValueKeyPath, VersionRank, ZirModule, ZirType, tree_shake_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct ShakeGraphFixture {
    module: ZirModule,
    live_expected: usize,
    dead_expected: usize,
}

fn append_call_chain(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    prefix: &str,
    n: usize,
    tracked_vals: &mut Vec<ValueId>,
) -> Option<FuncId> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut prev: Option<FuncId> = None;
    for i in 0..n {
        let name = interner.intern(&format!("{prefix}_{i}"));
        if let Ok((fid, rid, ps)) =
            b.begin_function(name, &[ParamSpec::new(int_f.clone())], false, sp)
        {
            let res = match prev {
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
            if let Ok(out) = res {
                let _ = b.set_region_results(rid, &[out]);
                tracked_vals.push(out);
            }
            prev = Some(fid);
        }
    }
    prev
}

fn build_shake_graph_fixture(n: usize) -> ShakeGraphFixture {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let mut tracked_vals = Vec::with_capacity(2 * n);

    // Dead chain first to force full dense FuncId/RegionId/NodeId/ValueId remapping.
    let _ = append_call_chain(&mut b, &mut interner, "dead", n, &mut tracked_vals);
    if let Some(entry) = append_call_chain(&mut b, &mut interner, "live", n, &mut tracked_vals) {
        b.set_entry(entry);
    }

    let mut module = b.finish();
    for (idx, &vid) in tracked_vals.iter().enumerate() {
        module.keypaths.push(ValueKeyPath::root(
            vid,
            KeyPath::from_steps(vec![KeyStep::Rank(idx as u64)]),
            OriginDescriptor::with_span(sp),
        ));
        module.ddg_ranks.push(ValueDdgRank::new(
            vid,
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, idx as u64),
        ));
    }

    ShakeGraphFixture {
        module,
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
    let mut queries = Vec::with_capacity(256);
    for j in 0..256 {
        queries.push(FuncId(((j * stride) % n) as u32));
    }
    QueryFixture { stats, queries }
}

fn assert_linear_scaling(rep: &ScalingReport) -> TestRes {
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
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn r9_tree_shake_module_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "r9_tree_shake_module_256_to_2048",
        256,
        3,
        build_shake_graph_fixture,
        |fx| {
            let res = tree_shake_module(&fx.module, &TreeShakeRoots::EntryAndExported);
            assert!(res.as_ref().is_ok_and(|(_, st)| {
                st.funcs_after == fx.live_expected && st.funcs_removed == fx.dead_expected
            }));
            black_box(res)
        },
    )?;
    assert_linear_scaling(&rep)
}

#[test]
fn r9_tree_shake_reachability_query_is_o1_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "r9_tree_shake_query_o1_1024_to_8192",
        1024,
        5,
        build_query_fixture,
        |fx| {
            let mut hits: u64 = 0;
            for &fid in &fx.queries {
                if fx.stats.is_reachable(fid) {
                    hits += u64::from(fx.stats.remapped_func(fid).map_or(0, |f| f.0));
                }
            }
            black_box(hits)
        },
    )?;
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
fn r9_tree_shake_scaling_negative_controls_3_of_3() -> TestRes {
    // Negative Control 1: Quadratic O(N^2) linear remap scan must fail WorkLimitExceeded.
    let neg_quad = check_scaling(
        "r9_tree_shake_neg1_quadratic_scan",
        256,
        2,
        |n| (0..n).map(|i| FuncId(i as u32)).collect::<Vec<FuncId>>(),
        |ids| {
            let mut seen = Vec::with_capacity(ids.len());
            for &id in ids {
                if !seen.contains(&id) {
                    seen.push(id);
                }
            }
            black_box(seen)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "neg1 must fail WorkLimitExceeded, got {neg_quad:?}"
    );

    // Negative Control 2: Unexpected heap allocation under ExpectZero must fail UnexpectedAllocation.
    let rep_alloc = check_scaling(
        "r9_tree_shake_neg2_unexpected_alloc",
        1024,
        3,
        build_query_fixture,
        |fx| {
            let mut out = Vec::with_capacity(fx.queries.len());
            for &fid in &fx.queries {
                out.push(fx.stats.is_reachable(fid));
            }
            black_box(out)
        },
    )?;
    let neg_alloc = rep_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(neg_alloc, Err(BenchError::UnexpectedAllocation { .. })),
        "neg2 must fail UnexpectedAllocation, got {neg_alloc:?}"
    );

    // Negative Control 3: Linear O(N) work checked against O(1) <= 1.5x bound must fail SublinearLimitExceeded.
    let rep_lin = check_scaling(
        "r9_tree_shake_neg3_linear_fails_o1",
        512,
        3,
        |n| (0..n).map(|i| (i & 1) == 0).collect::<Vec<bool>>(),
        |flags| {
            let mut live: u64 = 0;
            for &f in flags {
                live += u64::from(f);
            }
            black_box(live)
        },
    )?;
    let neg_o1 = rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 });
    assert!(
        matches!(neg_o1, Err(BenchError::SublinearLimitExceeded { .. })),
        "neg3 must fail SublinearLimitExceeded, got {neg_o1:?}"
    );
    Ok(())
}
