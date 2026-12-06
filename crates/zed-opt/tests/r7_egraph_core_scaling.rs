//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed_opt::egraph`
//! (`R7-02a/egraph-core`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Runs sequentially in a single `#[test]` entry point so [`CountingAllocator`]
//! has zero cross-thread contamination, keeps all setup/teardown outside
//! measured closures, and verifies:
//! 1. `O(n log n)` e-node insertion + cascading `union` + `rebuild` congruence
//!    closure (`N = 512 -> 4,096` nodes, `MustAllocate`, `<= 9.0x`),
//! 2. `O(n log n)` canonical BLAKE3 e-graph hashing across `N = 512 -> 4,096`
//!    live e-classes (`MustAllocate`, `<= 9.0x`),
//! 3. `O(1)` amortized `find` queries over `N = 1,024 -> 8,192` compressed
//!    e-classes (`ExpectZero` `0 -> 0 B`, `Sublinear <= 1.5x`).
//!
//! Includes explicit quadratic (`WorkLimitExceeded`) and `ExpectZero`
//! (`UnexpectedAllocation`) negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_opt::egraph::{
    EAcOp, EBinOp, EClassId, EGraph, EGraphLimits, ENode, EUnaryOp, MergeReason, RewriteSafety,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const SAFE_RULE: MergeReason = MergeReason::Explicit {
    rule_id: 1,
    safety: RewriteSafety::SecretSafe,
};

fn log_report(report: &ScalingReport) {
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
}

fn assert_nlogn(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    log_report(report);
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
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

fn assert_o1_zero_alloc(report: &ScalingReport) -> Result<(), BenchError> {
    log_report(report);
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        report.work_ratio <= 1.5,
        "{} O(1) work {:.2}x exceeded 1.5x ({:?})",
        report.name,
        report.work_ratio,
        report.metric
    );
    Ok(())
}

fn build_congruence_workload(n: usize) -> Result<(EGraph, usize), Box<dyn Error>> {
    let groups = n / 4;
    let limits = EGraphLimits {
        max_nodes: n * 4 + 64,
        max_classes: n * 4 + 64,
        max_rebuild_steps: n * 16 + 64,
        max_ac_arity: 64,
    };
    let mut eg = EGraph::with_capacity(n * 2 + 16, limits)?;
    let mut pairs = Vec::with_capacity(groups);

    for g in 0..groups {
        let base = u32::try_from(g * 2).unwrap_or(u32::MAX);
        let a = eg.add(ENode::Var(base))?;
        let b = eg.add(ENode::Var(base + 1))?;
        let fa = eg.add(ENode::Unary(EUnaryOp::Neg, a))?;
        let fb = eg.add(ENode::Unary(EUnaryOp::Neg, b))?;
        let ga = eg.add(ENode::Binary(EBinOp::Sub, fa, a))?;
        let gb = eg.add(ENode::Binary(EBinOp::Sub, fb, b))?;
        let ha = eg.add(ENode::AcMulti(EAcOp::Add, vec![ga, fa, a]))?;
        let hb = eg.add(ENode::AcMulti(EAcOp::Add, vec![b, fb, gb]))?;
        pairs.push((a, b, ha, hb));
    }

    for &(a, b, _, _) in &pairs {
        let _ = eg.union(a, b, SAFE_RULE)?;
    }
    let stats = eg.rebuild()?;
    let mut eq_count = 0usize;
    for &(_, _, ha, hb) in &pairs {
        if eg.equiv(ha, hb)? {
            eq_count += 1;
        }
    }
    assert_eq!(eq_count, groups);
    Ok((eg, stats.congruence_merges))
}

fn build_hash_fixture(n: usize) -> Result<EGraph, Box<dyn Error>> {
    let (eg, _) = build_congruence_workload(n)?;
    Ok(eg)
}

struct CompressedFindFixture {
    eg: EGraph,
    queries: Vec<EClassId>,
}

fn build_compressed_find_fixture(n: usize) -> Result<CompressedFindFixture, Box<dyn Error>> {
    const QUERY_BATCH: usize = 4_096;
    let limits = EGraphLimits {
        max_nodes: n + 16,
        max_classes: n + 16,
        max_rebuild_steps: n * 4 + 16,
        max_ac_arity: 64,
    };
    let mut eg = EGraph::with_capacity(n + 4, limits)?;
    let mut ids = Vec::with_capacity(n);
    for i in 0..n {
        let idx = u32::try_from(i).unwrap_or(u32::MAX);
        ids.push(eg.add(ENode::Var(idx))?);
    }
    for pair in ids.as_chunks::<4>().0 {
        let _ = eg.union(pair[0], pair[1], SAFE_RULE)?;
        let _ = eg.union(pair[1], pair[2], SAFE_RULE)?;
        let _ = eg.union(pair[2], pair[3], SAFE_RULE)?;
    }
    let _ = eg.rebuild()?;
    // Compress all union-find paths outside the measured window.
    for &id in &ids {
        let _ = eg.find(id)?;
    }
    let mut queries = Vec::with_capacity(QUERY_BATCH);
    let stride = 131usize;
    for step in 0..QUERY_BATCH {
        queries.push(ids[(step.wrapping_mul(stride)) % n]);
    }
    Ok(CompressedFindFixture { eg, queries })
}

fn bench_insert_union_rebuild_nlogn() -> BenchRes {
    let report = check_scaling(
        "egraph_insert_union_rebuild",
        512,
        5,
        |n| n,
        |n| {
            let built = build_congruence_workload(*n);
            assert!(built.is_ok());
            black_box(built)
        },
    )?;
    assert_nlogn(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn bench_canonical_blake3_hashing_nlogn() -> BenchRes {
    let report = check_scaling(
        "egraph_canonical_blake3_hash",
        512,
        5,
        |n| match build_hash_fixture(n) {
            Ok(eg) => eg,
            Err(_) => EGraph::new(),
        },
        |eg| {
            let digests = eg.canonical_digests();
            assert!(digests.live_class_count() > 0);
            black_box(digests)
        },
    )?;
    assert_nlogn(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn bench_compressed_find_o1_zero_alloc() -> BenchRes {
    let report = check_scaling_fresh(
        "egraph_compressed_find_o1",
        1_024,
        5,
        |n| match build_compressed_find_fixture(n) {
            Ok(f) => f,
            Err(_) => CompressedFindFixture {
                eg: EGraph::new(),
                queries: Vec::new(),
            },
        },
        |mut fixture| {
            let mut acc = 0u64;
            for &id in &fixture.queries {
                if let Ok(root) = fixture.eg.find(id) {
                    acc = acc.wrapping_add(u64::from(root.0));
                }
            }
            black_box((fixture, acc))
        },
    )?;
    assert_o1_zero_alloc(&report)?;
    Ok(())
}

fn negative_control_quadratic_rejected() -> BenchRes {
    let res = check_scaling(
        "egraph_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |n| {
            let m = *n;
            let mut acc = 0u64;
            for i in 0..m {
                for j in 0..m {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got: {res:?}"
    );
    Ok(())
}

fn negative_control_expect_zero_rejected() -> BenchRes {
    let report = check_scaling(
        "egraph_neg_ctrl_expect_zero",
        256,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..*n as u64).collect();
            black_box(buf)
        },
    )?;
    let res = report.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(res, Err(BenchError::UnexpectedAllocation { .. })),
        "ExpectZero negative control must fail with UnexpectedAllocation, got: {res:?}"
    );
    Ok(())
}

#[test]
fn r7_egraph_core_pmu_scaling_suite() -> BenchRes {
    bench_insert_union_rebuild_nlogn()?;
    bench_canonical_blake3_hashing_nlogn()?;
    bench_compressed_find_o1_zero_alloc()?;
    negative_control_quadratic_rejected()?;
    negative_control_expect_zero_rejected()?;
    Ok(())
}
