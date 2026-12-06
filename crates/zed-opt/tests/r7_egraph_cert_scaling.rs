//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed_opt::egraph::cert`
//! (`R7-02a/egraph-cert`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Runs sequentially in a single `#[test]` entry point so [`CountingAllocator`]
//! has zero cross-thread contamination, keeps all setup/teardown outside
//! measured closures, and verifies:
//! 1. `O(V + E)` [`ProofTreeIndex::build`] + `O(path_len)` `explain_lca`
//!    (`N = 256 -> 2,048` nodes, `MustAllocate`, `<= 9.0x`),
//! 2. `O(N)` end-to-end `emit_egraph_cert_for_extracted` + independent
//!    `verify_egraph_cert` (`N = 64 -> 512` nodes, `MustAllocate`, `<= 9.0x`),
//! 3. `O(1)` `ExpectZero` (`<= 1.5x`, `0 -> 0 B`) `ProofTreeIndex::same_component`
//!    + `depth` + `path_max_edge_below` queries over `N = 256 -> 2,048` trees.
//!
//! Includes explicit quadratic (`WorkLimitExceeded`) and `ExpectZero`
//! (`UnexpectedAllocation`) negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_num::Int;
use zed_opt::egraph::cert::{CertEmitConfig, ProofTreeIndex, emit_egraph_cert_for_extracted};
use zed_opt::egraph::{
    DefaultCostModel, EAcOp, EClassId, EGraph, EGraphLimits, ENode, ENodeId, EUnaryOp,
    ExtractConfig, ExtractedDag, MergeReason, RewriteSafety, extract_acyclic,
    standard_algebraic_rules,
};
use zed_verify::egraph_verify::{VerifyPolicy, verify_egraph_cert};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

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

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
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

struct CertFixture {
    eg: EGraph,
    root: EClassId,
    extracted: ExtractedDag,
    sample_pairs: Vec<(ENodeId, ENodeId)>,
}

/// Builds an `N`-layer unary congruence chain over `x + 0 == x`, completely
/// rebuilt and pre-extracted so emission + verification measures pure cert work.
fn build_congruence_chain_fixture(n: usize) -> Result<CertFixture, Box<dyn Error>> {
    let limits = EGraphLimits {
        max_nodes: n * 4 + 64,
        max_classes: n * 4 + 64,
        max_rebuild_steps: n * 16 + 64,
        max_ac_arity: 64,
    };
    let mut eg = EGraph::with_capacity(n * 2 + 16, limits)?;
    let x = eg.add(ENode::Var(0))?;
    let z = eg.add(ENode::ConstInt(Int::zero()))?;
    let base_add = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, z]))?;
    let mut cur_l = base_add;
    let mut cur_r = x;
    let mut pairs = Vec::with_capacity(n);
    for _ in 0..n {
        cur_l = eg.add(ENode::Unary(EUnaryOp::Neg, cur_l))?;
        cur_r = eg.add(ENode::Unary(EUnaryOp::Neg, cur_r))?;
        pairs.push((eg.class_rep_node(cur_l)?, eg.class_rep_node(cur_r)?));
    }
    let _ = eg.union(
        base_add,
        x,
        MergeReason::Explicit {
            rule_id: 1,
            safety: RewriteSafety::SecretSafe,
        },
    )?;
    let _ = eg.rebuild()?;
    let extracted = extract_acyclic(
        &eg,
        cur_l,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    Ok(CertFixture {
        eg,
        root: cur_l,
        extracted,
        sample_pairs: pairs,
    })
}

#[test]
fn egraph_cert_scaling_suite() -> BenchRes {
    let rules = standard_algebraic_rules();
    let cfg = CertEmitConfig::default();
    let policy = VerifyPolicy::strict_default();

    // Pre-validate non-vacuous Ok outcomes outside measured closures.
    let sanity = build_congruence_chain_fixture(64)?;
    let sanity_cert =
        emit_egraph_cert_for_extracted(&sanity.eg, sanity.root, &sanity.extracted, &rules, &cfg)?;
    let _ = verify_egraph_cert(&sanity_cert, &policy)?;

    // 1. O(V + E) ProofTreeIndex::build + O(path_len) LCA queries (256 -> 2,048 nodes).
    let rep_lca = check_scaling(
        "proof_tree_index_build_and_lca",
        256,
        3,
        |n| build_congruence_chain_fixture(n).ok(),
        |maybe_fx| {
            let fx = maybe_fx.as_ref()?;
            let idx = ProofTreeIndex::build(&fx.eg);
            let mut paths = Vec::with_capacity(fx.sample_pairs.len());
            let mut total_len = 0usize;
            for &(u, v) in &fx.sample_pairs {
                if let Some(path) = idx.explain_lca(u, v) {
                    total_len += path.len();
                    paths.push(path);
                }
            }
            Some(black_box((idx, paths, total_len)))
        },
    )?;
    assert_linear(&rep_lca, BytesExpectation::MustAllocate)?;

    // 2. O(N) end-to-end emit_egraph_cert_for_extracted + verify_egraph_cert (64 -> 512).
    let rep_emit = check_scaling(
        "emit_and_verify_egraph_cert",
        64,
        3,
        |n| build_congruence_chain_fixture(n).ok(),
        |maybe_fx| {
            let fx = maybe_fx.as_ref()?;
            let cert = emit_egraph_cert_for_extracted(&fx.eg, fx.root, &fx.extracted, &rules, &cfg);
            let rep = cert.as_ref().ok().map(|c| verify_egraph_cert(c, &policy));
            Some(black_box((cert, rep)))
        },
    )?;
    assert_linear(&rep_emit, BytesExpectation::MustAllocate)?;

    // 3. O(1) zero-allocation ProofTreeIndex queries (same_component + depth + path_max_edge_below).
    let rep_o1 = check_scaling(
        "proof_tree_index_o1_queries",
        256,
        5,
        |n| {
            build_congruence_chain_fixture(n).ok().map(|fx| {
                let idx = ProofTreeIndex::build(&fx.eg);
                (fx, idx)
            })
        },
        |maybe_pair| {
            let Some((fx, idx)) = maybe_pair.as_ref() else {
                return 0u64;
            };
            let (u, v) = fx.sample_pairs[fx.sample_pairs.len() / 2];
            let mut acc = 0u64;
            for _ in 0..256 {
                acc = acc
                    .wrapping_add(u64::from(idx.same_component(u, v)))
                    .wrapping_add(u64::from(idx.depth(u)))
                    .wrapping_add(u64::from(idx.path_max_edge_below(u, v, u32::MAX)));
            }
            black_box(acc)
        },
    )?;
    assert_o1_zero_alloc(&rep_o1)?;

    // 4. Negative control: quadratic work must fail with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_egraph_cert",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0xa5a5);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 5. Negative control: ExpectZero must reject unexpected heap allocation.
    let rep_alloc = check_scaling(
        "neg_ctrl_expect_zero_egraph_cert",
        128,
        3,
        |n| n,
        |&n| black_box(vec![0u8; n]),
    )?;
    log_report(&rep_alloc);
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
