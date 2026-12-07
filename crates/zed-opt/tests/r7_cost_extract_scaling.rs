//! Hardware-PMU `1x -> 8x` scaling benchmarks for cost-guided acyclic/DAG-aware
//! e-graph extraction and Newtonian / Knuth–Dijkstra semiring fixpoint solvers
//! (`R7-02a/cost-extract`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Runs sequentially in a single `#[test]` entry point so [`CountingAllocator`]
//! has zero cross-thread contamination, uses borrowed fixtures (`check_scaling`)
//! with ZERO setup or fixture-teardown (`Drop`) noise inside measured closures,
//! and verifies:
//! 1. `extract_acyclic` (`O((V + E) log V)`) over `N = 128 -> 1,024` cyclic
//!    e-graph chains (`MustAllocate`),
//! 2. `extract_dag_aware` (`O(passes * (V + E))`) over `N = 128 -> 1,024` shared
//!    diamond blocks performing `N` real DAG-sharing swaps (`MustAllocate`),
//! 3. `solve_newton` (`O(sum c_i^3 + V + E)`) over `N = 128 -> 1,024`
//!    bounded-SCC (`c = 4`) cyclic polynomial systems (`MustAllocate`),
//! 4. `solve_selective_superior` (`O((V + E) log V)`) over `N = 128 -> 1,024`
//!    bounded-SCC cyclic polynomial systems (`MustAllocate`),
//! 5. Zero-allocation `ExtractedDag::is_postorder` + semiring algebra queries
//!    over `N = 2,048 -> 16,384` (`ExpectZero` `0 -> 0 B`).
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
use zed_opt::egraph::{
    DefaultCostModel, EAcOp, EBinOp, EClassId, EGraph, EGraphLimits, ENode, EUnaryOp,
    ExtractConfig, MergeReason, extract_acyclic, extract_dag_aware,
};
use zed_opt::newton_fix::{
    IdempotentSemiring, MinMaxBottleneck, NewtonConfig, PolySystem, PolyTerm, PolyVar,
    SelectiveSuperiorSemiring, TropicalI64, TropicalU64, solve_newton, solve_selective_superior,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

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

struct ExtractFixture {
    eg: EGraph,
    root: EClassId,
}

fn build_cyclic_extract_fixture(n: usize) -> Result<ExtractFixture, Box<dyn Error>> {
    let limits = EGraphLimits {
        max_nodes: n * 16 + 128,
        max_classes: n * 16 + 128,
        max_rebuild_steps: n * 32 + 128,
        max_ac_arity: 64,
    };
    let mut eg = EGraph::with_capacity(n * 8 + 32, limits)?;
    let zero = eg.add(ENode::ConstInt(Int::zero()))?;
    let mut cur = eg.add(ENode::Var(0))?;
    for i in 1..=n {
        let v = eg.add(ENode::Var(u32::try_from(i).unwrap_or(u32::MAX)))?;
        let next = eg.add(ENode::Binary(EBinOp::Sub, cur, v))?;
        let cyc = eg.add(ENode::AcMulti(EAcOp::Add, vec![next, zero]))?;
        let _ = eg.union(next, cyc, MergeReason::Congruence)?;
        let alt = eg.add(ENode::Unary(EUnaryOp::Neg, next))?;
        let alt2 = eg.add(ENode::Unary(EUnaryOp::Neg, alt))?;
        let _ = eg.union(next, alt2, MergeReason::Congruence)?;
        cur = next;
    }
    eg.rebuild()?;
    Ok(ExtractFixture { eg, root: cur })
}

/// Builds an `n`-stage DAG where each stage has:
/// - `shared = Op(1, [cur, cur])` (op cost 5), forced active by `y = Abs(shared)`,
/// - `x_tree = Div(v_i, v_i)` (tree cost 4, marginal cost 4 -> wins Knuth-Dijkstra),
/// - `x_shared = Neg(shared)` (tree cost >= 7, marginal DAG cost 2 < 4 -> wins DAG refinement!).
///
/// Thus `extract_dag_aware` performs `n` genuine cost-reducing swaps (saving `2 * n` DAG cost).
fn build_shared_dag_fixture(n: usize) -> Result<ExtractFixture, Box<dyn Error>> {
    let limits = EGraphLimits {
        max_nodes: n * 16 + 128,
        max_classes: n * 16 + 128,
        max_rebuild_steps: n * 32 + 128,
        max_ac_arity: 64,
    };
    let mut eg = EGraph::with_capacity(n * 8 + 32, limits)?;
    let mut cur = eg.add(ENode::Var(0))?;
    for i in 0..n {
        let v_i = eg.add(ENode::Var(u32::try_from(i + 1).unwrap_or(u32::MAX)))?;
        let shared = eg.add(ENode::Op {
            tag: 1,
            args: vec![cur, cur],
        })?;
        let x_tree = eg.add(ENode::Binary(EBinOp::Div, v_i, v_i))?;
        let x_shared = eg.add(ENode::Unary(EUnaryOp::Neg, shared))?;
        let _ = eg.union(x_tree, x_shared, MergeReason::Congruence)?;
        let y = eg.add(ENode::Unary(EUnaryOp::Abs, shared))?;
        cur = eg.add(ENode::Binary(EBinOp::Sub, x_tree, y))?;
    }
    eg.rebuild()?;
    Ok(ExtractFixture { eg, root: cur })
}

fn build_bounded_scc_poly_system(n: usize) -> Result<PolySystem<TropicalU64>, Box<dyn Error>> {
    let blocks = n / 4;
    let total = blocks * 4;
    let mut sys = PolySystem::with_vars(total);
    for blk in 0..blocks {
        let base = (blk * 4) as u32;
        if blk == 0 {
            sys.push_term(PolyVar(base), PolyTerm::constant(TropicalU64::Finite(1)))?;
        } else {
            let prev = PolyVar(base - 1);
            sys.push_term(
                PolyVar(base),
                PolyTerm::new(TropicalU64::Finite(1), vec![prev]),
            )?;
        }
        for k in 0..4u32 {
            let cur = PolyVar(base + k);
            let next = PolyVar(base + ((k + 1) % 4));
            sys.push_term(next, PolyTerm::new(TropicalU64::Finite(2), vec![cur]))?;
        }
        sys.push_term(
            PolyVar(base + 3),
            PolyTerm::new(
                TropicalU64::Finite(1),
                vec![PolyVar(base), PolyVar(base + 1)],
            ),
        )?;
    }
    Ok(sys)
}

fn build_bounded_scc_tropical_i64(n: usize) -> Result<PolySystem<TropicalI64>, Box<dyn Error>> {
    let blocks = n / 4;
    let total = blocks * 4;
    let mut sys = PolySystem::with_vars(total);
    for blk in 0..blocks {
        let base = (blk * 4) as u32;
        if blk == 0 {
            sys.push_term(PolyVar(base), PolyTerm::constant(TropicalI64::Finite(1)))?;
        } else {
            let prev = PolyVar(base - 1);
            sys.push_term(
                PolyVar(base),
                PolyTerm::new(TropicalI64::Finite(1), vec![prev]),
            )?;
        }
        // Mixed signed weights with positive cycle sum (-1 + 2 + 2 + 2 = +5).
        let weights = [-1i64, 2, 2, 2];
        for (k, &w) in weights.iter().enumerate() {
            let cur = PolyVar(base + k as u32);
            let next = PolyVar(base + ((k as u32 + 1) % 4));
            sys.push_term(next, PolyTerm::new(TropicalI64::Finite(w), vec![cur]))?;
        }
        sys.push_term(
            PolyVar(base + 3),
            PolyTerm::new(
                TropicalI64::Finite(1),
                vec![PolyVar(base), PolyVar(base + 1)],
            ),
        )?;
    }
    Ok(sys)
}

#[test]
fn r7_cost_extract_pmu_scaling_suite() -> BenchRes {
    let model = DefaultCostModel::default();
    let cfg = ExtractConfig {
        max_nodes: 200_000,
        dag_refine_passes: 2,
    };
    let ncfg = NewtonConfig::default();

    // Upfront correctness & non-triviality validation outside all timed regions.
    let probe_cyc = build_cyclic_extract_fixture(16)?;
    let probe_acyc = extract_acyclic(&probe_cyc.eg, probe_cyc.root, &model, cfg)?;
    assert!(probe_acyc.is_postorder() && probe_acyc.nodes.len() > 16);

    let probe_sh = build_shared_dag_fixture(16)?;
    let sh_acyc = extract_acyclic(&probe_sh.eg, probe_sh.root, &model, cfg)?;
    let sh_dag = extract_dag_aware(&probe_sh.eg, probe_sh.root, &model, cfg)?;
    assert!(
        sh_dag.total_dag_cost < sh_acyc.total_dag_cost,
        "shared fixture must trigger real DAG-sharing swaps ({} vs {})",
        sh_dag.total_dag_cost,
        sh_acyc.total_dag_cost
    );

    let probe_sys = build_bounded_scc_poly_system(16)?;
    let (pn, prep) = solve_newton(&probe_sys, ncfg)?;
    let pd = solve_selective_superior(&probe_sys)?;
    assert!(prep.converged && pn == pd && pn.len() == 16);

    let probe_i64 = build_bounded_scc_tropical_i64(16)?;
    let (pi64, pi64_rep) = solve_newton(&probe_i64, ncfg)?;
    assert!(pi64_rep.converged && pi64.len() == 16 && pi64_rep.scc_count == 4);

    // 1. Knuth-Dijkstra acyclic extraction (borrowed &ExtractFixture, zero drop noise).
    let r_acyc = check_scaling(
        "extract_acyclic_knuth_128_to_1024",
        128,
        8,
        |n| {
            let res = build_cyclic_extract_fixture(n);
            assert!(res.is_ok());
            res
        },
        |fix| {
            let Ok(f) = fix else {
                return None;
            };
            let out = extract_acyclic(&f.eg, f.root, &model, cfg);
            assert!(out.is_ok());
            black_box(out.ok())
        },
    )?;
    assert_linear(&r_acyc, BytesExpectation::MustAllocate)?;

    // 2. DAG-aware shared-subexpression extraction (performing N real swaps, zero drop noise).
    let r_dag = check_scaling(
        "extract_dag_aware_128_to_1024",
        128,
        8,
        |n| {
            let res = build_shared_dag_fixture(n);
            assert!(res.is_ok());
            res
        },
        |fix| {
            let Ok(f) = fix else {
                return None;
            };
            let out = extract_dag_aware(&f.eg, f.root, &model, cfg);
            assert!(out.is_ok());
            black_box(out.ok())
        },
    )?;
    assert_linear(&r_dag, BytesExpectation::MustAllocate)?;

    // 3. Newtonian SCC fixpoint solver (borrowed &PolySystem, zero drop noise).
    let r_newton = check_scaling(
        "newton_fix_bounded_scc_128_to_1024",
        128,
        8,
        |n| {
            let res = build_bounded_scc_poly_system(n);
            assert!(res.is_ok());
            res
        },
        |sys| {
            let Ok(s) = sys else {
                return None;
            };
            let out = solve_newton(s, ncfg);
            assert!(out.is_ok());
            black_box(out.ok())
        },
    )?;
    assert_linear(&r_newton, BytesExpectation::MustAllocate)?;

    // 3b. Signed TropicalI64 Newtonian SCC fixpoint solver (single O(V + E) Trop128 lift).
    let r_newton_i64 = check_scaling(
        "newton_fix_tropical_i64_bounded_scc_128_to_1024",
        128,
        8,
        |n| {
            let res = build_bounded_scc_tropical_i64(n);
            assert!(res.is_ok());
            res
        },
        |sys| {
            let Ok(s) = sys else {
                return None;
            };
            let out = solve_newton(s, ncfg);
            assert!(out.is_ok());
            black_box(out.ok())
        },
    )?;
    assert_linear(&r_newton_i64, BytesExpectation::MustAllocate)?;

    // 4. Knuth-Dijkstra selective-superior solver (borrowed &PolySystem, zero drop noise).
    let r_sel = check_scaling(
        "selective_superior_knuth_128_to_1024",
        128,
        8,
        |n| {
            let res = build_bounded_scc_poly_system(n);
            assert!(res.is_ok());
            res
        },
        |sys| {
            let Ok(s) = sys else {
                return None;
            };
            let out = solve_selective_superior(s);
            assert!(out.is_ok());
            black_box(out.ok())
        },
    )?;
    assert_linear(&r_sel, BytesExpectation::MustAllocate)?;

    // 5. Zero-allocation postorder & semiring verification (borrowed &ExtractedDag, ExpectZero).
    let r_zero = check_scaling(
        "extract_postorder_and_semiring_zero_alloc_2048_to_16384",
        2_048,
        8,
        |n| {
            let fix = build_shared_dag_fixture(n / 4);
            assert!(fix.is_ok());
            let Ok(f) = fix else {
                return None;
            };
            let dag = extract_acyclic(&f.eg, f.root, &model, cfg);
            assert!(dag.is_ok());
            dag.ok()
        },
        |dag| {
            let Some(d) = dag.as_ref() else {
                return black_box((false, TropicalU64::Inf, MinMaxBottleneck(0)));
            };
            let ok = d.is_postorder();
            assert!(ok);
            let mut acc = TropicalU64::Finite(0);
            let mut bw = MinMaxBottleneck(u64::MAX);
            for i in 0..d.nodes.len() {
                let step = TropicalU64::Finite((i as u64) & 7);
                acc = acc.mul(&step).add(&TropicalU64::Finite(100));
                bw = bw.mul(&MinMaxBottleneck((i as u64) + 1));
                let _ = black_box(acc.cmp_better(&step));
            }
            black_box((ok, acc, bw))
        },
    )?;
    assert_linear(&r_zero, BytesExpectation::ExpectZero)?;

    // 6. Negative control A: quadratic loop MUST be rejected with WorkLimitExceeded.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_cost_extract",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 15) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 7. Negative control B: allocating closure MUST fail BytesExpectation::ExpectZero.
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero",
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
