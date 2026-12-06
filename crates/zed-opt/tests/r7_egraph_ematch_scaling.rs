//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed_opt::egraph`
//! bytecode e-matching, weak term-acyclicity admission, and `@cryptosafe`
//! rule-guard filtering (`R7-02a/ematch-rules`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Runs sequentially in a single `#[test]` entry point so [`CountingAllocator`]
//! has zero cross-thread contamination, keeps all setup/teardown outside
//! measured closures, and verifies:
//! 1. `O(N)` compiled bytecode e-matching + saturation over `N = 64 -> 512`
//!    independent algebraic sub-expressions (`MustAllocate`, `<= 9.0x`),
//! 2. `O(N)` weak term-acyclicity admission check across `N = 128 -> 1,024`
//!    rules (`MustAllocate`, `<= 9.0x`),
//! 3. `O(N)` zero-allocation `@cryptosafe` secret-safety rule-guard filtering
//!    across `N = 2,048 -> 16,384` checks (`ExpectZero` `0 -> 0 B`, `<= 9.0x`).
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
use zed_num::Int;
use zed_opt::egraph::{
    BackoffScheduler, EAcOp, EBinOp, EGraph, EGraphLimits, EGraphRewriteRule, ENode, EPatBuilder,
    EUnaryOp, ProofLawSet, RewriteSafety, RuleGuard, SaturationStopReason, SchedulerConfig,
    check_weak_term_acyclicity, standard_algebraic_rules,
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

struct SaturationFixture {
    eg: EGraph,
    rules: Vec<EGraphRewriteRule>,
    sched: BackoffScheduler,
}

fn build_saturation_fixture(n: usize) -> Result<SaturationFixture, Box<dyn Error>> {
    let limits = EGraphLimits {
        max_nodes: n * 16 + 128,
        max_classes: n * 16 + 128,
        max_rebuild_steps: n * 32 + 128,
        max_ac_arity: 64,
    };
    let mut eg = EGraph::with_capacity(n * 8 + 32, limits)?;
    let zero = eg.add(ENode::ConstInt(Int::zero()))?;
    let one = eg.add(ENode::ConstInt(Int::one()))?;
    let cond = eg.add(ENode::Var(u32::MAX - 1))?;
    for i in 0..n {
        let base = u32::try_from(i * 2).unwrap_or(u32::MAX);
        let x = eg.add(ENode::Var(base))?;
        let y = eg.add(ENode::Var(base + 1))?;
        let nx = eg.add(ENode::Unary(EUnaryOp::Neg, x))?;
        let nnx = eg.add(ENode::Unary(EUnaryOp::Neg, nx))?;
        let _ = eg.add(ENode::AcMulti(EAcOp::Add, vec![nnx, zero]))?;
        let _ = eg.add(ENode::AcMulti(EAcOp::Mul, vec![y, one]))?;
        let _ = eg.add(ENode::Binary(EBinOp::Sub, y, y))?;
        let _ = eg.add(ENode::CtSelect {
            cond,
            then_val: x,
            else_val: x,
        })?;
    }
    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig {
        default_match_limit: n * 8 + 64,
        max_vm_steps: n * 64 + 1_024,
        ..SchedulerConfig::default()
    })?;
    Ok(SaturationFixture { eg, rules, sched })
}

fn build_acyclicity_rules(n: usize) -> Result<Vec<EGraphRewriteRule>, Box<dyn Error>> {
    let mut rules = Vec::with_capacity(n);
    for i in 0..n {
        let k = u32::try_from(i).unwrap_or(u32::MAX);
        let mut lb = EPatBuilder::new();
        let x = lb.var(0);
        let lroot = lb.op(k, vec![x]);
        let lhs = lb.finish(lroot)?;

        let mut rb = EPatBuilder::new();
        let rx = rb.var(0);
        let rroot = if i % 8 == 0 {
            let inner = rb.op(k + 1, vec![rx]);
            rb.op(k + 1, vec![inner])
        } else {
            rb.op(k + 1, vec![rx])
        };
        let rhs = rb.finish(rroot)?;
        rules.push(EGraphRewriteRule::new(
            k + 1,
            "dag_step",
            lhs,
            rhs,
            RewriteSafety::SecretSafe,
            RuleGuard::Always,
            None,
        )?);
    }
    Ok(rules)
}

struct GuardFixture {
    rules: Vec<EGraphRewriteRule>,
    flags: ProofLawSet,
    queries: Vec<(usize, bool, bool, bool, bool)>,
}

fn build_guard_fixture(n: usize) -> Result<GuardFixture, Box<dyn Error>> {
    let rules = standard_algebraic_rules();
    let m = rules.len();
    let mut queries = Vec::with_capacity(n);
    for i in 0..n {
        queries.push((
            i % m,
            (i & 1) != 0,
            (i & 2) != 0,
            (i & 4) != 0,
            (i & 8) != 0,
        ));
    }
    Ok(GuardFixture {
        rules,
        flags: ProofLawSet::EXACT_DEFAULT,
        queries,
    })
}

fn bench_compiled_ematch_and_saturation_linear() -> BenchRes {
    let report = check_scaling_fresh(
        "ematch_compiled_saturation_64_to_512",
        64,
        5,
        |n| {
            build_saturation_fixture(n).unwrap_or_else(|_| SaturationFixture {
                eg: EGraph::new(),
                rules: Vec::new(),
                sched: BackoffScheduler::default(),
            })
        },
        |mut fixture| {
            let res = fixture.sched.saturate(&mut fixture.eg, &fixture.rules);
            assert!(matches!(
                res,
                Ok(rep) if rep.stop_reason == Some(SaturationStopReason::Saturated)
            ));
            black_box((fixture, res))
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn bench_weak_term_acyclicity_linear() -> BenchRes {
    let report = check_scaling(
        "ematch_weak_term_acyclicity_128_to_1024",
        128,
        5,
        |n| build_acyclicity_rules(n).unwrap_or_default(),
        |rules| {
            let res = check_weak_term_acyclicity(rules);
            assert!(res.is_ok());
            black_box(res)
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn bench_secret_safety_guard_zero_alloc() -> BenchRes {
    let report = check_scaling(
        "ematch_secret_guard_filter_zero_alloc_2048_to_16384",
        2_048,
        5,
        |n| {
            build_guard_fixture(n).unwrap_or(GuardFixture {
                rules: Vec::new(),
                flags: ProofLawSet::EMPTY,
                queries: Vec::new(),
            })
        },
        |fixture| {
            let mut permitted = 0u64;
            for &(r_idx, r_sec, b_sec, wipe, flt) in &fixture.queries {
                if fixture.rules[r_idx].is_permitted(fixture.flags, r_sec, b_sec, wipe, flt) {
                    permitted += 1;
                }
            }
            black_box(permitted)
        },
    )?;
    assert_linear(&report, BytesExpectation::ExpectZero)?;
    Ok(())
}

fn negative_control_quadratic_rejected() -> BenchRes {
    let res = check_scaling(
        "ematch_neg_ctrl_quadratic",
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
        "ematch_neg_ctrl_expect_zero",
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
fn r7_egraph_ematch_pmu_scaling_suite() -> BenchRes {
    bench_compiled_ematch_and_saturation_linear()?;
    bench_weak_term_acyclicity_linear()?;
    bench_secret_safety_guard_zero_alloc()?;
    negative_control_quadratic_rejected()?;
    negative_control_expect_zero_rejected()?;
    Ok(())
}
