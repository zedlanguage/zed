//! Hardware-PMU `1x -> 8x` scaling benchmark for Phase C `zed-stage` audit fix:
//! `grammar_mix::compute_scc_heads` (`O((V + E) log V)` vs the prior `O(V^3 log V)`
//! cubic loop over mutually left-recursive grammar SCCs).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_stage::StageLimits;
use zed_stage::grammar_mix::stage_user_grammar;
use zed_syntax::user_grammar::{UserGrammarSpec, parse_user_grammar_spec};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

/// Builds a grammar with a single mutually left-recursive SCC of `2 * n` rules
/// (`E0 -> S0 -> E1 -> S1 -> ... -> E_{n-1} -> S_{n-1} -> E0`, each with a
/// disjoint prefix-free base `A{i}`) so `compute_scc_heads` runs across `n` vs `8n`.
fn build_lr_scc_spec(n: usize) -> Option<UserGrammarSpec> {
    let mut src = String::with_capacity(n * 160);
    src.push_str("type Num = Utf8String matching grammar { digit+ };\n");
    for i in 0..n {
        let next = (i + 1) % n;
        let _ = writeln!(src, "struct A{i} grammar {{ \"k{i:04}\" \":\" n: Num }}");
        let _ = writeln!(src, "type E{i} = S{i} | A{i};");
        let _ = writeln!(src, "struct S{i} grammar {{ lhs: E{next} \"+\" rhs: Num }}");
    }
    parse_user_grammar_spec(&src).ok()
}

fn assert_subquadratic(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > preferred {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} fell outside linear/nlogn work bounds: {rep:?}",
        rep.name
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok()
            && rep.bytes_ratio.is_some_and(|r| r < HARD_LIMIT_RATIO),
        "{} bytes scaling violated < {:.1}x: {rep:?}",
        rep.name,
        HARD_LIMIT_RATIO
    );
}

#[test]
fn lr_scc_head_selection_scales_n_log_n_1x_to_8x_pmu() -> TestRes {
    let limits = StageLimits {
        work_limit: 50_000_000,
        mem_limit_bytes: 256 * 1024 * 1024,
    };
    let smoke_spec = build_lr_scc_spec(16).ok_or("valid LR SCC grammar spec")?;
    let smoke = stage_user_grammar(&smoke_spec, limits)?;
    assert_eq!(smoke.summary.rule_count, 49);

    let rep = check_scaling_allocating(
        "grammar_mix_lr_scc_16_to_128",
        16,
        3,
        build_lr_scc_spec,
        |spec| {
            let Some(spec) = spec.as_ref() else {
                return 0;
            };
            let count = stage_user_grammar(black_box(spec), limits)
                .map_or(0, |plan| plan.summary.parser_node_count);
            assert!(count > 0);
            black_box(count)
        },
    )?;
    assert_subquadratic(&rep);
    Ok(())
}

#[test]
fn lr_scc_scaling_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio >= HARD_LIMIT_RATIO),
        "quadratic work negative control must fail closed"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        16,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..black_box(n)).collect();
            black_box(v)
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero allocation negative control must fail closed"
    );
    Ok(())
}
