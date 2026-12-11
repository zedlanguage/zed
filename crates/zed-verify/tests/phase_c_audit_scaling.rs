//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for Phase C
//! `zed-verify` algorithmic complexity fixes:
//! - F12(3): `prove_presburger_linear` feasible integer chain witness extraction
//!   (`index_rows_by_var`, previously `O(V * |rows|)` -> now `O(total_nonzeros)`)
//! - F12(2): `verify_egraph_cert` with `n` `VerifyPolicy::custom_rules`
//!   (`FastHashMap` lookup replacing linear `.find()`)
//! - F3: `verify_egraph_cert` deep secret-taint chain (`O(|terms| + |edges|)` upward propagation)

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_num::Int;
use zed_verify::egraph_verify::{
    CertAcOp, CertJustification, CertNode, CertPat, CertPatNode, CertRewriteSafety, CertRuleGuard,
    CertStep, CertTermId, CertUnaryOp, EGraphCert, VerifiedCustomRule, VerifyPolicy,
    verify_egraph_cert,
};
use zed_verify::{
    LinearIneq, LinearProblem, LinearTerm, OmegaVerdict, OmegaWorkBudget, VarDomain,
    prove_presburger_linear,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn assert_linear(report: &ScalingReport, allow_hard_cap: bool) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    let limit = if allow_hard_cap {
        HARD_LIMIT_RATIO
    } else {
        PREFERRED_RATIO
    };
    assert!(
        report.work_ratio <= limit,
        "{} work_ratio {:.2}x exceeded {:.1}x",
        report.name,
        report.work_ratio,
        limit,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report.bytes_ratio.ok_or("expected bytes ratio")?;
    assert!(
        br <= limit,
        "{} bytes_ratio {:.2}x exceeded {:.1}x",
        report.name,
        br,
        limit,
    );
    Ok(())
}

/// Builds a feasible integer system with `n` variables `x_0..x_{n-1}` constrained by
/// `0 <= x_i <= 10` and `x_{i+1} - x_i >= 0` -> exercises `omega_witness.rs` back-substitution.
fn build_feasible_omega_chain(n: usize) -> LinearProblem {
    let mut premises = Vec::with_capacity(n * 3);
    for i in 0..n as u32 {
        // -x_i <= 0  (i.e. x_i >= 0)
        premises.push(LinearIneq {
            terms: vec![LinearTerm {
                var: i,
                coeff: Int::from(-1),
            }],
            bound: Int::zero(),
        });
        // x_i <= 10
        premises.push(LinearIneq {
            terms: vec![LinearTerm {
                var: i,
                coeff: Int::one(),
            }],
            bound: Int::from(10),
        });
    }
    for i in 0..n.saturating_sub(1) as u32 {
        // x_i - x_{i+1} <= 0  (i.e. x_i <= x_{i+1})
        premises.push(LinearIneq {
            terms: vec![
                LinearTerm {
                    var: i,
                    coeff: Int::one(),
                },
                LinearTerm {
                    var: i + 1,
                    coeff: Int::from(-1),
                },
            ],
            bound: Int::zero(),
        });
    }
    LinearProblem {
        domains: vec![VarDomain::Int; n],
        premises,
        goal: None,
    }
}

#[test]
fn f12_omega_witness_feasible_chain_linear() -> TestRes {
    let budget = OmegaWorkBudget::default();
    let probe = build_feasible_omega_chain(16);
    assert!(matches!(
        prove_presburger_linear(&probe, budget),
        OmegaVerdict::Counterexample { .. }
    ));

    let report = check_scaling(
        "f12_omega_witness_chain",
        32,
        RUNS,
        build_feasible_omega_chain,
        |prob| prove_presburger_linear(black_box(prob), budget),
    )?;
    assert_linear(&report, true)
}

/// Builds an `EGraphCert` + `VerifyPolicy` containing `n` custom rules and `n` proof steps
/// invoking them — previously `O(n^2)` linear `.find()` over `policy.custom_rules`.
fn build_custom_rules_fixture(n: usize) -> (EGraphCert, VerifyPolicy) {
    let mut terms = Vec::with_capacity(n + 2);
    terms.push(CertNode::Var(0));
    let mut rules = Vec::with_capacity(n);
    let mut steps = Vec::with_capacity(n);
    for i in 0..n as u32 {
        let prev = CertTermId(i);
        let cur = CertTermId(i + 1);
        let op_tag = 1000 + i;
        terms.push(CertNode::Op {
            tag: op_tag,
            args: vec![prev],
        });
        let rule_id = 1000 + i;
        rules.push(VerifiedCustomRule {
            rule_id,
            lhs: CertPat {
                nodes: vec![
                    CertPatNode::Var(0),
                    CertPatNode::Op {
                        tag: op_tag,
                        args: vec![0],
                    },
                ],
                root: 1,
            },
            rhs: CertPat {
                nodes: vec![CertPatNode::Var(0)],
                root: 0,
            },
            safety: CertRewriteSafety::SecretSafe,
            guard: CertRuleGuard::Always,
            required_flag_bit: None,
        });
        steps.push(CertStep {
            lhs: cur,
            rhs: prev,
            justification: CertJustification::Rule {
                rule_id,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        });
    }
    steps.reverse();
    let mut acc_step = 0u32;
    let mut acc_rhs = steps[0].rhs;
    for i in 1..n {
        let next_rhs = steps[i].rhs;
        let chain_idx = steps.len() as u32;
        steps.push(CertStep {
            lhs: CertTermId(n as u32),
            rhs: next_rhs,
            justification: CertJustification::Chain {
                step_ids: vec![acc_step, i as u32],
            },
        });
        acc_step = chain_idx;
        acc_rhs = next_rhs;
    }
    assert_eq!(acc_rhs, CertTermId(0));
    let cert = EGraphCert::new(terms, CertTermId(n as u32), CertTermId(0), steps);
    let mut policy = VerifyPolicy::strict_default();
    policy.custom_rules = rules;
    (cert, policy)
}

#[test]
fn f12_egraph_verify_custom_rules_lookup_linear() -> TestRes {
    let (probe_c, probe_p) = build_custom_rules_fixture(16);
    verify_egraph_cert(&probe_c, &probe_p)?;

    let report = check_scaling(
        "f12_egraph_verify_custom_rules",
        64,
        RUNS,
        build_custom_rules_fixture,
        |(cert, policy)| verify_egraph_cert(black_box(cert), black_box(policy)).ok(),
    )?;
    assert_linear(&report, true)
}

/// Builds a depth-`n` secret-tainted `Neg` tower with `x + 0 -> x` steps — verifies
/// `O(|terms| + |edges|)` upward secret propagation with zero depth blowup.
fn build_secret_taint_chain(n: usize) -> (EGraphCert, VerifyPolicy) {
    let mut terms = Vec::with_capacity(n + 3);
    terms.push(CertNode::Var(0)); // 0: secret
    terms.push(CertNode::ConstInt(Int::zero())); // 1: 0
    terms.push(CertNode::AcMulti(
        CertAcOp::Add,
        vec![CertTermId(0), CertTermId(1)],
    )); // 2: s + 0
    let mut cur = CertTermId(2);
    for _ in 0..n {
        let next = CertTermId(terms.len() as u32);
        terms.push(CertNode::Unary(CertUnaryOp::Neg, cur));
        cur = next;
    }
    // Single SecretSafe step: s + 0 -> s (leaves whole tower valid, exercises full secret taint index).
    let mut cert = EGraphCert::new(
        terms,
        CertTermId(2),
        CertTermId(0),
        vec![CertStep {
            lhs: CertTermId(2),
            rhs: CertTermId(0),
            justification: CertJustification::Rule {
                rule_id: 1,
                forward: true,
                safety: CertRewriteSafety::SecretSafe,
            },
        }],
    );
    cert.secret_vars = vec![0];
    cert.restamp_digest();
    let mut policy = VerifyPolicy::strict_default();
    policy.required_secret_vars = vec![0];
    (cert, policy)
}

#[test]
fn f3_egraph_verify_deep_secret_taint_chain_linear() -> TestRes {
    let (probe_c, probe_p) = build_secret_taint_chain(16);
    verify_egraph_cert(&probe_c, &probe_p)?;

    let report = check_scaling(
        "f3_egraph_verify_secret_chain",
        128,
        RUNS,
        build_secret_taint_chain,
        |(cert, policy)| verify_egraph_cert(black_box(cert), black_box(policy)).ok(),
    )?;
    assert_linear(&report, true)
}

#[test]
fn negative_control_quadratic_rejected() -> TestRes {
    let quad = check_scaling(
        "neg_verify_phase_c_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * 23 + j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
