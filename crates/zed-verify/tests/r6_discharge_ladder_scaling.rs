//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `zed_verify::discharge` (`R6-03/discharge-ladder`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_allocating,
};
use zed_intern::Interner;
use zed_verify::{
    BinOp, BinderDomain, BuildPolicy, DecisionClause, DecisionListClaim, DecisionListSpec,
    DischargeConfig, DischargeRequest, DischargeVerdict, ObligationBinder, ObligationCategory,
    ProofExpr, discharge_obligation, evaluate_tier_policy, shrink_collection_halving,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct BatchInput {
    reqs: Vec<DischargeRequest<'static>>,
    cfg: DischargeConfig,
}

fn build_discharge_batch(n: usize) -> BatchInput {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let o1 = interner.intern("o1");
    let o2 = interner.intern("o2");
    let p_fn = interner.intern("p");
    let cfg = DischargeConfig::default();

    let mut reqs = Vec::with_capacity(n);
    for i in 0..n {
        match i % 4 {
            0 => {
                // Rung 1 finite bool tautology
                reqs.push(DischargeRequest::soundness(
                    format!("b_{i}"),
                    vec![ObligationBinder::new(x, BinderDomain::Bool)],
                    ProofExpr::eq(ProofExpr::var(x), ProofExpr::var(x)),
                ));
            }
            1 => {
                // Rung 2 sparse polynomial commutativity
                reqs.push(DischargeRequest::soundness(
                    format!("p_{i}"),
                    vec![
                        ObligationBinder::new(x, BinderDomain::Int),
                        ObligationBinder::new(y, BinderDomain::Int),
                    ],
                    ProofExpr::eq(
                        ProofExpr::binary(BinOp::Add, ProofExpr::var(x), ProofExpr::var(y)),
                        ProofExpr::binary(BinOp::Add, ProofExpr::var(y), ProofExpr::var(x)),
                    ),
                ));
            }
            2 => {
                // Rung 2 Stirling falling-factorial congruence `(x^3 - x) mod 6 == 0`
                let x3 = ProofExpr::binary(
                    BinOp::Mul,
                    ProofExpr::var(x),
                    ProofExpr::binary(BinOp::Mul, ProofExpr::var(x), ProofExpr::var(x)),
                );
                reqs.push(DischargeRequest::soundness(
                    format!("s_{i}"),
                    vec![ObligationBinder::new(x, BinderDomain::Int)],
                    ProofExpr::eq(
                        ProofExpr::binary(
                            BinOp::ModEuclid,
                            ProofExpr::binary(BinOp::Sub, x3, ProofExpr::var(x)),
                            ProofExpr::int_lit(6),
                        ),
                        ProofExpr::int_lit(0),
                    ),
                ));
            }
            _ => {
                // Rung 5 ordered decision-list bypass
                let mut req = DischargeRequest::soundness(
                    format!("d_{i}"),
                    vec![
                        ObligationBinder::new(x, BinderDomain::Int),
                        ObligationBinder::new(y, BinderDomain::Int),
                    ],
                    ProofExpr::eq(
                        ProofExpr::call(p_fn, vec![ProofExpr::var(x), ProofExpr::var(y)]),
                        ProofExpr::call(p_fn, vec![ProofExpr::var(y), ProofExpr::var(x)]),
                    ),
                );
                req.decision_list = Some(DecisionListSpec {
                    op: p_fn,
                    clauses: vec![
                        DecisionClause {
                            key_rank: 1,
                            outcome: o1,
                        },
                        DecisionClause {
                            key_rank: 2,
                            outcome: o2,
                        },
                    ],
                    claim: DecisionListClaim::Commutative,
                });
                reqs.push(req);
            }
        }
    }
    BatchInput { reqs, cfg }
}

#[test]
fn discharge_ladder_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(n) scaling of discharging 32 -> 256 mixed obligations across Rungs 1, 2 (poly + Stirling), and 5.
    //    Returns `Vec<DischargeVerdict>` so drop/teardown stays strictly outside the measured closure.
    let rep_batch = check_scaling_allocating(
        "discharge_ladder_mixed_32_to_256",
        32,
        5,
        build_discharge_batch,
        |input| {
            let mut out: Vec<DischargeVerdict> = Vec::with_capacity(input.reqs.len());
            for req in &input.reqs {
                let v = discharge_obligation(req, &input.cfg);
                assert!(v.is_proved());
                out.push(v);
            }
            out
        },
    )?;
    rep_batch.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    eprintln!(
        "[discharge_ladder_mixed_32_to_256] work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep_batch.work_ratio,
        rep_batch.work_small,
        rep_batch.work_large,
        rep_batch.bytes_ratio,
        rep_batch.bytes_small,
        rep_batch.bytes_large
    );

    // 2. O(n log n) halving shrinker on 1024 -> 8192 elements (opposite-ends pair witness).
    let rep_shrink = check_scaling_allocating(
        "halving_shrinker_1024_to_8192",
        1024,
        5,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |src| {
            let last = (src.len() as u64) - 1;
            let (shrunk, steps) =
                shrink_collection_halving(src, |xs| xs.contains(&0) && xs.contains(&last));
            assert_eq!(shrunk.len(), 2);
            (shrunk, steps)
        },
    )?;
    rep_shrink.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    eprintln!(
        "[halving_shrinker_1024_to_8192] work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep_shrink.work_ratio,
        rep_shrink.work_small,
        rep_shrink.work_large,
        rep_shrink.bytes_ratio,
        rep_shrink.bytes_small,
        rep_shrink.bytes_large
    );

    // 3. O(1) zero-allocation tier policy evaluation (`ExpectZero`).
    let rep_o1 = check_scaling(
        "tier_policy_lookup_o1_zero_alloc",
        64,
        5,
        |n| {
            (
                n,
                [
                    BuildPolicy::DEFAULT,
                    BuildPolicy::STRICT,
                    BuildPolicy::TOTAL,
                    BuildPolicy::TOTAL.with_preallocated(true),
                ],
                [
                    ObligationCategory::SoundnessOrSafety,
                    ObligationCategory::WrittenTrust,
                    ObligationCategory::UnprovedTermination,
                    ObligationCategory::PreallocatedMemoryBound,
                ],
            )
        },
        |(n, policies, cats)| {
            let mut acc = 0usize;
            for i in 0..512 {
                let p = policies[(i + *n) & 3];
                let c = cats[i & 3];
                if evaluate_tier_policy(p, c, (i & 4) != 0).is_reject() {
                    acc += 1;
                }
            }
            acc
        },
    )?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[tier_policy_lookup_o1_zero_alloc] work={:.2}x ({} -> {}), bytes={} -> {} B",
        rep_o1.work_ratio,
        rep_o1.work_small,
        rep_o1.work_large,
        rep_o1.bytes_small,
        rep_o1.bytes_large
    );

    // 4. Negative control A: quadratic O(n^2) workload MUST FAIL `< 10.5x`!
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_single_elem_shrink",
        64,
        3,
        |n| n,
        |&n| {
            let mut work = 0u64;
            for i in 0..n {
                for j in 0..n {
                    work = work.wrapping_add(((i ^ j) as u64).wrapping_mul(3));
                }
            }
            black_box(work)
        },
    );
    match neg_quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[neg_ctrl_quadratic_single_elem_shrink] rejected as expected: {ratio:.2}x");
        }
        other => {
            return Err(
                format!("quadratic negative control unexpectedly passed: {other:?}").into(),
            );
        }
    }

    // 5. Negative control B: `ExpectZero` MUST FAIL when a closure allocates!
    let rep_alloc = check_scaling(
        "neg_ctrl_expect_zero_alloc",
        64,
        3,
        |n| n,
        |&n| vec![1u8; n],
    )?;
    assert!(
        matches!(
            rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control unexpectedly passed"
    );
    Ok(())
}
