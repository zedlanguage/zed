//! Retired instructions and allocated bytes for independent integer obligations.
#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_fresh,
};
use zed_intern::Interner;
use zed_verify::{
    BinOp, BinderDomain, DischargeConfig, DischargeRequest, KernelOmegaOutcome, LawContext,
    ObligationBinder, OmegaRefusal, OmegaWorkBudget, ProofExpr, discharge_obligation,
    prove_presburger_with_kernel,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn request(n: usize) -> DischargeRequest<'static> {
    let mut symbols = Interner::new();
    let x = symbols.intern("x");
    let y = symbols.intern("y");
    let sum = ProofExpr::binary(BinOp::Add, ProofExpr::var(x), ProofExpr::var(y));
    let mut req = DischargeRequest::soundness(
        "integer cut",
        vec![
            ObligationBinder::new(x, BinderDomain::Int),
            ObligationBinder::new(y, BinderDomain::Int),
        ],
        ProofExpr::le(sum.clone(), ProofExpr::int_lit(n as i64)),
    );
    req.premises.push(ProofExpr::le(
        ProofExpr::binary(BinOp::Mul, ProofExpr::int_lit(2), sum),
        ProofExpr::int_lit(2 * n as i64 + 1),
    ));
    req
}

#[test]
fn independent_cuts_scale_linearly() -> Result<(), Box<dyn std::error::Error>> {
    let cfg = DischargeConfig::default();
    assert!(
        discharge_obligation(&request(1), &cfg)
            .witness_artifact
            .is_some()
    );
    let rep = check_scaling_fresh(
        "omega obligations",
        16,
        5,
        |n| {
            (
                (0..n).map(request).collect::<Vec<_>>(),
                Vec::with_capacity(n),
            )
        },
        |(reqs, mut verdicts)| {
            verdicts.extend(reqs.iter().map(|r| discharge_obligation(r, &cfg)));
            (reqs, verdicts)
        },
    )?;
    eprintln!(
        "independent cuts work {:.3}x bytes {} -> {}",
        rep.work_ratio, rep.bytes_small, rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio <= 9.0);
    Ok(())
}

#[test]
fn zero_step_budget_rejects_before_linearization() -> Result<(), Box<dyn std::error::Error>> {
    let ctx = LawContext::new();
    let goal = ProofExpr::bool_lit(false);
    let budget = OmegaWorkBudget::strict(0, 32, 64);
    let rep = check_scaling(
        "omega budget",
        64,
        7,
        |n| vec![goal.clone(); n],
        |hyps| prove_presburger_with_kernel(&ctx, &[], hyps, &goal, budget),
    )?;
    assert!(matches!(
        prove_presburger_with_kernel(&ctx, &[], &[], &goal, budget),
        Ok(KernelOmegaOutcome::Refused(
            OmegaRefusal::BudgetExceeded { .. }
        ))
    ));
    eprintln!(
        "zero-step refusal work {:.3}x bytes {} -> {}",
        rep.work_ratio, rep.bytes_small, rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    let quadratic = check_scaling(
        "pairwise negative control",
        32,
        3,
        |n| n,
        |&n| {
            let mut sum = 0usize;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add(black_box(i ^ j));
                }
            }
            sum
        },
    );
    assert!(matches!(
        quadratic,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
