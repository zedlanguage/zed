#![forbid(unsafe_code)]
//! Hardware-PMU `1x -> 8x` scaling benchmark for `PB21 / P0-5`:
//! Rung 2 `collect_nonneg_premises` must fail fast in linear `O(P)` time and
//! memory when `P = 256 -> 2048` premises exceed `expansion_work_bound`.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_intern::Interner;
use zed_verify::{
    BinOp, BinderDomain, DischargeConfig, DischargeRequest, ObligationBinder, ProofExpr,
    RefusalClass, discharge_obligation,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct PremiseBenchInput {
    req: DischargeRequest<'static>,
    cfg: DischargeConfig,
}

fn build_premise_input(n: usize) -> PremiseBenchInput {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let vx = ProofExpr::var(x);
    let goal = ProofExpr::binary(
        BinOp::Ge,
        ProofExpr::binary(BinOp::Mul, vx.clone(), vx.clone()),
        ProofExpr::int_lit(1),
    );
    let mut req = DischargeRequest::soundness(
        "rung2_premise_scale",
        vec![ObligationBinder::new(x, BinderDomain::Int)],
        goal,
    );
    req.premises = (1..=n as i64)
        .map(|i| ProofExpr::binary(BinOp::Ge, vx.clone(), ProofExpr::int_lit(i)))
        .collect();
    PremiseBenchInput {
        req,
        cfg: DischargeConfig::default(),
    }
}

fn assert_linear(label: &str, report: &ScalingReport) -> BenchRes {
    let br = report.bytes_ratio.unwrap_or(0.0);
    eprintln!(
        "[{label}] work={:.2}x ({} -> {} {:?}), bytes={:.2}x ({} -> {} B)",
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.metric,
        br,
        report.bytes_small,
        report.bytes_large
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(report.work_ratio < HARD_LIMIT_RATIO);
    assert!(report.work_ratio <= PREFERRED_RATIO);
    assert!(br <= PREFERRED_RATIO);
    Ok(())
}

#[test]
fn rung2_premise_count_256_to_2048_scales_linearly_with_controls() -> BenchRes {
    let report = check_scaling_allocating(
        "rung2_premise_count_256_to_2048",
        256,
        5,
        build_premise_input,
        |inp| {
            let v = discharge_obligation(black_box(&inp.req), black_box(&inp.cfg));
            assert!(matches!(
                v.refusal.as_ref().map(|r| &r.class),
                Some(RefusalClass::ExpansionWorkExceeded { .. })
            ));
            black_box(v)
        },
    )?;
    assert_linear("rung2_premise_count_256_to_2048", &report)?;
    assert!(report.assert_bytes(BytesExpectation::ExpectZero).is_err());

    // Quadratic O(P^2) negative control proving check_scaling rejects pairwise blowup.
    let quad = check_scaling(
        "rung2_pairwise_quad_negative_control",
        128,
        3,
        |n| (1..=n as i64).collect::<Vec<_>>(),
        |ps| {
            let mut sum = 0i64;
            for i in 0..ps.len() {
                for j in (i + 1)..ps.len() {
                    sum = sum.wrapping_add(ps[i].wrapping_add(ps[j]));
                }
            }
            black_box(sum)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "check_scaling must reject O(P^2) negative control, got {quad:?}"
    );
    Ok(())
}
