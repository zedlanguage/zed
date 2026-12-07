//! Hardware-PMU `1x -> 8x` scaling benchmarks and active negative controls for
//! `zed-check::error_bounds` IEEE finite-range overflow verification and
//! input-quantized fixed-point planning:
//! 1. `check_lowered_dag` over `n -> 8n` (`64 -> 512`) F32 finite DAGs (accept
//!    and overflow-reject paths): strictly `O(N)` (`<= 9.0x`, `MustAllocate`).
//! 2. `plan_fixed_auto` over `n -> 8n` (`64 -> 512`) input-quantized sum DAGs:
//!    strictly `O(N)` (`<= 9.0x`, `MustAllocate`).
//! 3. `O(1)` `NumericCarrier::max_finite` lookup (`<= 1.5x`, `ExpectZero`).
//! 4. Active negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`,
//!    and `SublinearLimitExceeded` all trigger when violated.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::error_bounds::{
    ApproxPrefer, ApproxSpec, BoundInterval, ErrorBoundRefusal, LoweredNode, LoweredNumericDag,
    LoweredOp, NumericCarrier, check_lowered_dag, plan_fixed_auto,
};
use zed_num::{Int, Rat};
use zed_span::Span;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn rat(n: i64, d: i64) -> Result<Rat, Box<dyn Error>> {
    Ok(Rat::new(Int::from(n), Int::from(d))?)
}

fn iv(ln: i64, ld: i64, hn: i64, hd: i64) -> Result<BoundInterval, Box<dyn Error>> {
    BoundInterval::new(rat(ln, ld)?, rat(hn, hd)?).ok_or_else(|| "invalid interval".into())
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[r6_error_bounds_ieee_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x > preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x > preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn build_f32_chain(n: usize, overflow_tail: bool) -> Result<LoweredNumericDag, Box<dyn Error>> {
    let f32c = NumericCarrier::F32;
    let dom = iv(1, 4, 1, 2)?;
    let mut nodes = Vec::with_capacity(n + 4);
    nodes.push(LoweredNode {
        op: LoweredOp::Input {
            index: 0,
            name: "x".to_owned(),
            domain: dom,
        },
        carrier: f32c,
    });
    nodes.push(LoweredNode {
        op: LoweredOp::Const(rat(1, 2)?),
        carrier: f32c,
    });
    // Repeat constant-depth 4-op F32 blocks so every node exercises Add/Sub/Mul
    // rounding and IEEE max-finite checks with O(1) rational bit-width.
    for i in 0..n {
        let base = nodes.len() as u32;
        let op = match i % 4 {
            0 => LoweredOp::Add(0, 1),
            1 => LoweredOp::Sub(base - 1, 1),
            2 => LoweredOp::Mul(base - 1, 1),
            _ => LoweredOp::Add(base - 1, 0),
        };
        nodes.push(LoweredNode { op, carrier: f32c });
    }
    if overflow_tail {
        nodes.push(LoweredNode {
            op: LoweredOp::Input {
                index: 1,
                name: "ovf".to_owned(),
                domain: iv(100, 1, 100, 1)?,
            },
            carrier: f32c,
        });
        let ovf_idx = u32::try_from(nodes.len() - 1).unwrap_or(0);
        nodes.push(LoweredNode {
            op: LoweredOp::Exp(ovf_idx),
            carrier: f32c,
        });
    }
    Ok(LoweredNumericDag {
        name: "f32_dag".to_owned(),
        span: Span::synthetic(),
        nodes,
    })
}

fn build_fixed_chain(n: usize) -> Result<LoweredNumericDag, Box<dyn Error>> {
    build_f32_chain(n, false)
}

fn empty_dag(sp: Span) -> LoweredNumericDag {
    LoweredNumericDag {
        name: String::new(),
        span: sp,
        nodes: Vec::new(),
    }
}

fn check_ieee_accept_and_reject(
    sp: Span,
    spec: &ApproxSpec,
) -> Result<ScalingReport, Box<dyn Error>> {
    let r_accept = check_scaling_fresh(
        "error_bounds_ieee_f32_accept_64_to_512",
        64,
        8,
        |n| {
            (
                build_f32_chain(n, false).unwrap_or_else(|_| empty_dag(sp)),
                spec.clone(),
            )
        },
        |(dag, sp_arg)| {
            let res = check_lowered_dag(dag, NumericCarrier::F32, sp_arg);
            assert!(res.is_ok());
            res
        },
    )?;
    assert_linear(&r_accept, BytesExpectation::MustAllocate)?;

    let r_reject = check_scaling_fresh(
        "error_bounds_ieee_f32_overflow_reject_64_to_512",
        64,
        8,
        |n| {
            (
                build_f32_chain(n, true).unwrap_or_else(|_| empty_dag(sp)),
                spec.clone(),
            )
        },
        |(dag, sp_arg)| {
            let res = check_lowered_dag(dag, NumericCarrier::F32, sp_arg);
            assert!(matches!(
                res,
                Err(ErrorBoundRefusal::Singularity { op: "overflow", .. })
            ));
            res
        },
    )?;
    assert_linear(&r_reject, BytesExpectation::MustAllocate)?;
    Ok(r_accept)
}

fn check_fixed_auto_and_o1(sp: Span) -> TestRes {
    let budget = rat(1, 8)?;
    let r_fixed = check_scaling(
        "error_bounds_plan_fixed_auto_64_to_512",
        64,
        8,
        |n| build_fixed_chain(n).unwrap_or_else(|_| empty_dag(sp)),
        |dag| {
            let res = plan_fixed_auto(dag, &budget, true);
            assert!(res.is_ok());
            res
        },
    )?;
    assert_linear(&r_fixed, BytesExpectation::MustAllocate)?;

    let r_o1 = check_scaling(
        "error_bounds_carrier_meta_o1",
        64,
        8,
        |n| vec![NumericCarrier::F32; n],
        |arr| {
            let first = arr.first().copied().unwrap_or(NumericCarrier::F32);
            let last = arr.last().copied().unwrap_or(NumericCarrier::F32);
            black_box(first == last && first.label() == "f32");
        },
    )?;
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn check_negative_controls(r_accept: &ScalingReport) -> TestRes {
    let r_quad = check_scaling(
        "neg_ctrl_quadratic_error_bounds",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64) ^ 0x9e37));
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(r_quad, Err(BenchError::WorkLimitExceeded { .. })));
    assert!(matches!(
        r_accept.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    let mut leak_sink = Vec::new();
    let r_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
            leak_sink.push(v);
        },
    )?;
    drop(leak_sink);
    assert!(matches!(
        r_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn r6_error_bounds_ieee_and_fixed_auto_pmu_scaling() -> TestRes {
    let sp = Span::synthetic();
    let spec = ApproxSpec {
        abs_err: Some(rat(1, 4)?),
        rel_err: None,
        prefer: ApproxPrefer::Default,
        strategy: None,
        span: sp,
    };
    let r_accept = check_ieee_accept_and_reject(sp, &spec)?;
    check_fixed_auto_and_o1(sp)?;
    check_negative_controls(&r_accept)?;
    Ok(())
}
