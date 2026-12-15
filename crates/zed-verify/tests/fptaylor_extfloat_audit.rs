//! Adversarial soundness regression tests & hardware-PMU `1x -> 8x` scaling
//! benchmarks for `fptaylor` extended-float (`E8M0`, `F8E4M3Fn`) verification.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;
use std::sync::Mutex;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_num::{FloatFormat, Int, Rat};
use zed_verify::fptaylor::is_exact_const_in_format;
use zed_verify::{
    ErrorBudget, FpFormat, FpNode, FpOp, FpTaylorDag, FpTaylorError, RatInterval,
    verify_fptaylor_dag,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;
static SCALING_LOCK: Mutex<()> = Mutex::new(());

fn rat(n: i64) -> Rat {
    Rat::from_int(Int::from(n))
}

fn iv(lo: i64, hi: i64) -> RatInterval {
    RatInterval {
        lo: rat(lo),
        hi: rat(hi),
    }
}

#[test]
fn e8m0_rejects_zero_and_negative_constants_as_exact() {
    let fmt = FpFormat::ExtFloat(FloatFormat::E8M0);
    assert!(
        !is_exact_const_in_format(&rat(0), fmt),
        "E8M0 has no zero encoding (0 maps to NaN/2^-127)"
    );
    assert!(
        !is_exact_const_in_format(&rat(-2), fmt),
        "E8M0 is unsigned and cannot represent -2"
    );
    assert!(
        is_exact_const_in_format(&rat(4), fmt),
        "positive power of 2 is exact in E8M0"
    );
}

#[test]
fn e8m0_neg_node_is_not_rounding_free() {
    let fmt = FpFormat::ExtFloat(FloatFormat::E8M0);
    let neg_node = FpNode::new(FpOp::Neg(0), fmt);
    assert!(
        !neg_node.is_rounding_free(),
        "Neg on unsigned E8M0 cannot be rounding-free"
    );
    let abs_node = FpNode::new(FpOp::Abs(0), fmt);
    assert!(abs_node.is_rounding_free());
}

#[test]
fn e8m0_dag_rejects_non_positive_perturbed_intervals() -> TestRes {
    let fmt = FpFormat::ExtFloat(FloatFormat::E8M0);
    let budget = ErrorBudget::Abs(rat(100));

    // Case 1: Input interval containing zero [0, 2].
    let dag_zero = FpTaylorDag {
        nodes: vec![FpNode::new(
            FpOp::Input {
                index: 0,
                domain: iv(0, 2),
            },
            fmt,
        )],
    };
    let res = verify_fptaylor_dag(&dag_zero, &budget);
    assert!(
        matches!(
            res,
            Err(FpTaylorError::DomainViolation {
                op: "e8m0_non_positive",
                node: 0,
                ..
            })
        ),
        "expected e8m0_non_positive DomainViolation for [0, 2], got {res:?}"
    );

    // Case 2: Negation of positive E8M0 input [1, 2] -> [-2, -1].
    let dag_neg = FpTaylorDag {
        nodes: vec![
            FpNode::new(
                FpOp::Input {
                    index: 0,
                    domain: iv(1, 2),
                },
                fmt,
            ),
            FpNode::new(FpOp::Neg(0), fmt),
        ],
    };
    let res = verify_fptaylor_dag(&dag_neg, &budget);
    assert!(
        matches!(
            res,
            Err(FpTaylorError::DomainViolation {
                op: "e8m0_non_positive",
                node: 1,
                ..
            })
        ),
        "expected e8m0_non_positive DomainViolation for Neg([1, 2]), got {res:?}"
    );

    // Case 3: Subtraction whose perturbed range touches 0: [1, 2] - [1, 2] = [-1, 1].
    let dag_sub = FpTaylorDag {
        nodes: vec![
            FpNode::new(
                FpOp::Input {
                    index: 0,
                    domain: iv(1, 2),
                },
                fmt,
            ),
            FpNode::new(
                FpOp::Input {
                    index: 1,
                    domain: iv(1, 2),
                },
                fmt,
            ),
            FpNode::new(FpOp::Sub(0, 1), fmt),
        ],
    };
    let res = verify_fptaylor_dag(&dag_sub, &budget);
    assert!(
        matches!(
            res,
            Err(FpTaylorError::DomainViolation {
                op: "e8m0_non_positive",
                node: 2,
                ..
            })
        ),
        "expected e8m0_non_positive DomainViolation for Sub([1,2],[1,2]), got {res:?}"
    );

    // Case 4: Strictly positive E8M0 Mul([4, 5], [4, 5]) = [16, 25] stays > 0 under E8M0 rounding.
    let dag_ok = FpTaylorDag {
        nodes: vec![
            FpNode::new(
                FpOp::Input {
                    index: 0,
                    domain: iv(4, 5),
                },
                fmt,
            ),
            FpNode::new(
                FpOp::Input {
                    index: 1,
                    domain: iv(4, 5),
                },
                fmt,
            ),
            FpNode::new(FpOp::Mul(0, 1), fmt),
        ],
    };
    let rep = verify_fptaylor_dag(&dag_ok, &budget)?;
    assert_eq!(rep.node_count, 3);
    Ok(())
}

#[test]
fn f8e4m3fn_rejects_max_exponent_nan_constant() {
    let fmt = FpFormat::ExtFloat(FloatFormat::F8E4M3Fn);
    assert!(
        !is_exact_const_in_format(&rat(480), fmt),
        "480 (exp=15, mant=7) is NaN in F8E4M3Fn"
    );
    assert!(
        !is_exact_const_in_format(&rat(-480), fmt),
        "-480 (exp=15, mant=7) is NaN in F8E4M3Fn"
    );
    assert!(
        is_exact_const_in_format(&rat(448), fmt),
        "448 (exp=15, mant=6) is the maximum finite value in F8E4M3Fn"
    );
    assert!(
        is_exact_const_in_format(&rat(-448), fmt),
        "-448 is the minimum finite value in F8E4M3Fn"
    );
}

fn build_e8m0_add_chain(n: usize) -> (FpTaylorDag, ErrorBudget) {
    let fmt = FpFormat::ExtFloat(FloatFormat::E8M0);
    let mut nodes = Vec::with_capacity(n + 1);
    nodes.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: iv(1, 2),
        },
        fmt,
    ));
    for i in 0..n {
        let prev = u32::try_from(i).unwrap_or(0);
        nodes.push(FpNode::new(FpOp::Add(prev, 0), fmt));
    }
    (FpTaylorDag { nodes }, ErrorBudget::Abs(rat(1_000_000_000)))
}

fn assert_linear(report: &ScalingReport) -> TestRes {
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
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report.bytes_ratio.ok_or("expected bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

#[test]
fn scaling_fptaylor_e8m0_chain_linear_1x_to_8x() -> TestRes {
    let _guard = SCALING_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let report = check_scaling(
        "fptaylor_e8m0_chain",
        128,
        RUNS,
        build_e8m0_add_chain,
        |(dag, budget)| verify_fptaylor_dag(black_box(dag), black_box(budget)).ok(),
    )?;
    assert_linear(&report)
}

#[test]
fn scaling_negative_control_rejects_quadratic_work() -> TestRes {
    let _guard = SCALING_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let quad = check_scaling(
        "neg_fptaylor_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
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
