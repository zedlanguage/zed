#![forbid(unsafe_code)]
//! Hardware-PMU `1x`-vs-`8x` scaling benchmarks for [`zed_verify::fptaylor`]
//! (`R6-03/fptaylor-bounds`):
//! 1. `O(N)` symbolic Taylor reverse sensitivity + interval + `R2` verification
//!    across `N = 64 -> 512` DAG nodes (`BytesExpectation::MustAllocate`).
//! 2. `O(N)` canonical BLAKE3 `FpTaylorCert` replay verification across
//!    `N = 64 -> 512` DAG nodes (`BytesExpectation::MustAllocate`).
//! 3. `O(N)` zero-allocation format unit-roundoff / `Fixed(m, n)` container
//!    bit-width validation across `N = 1,024 -> 8,192` descriptors
//!    (`BytesExpectation::ExpectZero` `0 -> 0 B`).
//! 4. Quadratic `O(N^2)` and `ExpectZero` negative controls proving every check
//!    can fail.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_num::{Int, Rat};
use zed_verify::{
    ErrorBudget, FixedFormat, FpFormat, FpNode, FpOp, FpTaylorCert, FpTaylorDag, Grade,
    RatInterval, certify_fptaylor, fixed_container_bits, verify_fptaylor_cert, verify_fptaylor_dag,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn build_chain_dag(n: usize) -> (FpTaylorDag, ErrorBudget) {
    let mut dag = FpTaylorDag::new();
    let domain = RatInterval {
        lo: Rat::new(Int::from(1), Int::from(2)).unwrap_or_else(|_| Rat::zero()),
        hi: Rat::one(),
    };
    let x = dag.push(FpNode::new(FpOp::Input { index: 0, domain }, FpFormat::F64));
    let c_add = dag.push(FpNode::new(
        FpOp::Const(Rat::new(Int::from(1), Int::from(16)).unwrap_or_else(|_| Rat::zero())),
        FpFormat::F64,
    ));
    let c_mul = dag.push(FpNode::new(
        FpOp::Const(Rat::new(Int::from(15), Int::from(16)).unwrap_or_else(|_| Rat::one())),
        FpFormat::F64,
    ));
    let mut cur = x;
    for i in 0..n {
        if i % 2 == 0 {
            cur = dag.push(FpNode::new(FpOp::Mul(cur, c_mul), FpFormat::F64));
        } else {
            cur = dag.push(FpNode::new(FpOp::Add(cur, c_add), FpFormat::F64));
        }
    }
    let _ = cur;
    let budget =
        ErrorBudget::Abs(Rat::new(Int::from(1), Int::from(1_000)).unwrap_or_else(|_| Rat::one()));
    (dag, budget)
}

fn build_cert_fixture(n: usize) -> Result<(FpTaylorDag, FpTaylorCert), Box<dyn Error>> {
    let (dag, budget) = build_chain_dag(n);
    let cert = certify_fptaylor(&dag, budget)?;
    Ok((dag, cert))
}

fn build_format_descriptors(n: usize) -> Vec<FpFormat> {
    let base = [
        FpFormat::F16,
        FpFormat::Bf16,
        FpFormat::F32,
        FpFormat::F64,
        FpFormat::Fixed(FixedFormat::signed(1, 15)),
        FpFormat::Fixed(FixedFormat::signed(9, 23)),
        FpFormat::Fixed(FixedFormat::unsigned(8, 8)),
        FpFormat::Fixed(FixedFormat::signed(16, 48)),
    ];
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        out.push(base[i % base.len()]);
    }
    out
}

fn assert_linear_alloc(label: &str, report: &ScalingReport) -> BenchRes {
    let bytes_ratio = report.bytes_ratio.unwrap_or(0.0);
    eprintln!(
        "[{label}] work={:.2}x ({} -> {} {:?}), bytes={:.2}x ({} -> {} B)",
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.metric,
        bytes_ratio,
        report.bytes_small,
        report.bytes_large
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio <= HARD_LIMIT_RATIO,
        "[{label}] work ratio {:.2}x exceeded hard cap {HARD_LIMIT_RATIO:.1}x",
        report.work_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "[{label}] work ratio {:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
        report.work_ratio
    );
    assert!(
        bytes_ratio <= PREFERRED_RATIO,
        "[{label}] bytes ratio {bytes_ratio:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
    );
    Ok(())
}

#[test]
fn fptaylor_verify_cert_replay_zero_alloc_and_negative_controls() -> BenchRes {
    // 1. O(N) verify_fptaylor_dag (N = 64 -> 512 nodes, MustAllocate).
    let rep_dag = check_scaling(
        "fptaylor_verify_dag",
        64,
        3,
        build_chain_dag,
        |(dag, budget)| {
            let res = verify_fptaylor_dag(dag, budget);
            assert!(res.is_ok());
            let _ = black_box(res);
        },
    )?;
    assert_linear_alloc("fptaylor_verify_dag", &rep_dag)?;
    assert!(
        rep_dag.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "ExpectZero MUST reject allocating DAG verification"
    );

    // 2. O(N) verify_fptaylor_cert canonical BLAKE3 replay (N = 64 -> 512 nodes, MustAllocate).
    let rep_cert = check_scaling(
        "fptaylor_verify_cert_replay",
        64,
        3,
        build_cert_fixture,
        |fixture| {
            assert!(fixture.is_ok());
            if let Ok((dag, cert)) = fixture {
                let res = verify_fptaylor_cert(dag, cert);
                assert_eq!(res, Ok(Grade::Proved));
                let _ = black_box(res);
            }
        },
    )?;
    assert_linear_alloc("fptaylor_verify_cert_replay", &rep_cert)?;

    // 3. O(N) zero-alloc format roundoff / Fixed(m, n) container width check (1,024 -> 8,192).
    let rep_zero = check_scaling(
        "fptaylor_format_validation_zero_alloc",
        1_024,
        3,
        build_format_descriptors,
        |formats| {
            let mut acc = 0u64;
            for &fmt in formats {
                let u = u64::from(fmt.unit_roundoff_neg_exp2().unwrap_or(0));
                let eta = u64::from(fmt.abs_error_neg_exp2().unwrap_or(0));
                let width = match fmt {
                    FpFormat::Fixed(ff) => {
                        u64::from(fixed_container_bits(ff).map_or(0, |c| c.bits()))
                    }
                    _ => 0,
                };
                acc = acc.wrapping_add(u.wrapping_add(eta).wrapping_add(width));
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[fptaylor_format_validation_zero_alloc] work={:.2}x ({} -> {} {:?}), bytes={} -> {} B",
        rep_zero.work_ratio,
        rep_zero.work_small,
        rep_zero.work_large,
        rep_zero.metric,
        rep_zero.bytes_small,
        rep_zero.bytes_large
    );
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_zero.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_eq!(rep_zero.bytes_small, 0);
    assert_eq!(rep_zero.bytes_large, 0);
    assert!(rep_zero.work_ratio <= PREFERRED_RATIO);

    // 4. Negative controls: O(N^2) work rejection + ExpectZero allocation rejection.
    let quad = check_scaling(
        "neg_ctrl_quadratic_fptaylor",
        160,
        3,
        |n| vec![1u64; n],
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad {
        Err(err) => eprintln!("[neg_ctrl_quadratic_fptaylor] rejected as expected: {err}"),
        Ok(rep) => {
            assert!(
                rep.work_ratio > HARD_LIMIT_RATIO,
                "quadratic negative control must exceed {HARD_LIMIT_RATIO:.1}x, got {:.2}x",
                rep.work_ratio
            );
        }
    }

    let alloc_ctrl = check_scaling(
        "neg_ctrl_expect_zero_fptaylor",
        128,
        3,
        |n| n,
        |&n| {
            let v = vec![1u8; n];
            black_box(v)
        },
    )?;
    assert!(
        alloc_ctrl
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "heap allocation under ExpectZero MUST fail assert_bytes"
    );
    Ok(())
}
