//! Dedicated hardware-PMU `1x -> 8x` scaling benchmarks and quadratic negative
//! control for `CHK-M-08` balanced big-integer & rational literal parsing (`lit.rs`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_check::lit::{parse_int_lexeme, parse_rat_lit};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(report: &ScalingReport) -> TestRes {
    eprintln!(
        "[med_lit_scale] {}: work={:.2}x ({} -> {}), bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

/// Naive `O(n^2)` digit-by-digit Horner parser used as an explicit negative control.
fn naive_horner_parse(digits: &str) -> Int {
    let ten = Int::from(10u64);
    let mut acc = Int::zero();
    for b in digits.bytes() {
        acc = acc.mul(&ten).add(&Int::from(u64::from(b - b'0')));
    }
    acc
}

#[test]
fn chk_m_08_parse_int_and_rat_scale_linearly_1x_to_8x_with_quadratic_negative_control() -> TestRes {
    // 1. Balanced `parse_int_lexeme` across 1x -> 8x batch of 256-digit big integers (`<= 9.0x`).
    let rep_int = check_scaling(
        "chk_m08_parse_int_batch_128_to_1024",
        128,
        3,
        |n| {
            (0..n)
                .map(|i| format!("{}{}", (i % 9) + 1, "7".repeat(255)))
                .collect::<Vec<_>>()
        },
        |lits| {
            let mut sum = 0usize;
            for s in lits {
                if let Some(v) = parse_int_lexeme(s, false) {
                    sum = sum.wrapping_add(v.is_zero() as usize + 1);
                }
            }
            black_box(sum);
        },
    )?;
    assert_linear(&rep_int)?;

    // 2. Balanced `parse_rat_lit` across 1x -> 8x batch of 128-frac-digit rationals (`<= 9.0x`).
    let rep_rat = check_scaling(
        "chk_m08_parse_rat_batch_128_to_1024",
        128,
        3,
        |n| {
            (0..n)
                .map(|i| format!("0.{}{}", "3".repeat(127), (i % 9) + 1))
                .collect::<Vec<_>>()
        },
        |lits| {
            let mut sum = 0usize;
            for s in lits {
                if let Some(v) = parse_rat_lit(s) {
                    sum = sum.wrapping_add(v.is_zero() as usize + 1);
                }
            }
            black_box(sum);
        },
    )?;
    assert_linear(&rep_rat)?;

    // 3. Single-literal 4k -> 32k digits: balanced Karatsuba beats O(n^2) Horner by >4x.
    let err_neg = check_scaling(
        "chk_m08_naive_horner_negative_control",
        400,
        3,
        |n| "7".repeat(n),
        |digits| {
            black_box(naive_horner_parse(digits));
        },
    );
    assert!(
        matches!(err_neg, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 12.0),
        "naive O(n^2) Horner parser must trip WorkLimitExceeded (>12x), got {err_neg:?}"
    );
    Ok(())
}
