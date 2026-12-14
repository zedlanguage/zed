//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls
//! for the `zed-types` audit changes:
//! - Linear `O(n)` duplicate-name detection in `FiniteLattice::chain`
//! - Zero-allocation `O(1)` lattice table queries (`le` / `join` / `widen`)
//! - Negative controls: quadratic work-limit failure and `ExpectZero` allocation failure

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh, keep,
};
use zed_types::FiniteLattice;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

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
        "{} work_ratio {:.2}x exceeded preferred {:.1}x (hard cap {:.1}x)",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report.bytes_ratio.ok_or("expected bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

#[test]
fn finite_lattice_duplicate_name_check_scales_linearly() -> TestRes {
    let report = check_scaling_fresh(
        "finite_lattice_duplicate_name_check",
        256,
        RUNS,
        |n| {
            let mut names: Vec<String> = (0..n).map(|i| format!("elem_{i}")).collect();
            names.push("elem_0".to_owned());
            names
        },
        |names| {
            let res = FiniteLattice::chain(names);
            assert!(res.is_err());
            keep(&res);
            res
        },
    )?;
    assert_linear(&report)
}

#[test]
fn finite_lattice_table_lookups_are_o1_zero_alloc() -> TestRes {
    let report = check_scaling(
        "finite_lattice_table_lookups",
        16,
        RUNS,
        |n| {
            let names: Vec<String> = (0..n).map(|i| format!("e{i}")).collect();
            FiniteLattice::chain(names).expect("valid unique chain")
        },
        |lat| {
            let top = lat.top();
            let mut acc = 0u64;
            for _ in 0..256 {
                let a = black_box(0u16);
                let b = black_box(top);
                acc = acc
                    .wrapping_add(u64::from(lat.le(a, b)))
                    .wrapping_add(u64::from(lat.join(a, b)))
                    .wrapping_add(u64::from(lat.widen(a, b)));
            }
            keep(&acc);
            acc
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes=({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    assert!(
        report.work_ratio <= 1.5,
        "O(1) lattice lookup work_ratio {:.2}x exceeded 1.5x",
        report.work_ratio
    );
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn negative_controls_quadratic_work_and_unexpected_alloc_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_srt_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on O(n^2) loop, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_srt_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push(black_box(i as u64));
            }
            keep(&v);
            v.len()
        },
    )?;
    let alloc_check = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_check, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation under ExpectZero, got {alloc_check:?}"
    );
    Ok(())
}
