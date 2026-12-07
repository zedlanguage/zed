//! Pinned `1x -> 8x` hardware-PMU scaling benchmarks proving `compute_unit_export_address`
//! scales linearly/quasi-linearly (`<= 9.0x` preferred / `< 10.5x` hard cap) on:
//! 1. Symmetric local SCC ring (`256 -> 2,048`);
//! 2. Distinguished local SCC ring (`256 -> 2,048`);
//! 3. `N / 16` disjoint 16-member rings (`256 -> 2,048`, exercising the bounded 1-WL path).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, keep,
};
use zed_intern::StringInterner;
use zed_resolve::compute_unit_export_address;
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn parse_unit_src(src: &str) -> (StringInterner, ParseOutput) {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse error: {:?}", parsed.errors);
    (interner, parsed)
}

fn check_hash_report(report: &ScalingReport) -> Result<(), BenchError> {
    println!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(report.work_ratio < HARD_LIMIT_RATIO);
    assert!(report.bytes_ratio.is_some_and(|r| r < HARD_LIMIT_RATIO));
    Ok(())
}

fn run_export_hash_case(
    name: &'static str,
    build_src: fn(usize) -> String,
) -> Result<(), BenchError> {
    let rep = check_scaling(
        name,
        256,
        3,
        |n| parse_unit_src(&build_src(n)),
        |(interner, parsed)| {
            let d = compute_unit_export_address(
                black_box(&parsed.arena),
                black_box(&parsed.top_decls),
                black_box(interner),
            );
            keep(&d);
            d
        },
    )?;
    check_hash_report(&rep)
}

fn build_sym_ring_src(s: usize) -> String {
    let mut src = String::with_capacity(s * 42);
    for i in 0..s {
        let next = (i + 1) % s;
        let _ = writeln!(src, "local f{i}(x: int) -> int = f{next}(x);");
    }
    src.push_str("e() -> int = f0(1);\n");
    src
}

fn build_dist_ring_src(s: usize) -> String {
    let mut src = String::with_capacity(s * 44);
    for i in 0..s {
        let next = (i + 1) % s;
        if i == 0 {
            let _ = writeln!(src, "local f0(x: int) -> int = f{next}(x) + 1;");
        } else {
            let _ = writeln!(src, "local f{i}(x: int) -> int = f{next}(x);");
        }
    }
    src.push_str("e() -> int = f0(1);\n");
    src
}

fn build_disjoint_k16_src(n: usize) -> String {
    let groups = n / 16;
    let mut src = String::with_capacity(n * 48);
    for g in 0..groups {
        for i in 0..16 {
            let next = (i + 1) % 16;
            let _ = writeln!(src, "local g{g}_{i}(x: int) -> int = g{g}_{next}(x);");
        }
    }
    src.push_str("e() -> int = g0_0(1)");
    for g in 1..groups {
        let _ = write!(src, " + g{g}_0(1)");
    }
    src.push_str(";\n");
    src
}

#[test]
fn zed_resolve_export_hash_large_scc_scaling() -> Result<(), BenchError> {
    run_export_hash_case(
        "zed_resolve_export_hash_sym_ring_256_to_2048",
        build_sym_ring_src,
    )?;
    run_export_hash_case(
        "zed_resolve_export_hash_dist_ring_256_to_2048",
        build_dist_ring_src,
    )?;
    run_export_hash_case(
        "zed_resolve_export_hash_disjoint_k16_256_to_2048",
        build_disjoint_k16_src,
    )?;

    // Negative controls proving every check can fail.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_export_hash",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_sub = check_scaling(
        "neg_ctrl_sublinear_export_hash",
        256,
        3,
        |n| n,
        |&n| {
            let s: u64 = (0..n as u64).sum();
            keep(&s);
            s
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
