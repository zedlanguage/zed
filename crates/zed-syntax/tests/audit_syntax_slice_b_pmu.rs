//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls
//! for `zed-syntax` Slice B (`parse_module_with_mode`, error recovery in `recover.rs`,
//! `format_source_canonical_with_mode`, and `O(1)` zero-allocation `BinOp::as_str`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::BinOp as RichBinOp;
use zed_syntax::{SyntaxMode, format_source_canonical_with_mode, parse_module_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    assert_work_expectation(rep, WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(rep, bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn build_valid_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 48);
    for i in 0..n {
        out.push_str("f_");
        out.push_str(&i.to_string());
        out.push_str("(x: int) -> int = x * 2 + ");
        out.push_str(&i.to_string());
        out.push_str(";\n");
    }
    out
}

fn build_malformed_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 40);
    for i in 0..n {
        out.push_str("bad_");
        out.push_str(&i.to_string());
        out.push_str("(x: int) -> int = (((x + ;\n");
    }
    out
}

fn build_fmt_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 64);
    out.push_str("//! Benchmark module.\n\n");
    for i in 0..n {
        out.push_str("/// Doc comment for item ");
        out.push_str(&i.to_string());
        out.push_str(".\ng_");
        out.push_str(&i.to_string());
        out.push_str("(a: int, b: int) -> int = a + b * ");
        out.push_str(&i.to_string());
        out.push_str(";\n\n");
    }
    out
}

#[test]
fn t01_pmu_parser_dot_assign_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "audit_slice_b_parser_linear",
        64,
        3,
        build_valid_module,
        |src| {
            let mut interner = Interner::new();
            let out = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
            assert!(out.errors.is_empty());
            let _ = black_box(out.top_decls.len());
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t02_pmu_error_recovery_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "audit_slice_b_error_recovery_linear",
        64,
        3,
        build_malformed_module,
        |src| {
            let mut interner = Interner::new();
            let out = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
            assert!(!out.errors.is_empty());
            let _ = black_box(out.errors.len());
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t03_pmu_canon_fmt_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "audit_slice_b_canon_fmt_linear",
        32,
        3,
        build_fmt_module,
        |src| {
            let out = format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign);
            assert!(out.is_ok(), "canon fmt failed: {out:?}");
            if let Ok(o) = out {
                let _ = black_box(o.formatted.len());
            }
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn t04_pmu_binop_as_str_is_o1_zero_alloc() -> TestRes {
    let ops = [
        RichBinOp::Or,
        RichBinOp::And,
        RichBinOp::ParOr,
        RichBinOp::ParAnd,
        RichBinOp::Add,
        RichBinOp::Mul,
        RichBinOp::Pow,
        RichBinOp::Concat,
    ];
    let rep = check_scaling(
        "audit_slice_b_binop_str_o1_zero_alloc",
        1,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for k in 0..4_000 {
                let op = black_box(ops[(n + k) & 7]);
                acc = acc.wrapping_add(op.as_str().len());
            }
            let _ = black_box(acc);
        },
    )?;
    eprintln!("{rep:?}");
    assert_work_expectation(&rep, WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    assert_bytes_ratio(&rep, BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn t05_neg_ctrl_quadratic_fails_closed() -> TestRes {
    let res = check_scaling(
        "audit_slice_b_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {res:?}"
    );
    Ok(())
}

#[test]
fn t06_neg_ctrl_unexpected_alloc_fails_closed() -> TestRes {
    let rep = check_scaling(
        "audit_slice_b_neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            let _ = black_box(v.len());
        },
    )?;
    eprintln!("{rep:?}");
    let err = assert_bytes_ratio(&rep, BytesExpectation::ExpectZero);
    assert!(
        matches!(err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {err:?}"
    );
    Ok(())
}
