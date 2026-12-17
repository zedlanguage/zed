//! Slice E2 hardware-PMU `1x -> 8x` scaling & negative-control suite (`zed-benchkit`).

#![forbid(unsafe_code)]

use std::hint::black_box;

use zed_benchkit::{BenchError, BytesExpectation, ScalingReport, WorkExpectation, check_scaling};
use zed_check::check_unit;
use zed_check::intrinsics::unquote_string_lit;
use zed_check::member_res::MemberResTable;
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::ExprId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: zed_benchkit::CountingAllocator = zed_benchkit::CountingAllocator;

type TestRes = Result<(), BenchError>;
const RUNS: usize = 5;

fn assert_linear_report(report: &ScalingReport) -> TestRes {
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
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio < 10.5,
        "{} work_ratio {:.2}x exceeded 10.5x hard cap",
        report.name,
        report.work_ratio
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br < 10.5,
            "{} bytes_ratio {:.2}x exceeded 10.5x hard cap",
            report.name,
            br
        );
    }
    Ok(())
}

struct ParsedUnit {
    src: String,
    interner: Interner,
    parsed: zed_syntax::ParseOutput,
    resolved: zed_resolve::ResolvedUnit,
}

fn prepare_unit(src: &str) -> ParsedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    ParsedUnit {
        src: src.to_owned(),
        interner,
        parsed,
        resolved,
    }
}

#[test]
fn pmu_atom_fields_wide_named_ctor_scales_linearly() -> TestRes {
    let report = check_scaling(
        "slice_e2_atom_fields_wide_named_ctor",
        32,
        RUNS,
        |n| {
            let decl_fields: Vec<String> = (0..n).map(|i| format!("f{i}: int")).collect();
            let rev_args: Vec<String> = (0..n).rev().map(|i| format!("f{i}: {i}")).collect();
            let pat_fields: Vec<String> = (0..n).map(|i| format!("f{i}:")).collect();
            let src = format!(
                "type Wide = #wide({});\nmake() -> Wide = #wide({});\nread(x: Wide) -> int = match x {{ #wide({}) -> f0 }};\n",
                decl_fields.join(", "),
                rev_args.join(", "),
                pat_fields.join(", "),
            );
            prepare_unit(&src)
        },
        |u| {
            let mut it = u.interner.clone();
            let typed = check_unit(
                &u.parsed.arena,
                &u.parsed.top_decls,
                &u.resolved,
                &mut it,
                Some(&u.src),
            );
            black_box(typed.diags.as_slice().len());
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn pmu_else_multi_tag_bubbling_scales_linearly() -> TestRes {
    let report = check_scaling(
        "slice_e2_else_multi_tag_bubbling",
        16,
        RUNS,
        |n| {
            let mut src = String::new();
            for i in 0..n {
                src.push_str(&format!(
                    "f{i}(k: int) -> int | #e{i}(int) = if k == 0 {{ #e{i}(k) }} else {{ k }};\n"
                ));
                src.push_str(&format!(
                    "h{i}(k: int) -> int = f{i}(k) else #e{i}(v) -> v;\n"
                ));
            }
            prepare_unit(&src)
        },
        |u| {
            let mut it = u.interner.clone();
            let typed = check_unit(
                &u.parsed.arena,
                &u.parsed.top_decls,
                &u.resolved,
                &mut it,
                Some(&u.src),
            );
            black_box(typed.diags.as_slice().len());
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn pmu_coll_search_and_calls_scales_linearly() -> TestRes {
    let report = check_scaling(
        "slice_e2_coll_search_and_calls",
        16,
        RUNS,
        |n| {
            let mut src = String::new();
            for i in 0..n {
                src.push_str(&format!(
                    "s{i}(xs: [int]) = (xs.find((x: int) -> x > {i}), xs.minBy((x: int) -> x), xs.foldr(0, (x: int, a: int) -> a + x), xs.reduce((a: int, x: int) -> a + x, 0));\n"
                ));
            }
            prepare_unit(&src)
        },
        |u| {
            let mut it = u.interner.clone();
            let typed = check_unit(
                &u.parsed.arena,
                &u.parsed.top_decls,
                &u.resolved,
                &mut it,
                Some(&u.src),
            );
            black_box(typed.diags.as_slice().len());
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn pmu_unquote_and_member_res_is_constant_zero_alloc() -> TestRes {
    let report = check_scaling(
        "slice_e2_unquote_and_member_res_o1",
        64,
        RUNS,
        |n| {
            let tbl = MemberResTable::new();
            let lits: Vec<&'static str> = vec!["\"bit.popcount\""; n];
            (tbl, lits)
        },
        |(tbl, lits)| {
            let mut acc = 0usize;
            for _ in 0..4096 {
                if let Some(s) = unquote_string_lit(black_box(lits[0])) {
                    acc += s.len();
                }
                if tbl.get(ExprId(0)).is_none() {
                    acc += 1;
                }
            }
            black_box(acc);
        },
    )?;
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
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_negative_control_work_limit_exceeded() -> TestRes {
    let res = check_scaling(
        "slice_e2_neg_quadratic_work",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got: {res:?}"
    );
    Ok(())
}

#[test]
fn pmu_negative_control_unexpected_allocation() -> TestRes {
    let report = check_scaling(
        "slice_e2_neg_unexpected_alloc",
        32,
        RUNS,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    let res = report.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(res, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got: {res:?}"
    );
    Ok(())
}

#[test]
fn pmu_negative_control_sublinear_limit_exceeded() -> TestRes {
    let report = check_scaling(
        "slice_e2_neg_sublinear_limit",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..(n * 64) {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            black_box(acc);
        },
    )?;
    let res = report.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 });
    assert!(
        matches!(res, Err(BenchError::SublinearLimitExceeded { .. })),
        "expected SublinearLimitExceeded, got: {res:?}"
    );
    Ok(())
}
