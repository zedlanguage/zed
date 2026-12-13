//! `zed-benchkit` `1x -> 8x` scaling & negative-control suite for the adversarial frontend audit.
//!
//! Verifies:
//! 1. `@foreign` scope-graph extraction scales `O(N)` (`1x -> 8x`, `< 10.5x`, `MustAllocate`).
//! 2. `check_module_source_with_config` on chained union/composite float `simplify(..., laws: #reals)`
//!    surfaces scales `O(N)` (`1x -> 8x`, `< 10.5x`, `MustAllocate`).
//! 3. `is_builtin_numeric_type_name` scales `O(1)` (`<= 1.5x` with `ExpectZero` heap bytes).
//! 4. Negative controls: deliberate `O(N^2)` loop fails `check_scaling`, and deliberate allocation
//!    fails `assert_bytes_ratio(..., BytesExpectation::ExpectZero)`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, assert_bytes_ratio, check_scaling,
    check_scaling_allocating, check_scaling_fresh,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::StringInterner;
use zed_resolve::numeric_types::is_builtin_numeric_type_name;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

/// Builds a module with `n` distinct `@foreign(library: ..., symbol: ..., abi: "c")` declarations.
fn gen_foreign_module(n: usize) -> String {
    let mut s = String::with_capacity(n * 96);
    for i in 0..n {
        s.push_str(&format!(
            "@foreign(library: \"libadv\", symbol: \"sym_{i}\", abi: \"c\")\nfn_{i}(x: int) -> int = x;\n"
        ));
    }
    s
}

/// Builds a module with `n` composite-float functions simplified with `laws: #reals`.
fn gen_sym_float_module(n: usize) -> String {
    let mut s = String::with_capacity(n * 128);
    for i in 0..n {
        s.push_str(&format!(
            "f_{i}(x: f64 | #none, y: (f64, int)) -> f64 | #none = x;\n"
        ));
    }
    s.push_str("main() -> int {\n");
    for i in 0..n {
        s.push_str(&format!("  _s_{i} = simplify(f_{i}, laws: #reals);\n"));
    }
    s.push_str("  0\n}\n");
    s
}

#[test]
fn bench_foreign_scope_graph_scaling_1x_8x() -> TestRes {
    let report = check_scaling_allocating(
        "foreign_scope_graph_resolve",
        32,
        5,
        |n| {
            let src = gen_foreign_module(n);
            let mut interner = StringInterner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            let prel = PreludeConfig::standard(&mut interner);
            (parsed, interner, prel)
        },
        |(parsed, interner, prel)| {
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, interner, prel);
            black_box(resolved.scope_graph().foreign_nodes().len())
        },
    )?;
    eprintln!("[bench] {report:?}");
    assert!(
        report.work_ratio < 10.5,
        "work_ratio {} >= 10.5",
        report.work_ratio
    );
    Ok(())
}

#[test]
fn bench_sym_float_laws_check_scaling_1x_8x() -> TestRes {
    let report = check_scaling_fresh("sym_float_laws_check", 16, 5, gen_sym_float_module, |src| {
        let mut interner = StringInterner::new();
        let out =
            check_module_source_with_config(FileId(0), &src, &mut interner, CheckConfig::default());
        black_box(out.2.diags.len())
    })?;
    assert_bytes_ratio(&report, BytesExpectation::MustAllocate)?;
    eprintln!("[bench] {report:?}");
    assert!(
        report.work_ratio < 10.5,
        "work_ratio {} >= 10.5",
        report.work_ratio
    );
    Ok(())
}

#[test]
fn bench_numeric_type_lookup_constant_o1() -> TestRes {
    let names = [
        "i1",
        "u7",
        "i128",
        "u128",
        "t1_58",
        "f128",
        "tf32",
        "f8e4m3fn",
        "f8e5m2fnuz",
        "f6e2m3",
        "f4e2m1",
        "e8m0",
        "posit8",
    ];
    let report = check_scaling(
        "numeric_type_name_lookup_o1",
        128,
        5,
        |n| {
            let mut table = Vec::with_capacity(n);
            for i in 0..n {
                table.push(names[i % names.len()]);
            }
            if let Some(last) = table.last_mut() {
                *last = "f8e5m2fnuz";
            }
            table
        },
        |table| {
            let mut acc = 0usize;
            for _ in 0..512 {
                acc += usize::from(is_builtin_numeric_type_name(black_box(
                    table[table.len() - 1],
                )));
            }
            black_box(acc)
        },
    )?;
    assert_bytes_ratio(&report, BytesExpectation::ExpectZero)?;
    eprintln!("[bench] {report:?}");
    assert!(
        report.work_ratio <= 1.5,
        "O(1) work_ratio {} > 1.5",
        report.work_ratio
    );
    Ok(())
}

#[test]
fn bench_negative_controls_fail_as_expected() -> TestRes {
    // 1. Deliberate O(N^2) workload MUST fail check_scaling (> 10.5x).
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        quad.is_err(),
        "quadratic negative control unexpectedly passed: {quad:?}"
    );

    // 2. Deliberate heap allocation MUST fail BytesExpectation::ExpectZero.
    let alloc = check_scaling(
        "neg_ctrl_alloc_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        assert_bytes_ratio(&alloc, BytesExpectation::ExpectZero).is_err(),
        "ExpectZero negative control unexpectedly passed: {alloc:?}"
    );
    Ok(())
}
