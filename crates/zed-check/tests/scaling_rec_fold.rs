#![forbid(unsafe_code)]
//! Strict `O(n log n)` 1x-vs-8x hardware-PMU scaling suite for `R4-02a/fold-map-rec`:
//! 1. `N` recursive `.fold` + mutual `.fold` sites (`1x -> 8x`)
//! 2. `N` regular parameterized `.map` + `.map.fold` fusion sites (`1x -> 8x`)
//! 3. Explicit quadratic negative control proving `BenchError::WorkLimitExceeded`.
//!
//! Uses `check_scaling_fresh` so `Interner` setup and `TypedUnit` teardown occur
//! strictly outside measured PMU/allocation windows, with `BytesExpectation::MustAllocate`.

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkMetric,
    assert_bytes_ratio, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct PreparedUnit {
    source: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
    expected_folds: usize,
    expected_maps: usize,
}

fn prepare(source: String, expected_folds: usize, expected_maps: usize) -> PreparedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &source, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    for sym in ["divByZero", "outOfBounds", "notFound", "empty", "errs"] {
        let _ = interner.intern(sym);
    }
    PreparedUnit {
        source,
        parsed,
        resolved,
        interner,
        expected_folds,
        expected_maps,
    }
}

fn assert_linear_pmu(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio,
    );
    assert_bytes_ratio(report, BytesExpectation::MustAllocate)?;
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
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
    Ok(())
}

#[test]
fn rec_fold_and_map_hardware_pmu_scaling_suite() -> TestRes {
    // 1. N single + mutual recursive .fold call sites (32 -> 256).
    let fold_rep = check_scaling_fresh(
        "rec_fold_single_and_mutual_1x_8x",
        32,
        3,
        |n| {
            let mut src = String::with_capacity(n * 320);
            src.push_str(
                "type Expr = #lit(int) | #add(Expr, Expr);\n\
                 type E = #lit(int) | #blk(S);\n\
                 type S = #ev(E) | #seq(S, S);\n",
            );
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "f_{i}(e: Expr, m: E) -> int {{\n\
                       local a = e.fold((x: #lit(int) | #add(int, int)) -> match x {{ #lit(v) -> v, #add(l, r) -> l + r }});\n\
                       local b = m.fold(\n\
                         E: (x: #lit(int) | #blk(bool)) -> match x {{ #lit(v) -> v, #blk(p) -> if p {{ 1 }} else {{ 0 }} }},\n\
                         S: (s: #ev(int) | #seq(bool, bool)) -> match s {{ #ev(v) -> v > 0, #seq(x, y) -> x && y }}\n\
                       );\n\
                       a + b\n\
                     }}"
                );
            }
            prepare(src, 2 * n, 0)
        },
        |mut prep| {
            let typed = check_unit(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &mut prep.interner,
                Some(&prep.source),
            );
            assert!(!typed.has_errors());
            assert_eq!(typed.rec_fold_plans().len(), prep.expected_folds);
            black_box(typed)
        },
    )?;
    assert_linear_pmu(&fold_rep)?;

    // 2. N regular parameterized .map + .map(...).fold(...) fusion sites (32 -> 256).
    let map_rep = check_scaling_fresh(
        "rec_map_and_fusion_1x_8x",
        32,
        3,
        |n| {
            let mut src = String::with_capacity(n * 260);
            src.push_str("type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));\n");
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "m_{i}(t: Tree(int)) -> int {{\n\
                       local t2 = t.map(A: (x: int) -> x + 1);\n\
                       t2.fold((node: #leaf(int) | #branch(int, int)) -> match node {{ #leaf(v) -> v, #branch(l, r) -> l + r }})\n\
                     }}"
                );
            }
            prepare(src, n, n)
        },
        |mut prep| {
            let typed = check_unit(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &mut prep.interner,
                Some(&prep.source),
            );
            assert!(!typed.has_errors());
            assert_eq!(typed.rec_map_plans().len(), prep.expected_maps);
            assert_eq!(typed.rec_fold_plans().len(), prep.expected_folds);
            black_box(typed)
        },
    )?;
    assert_linear_pmu(&map_rep)?;

    // 3. Explicit quadratic negative control proving `check_scaling` catches O(n^2) (~64x).
    let neg = check_scaling(
        "rec_fold_quadratic_negative_control",
        256,
        1,
        |n| {
            (0..n)
                .map(|i| (i as u64).wrapping_mul(17))
                .collect::<Vec<_>>()
        },
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc);
        },
    );
    match neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(ratio > 20.0, "expected ~64x, got {ratio:.2}x");
        }
        other => {
            return Err(format!("expected BenchError::WorkLimitExceeded, got {other:?}").into());
        }
    }

    if std::env::var("ZED_BENCH_REQUIRE_PMU").is_ok_and(|v| v == "1" || v == "true") {
        assert_eq!(fold_rep.metric, WorkMetric::RetiredInstructions);
        assert_eq!(map_rep.metric, WorkMetric::RetiredInstructions);
    }

    Ok(())
}
