#![forbid(unsafe_code)]
//! Strict `O(n log n)` 1x-vs-8x hardware-PMU scaling suite for `R4-02a/descent-table`:
//! 1. `N` independent recursive SCCs with BKN07 lexicographic inference (`ack` + `merge`, `1x -> 8x`)
//! 2. `N` independent mutual `even`/`odd` + numeric-descent (`n - 1`, `n div 2`) functions (`1x -> 8x`)
//! 3. `N` closed-form call/memory bound synthesis workloads (`1x -> 8x`)
//! 4. `ExpectZero` query scaling over `TerminationTable::{get, is_proven_total}` (`1x -> 8x`)
//! 5. Explicit quadratic negative control verifying `BenchError::WorkLimitExceeded`.
//!
//! Uses `check_scaling_fresh` so `Interner` setup and `TypedUnit` teardown occur
//! strictly outside measured PMU/allocation windows.

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkMetric,
    assert_bytes_ratio, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::{CallBound, check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit, resolve_unit};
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
}

fn prepare(source: String) -> PreparedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &source, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    for atom in [
        "divByZero",
        "outOfBounds",
        "notFound",
        "empty",
        "errs",
        "fuelExhausted",
    ] {
        let _ = interner.intern(atom);
    }
    PreparedUnit {
        source,
        parsed,
        resolved,
        interner,
    }
}

fn assert_pmu_ok(report: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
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
    assert_bytes_ratio(report, bytes_exp)?;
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
fn descent_table_hardware_pmu_scaling_suite() -> TestRes {
    // 1. N independent BKN07 lexicographic SCCs (Ackermann + dual-list merge, 16 -> 128).
    let bkn_rep = check_scaling_fresh(
        "descent_bkn07_lex_sccs_1x_8x",
        16,
        3,
        |n| {
            let mut src = String::with_capacity(n * 380 + 64);
            src.push_str("type List = #nil | #cons(int, List);\n");
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "@total\nack_{i}(m: int[0..], k: int[0..]) -> int[0..] = \
                     if m == 0 {{ k + 1 }} else if k == 0 {{ ack_{i}(m - 1, 1) }} \
                     else {{ ack_{i}(m - 1, ack_{i}(m, k - 1)) }};\n\
                     @total\nmerge_{i}(xs: List, ys: List) -> List = match xs {{\n\
                       #nil -> ys,\n\
                       #cons(x, xt) -> match ys {{\n\
                         #nil -> xs,\n\
                         #cons(y, yt) -> if x <= y {{ #cons(x, merge_{i}(xt, ys)) }} \
                                         else {{ #cons(y, merge_{i}(xs, yt)) }},\n\
                       }},\n\
                     }};"
                );
            }
            prepare(src)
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
            assert_eq!(
                typed.termination_table().len(),
                prep.parsed.top_decls.len() - 1
            );
            black_box((typed, prep))
        },
    )?;
    assert_pmu_ok(&bkn_rep, BytesExpectation::MustAllocate)?;

    // 2. N independent mutual even/odd + numeric-descent (n - 1, n div 2) groups (32 -> 256).
    let mutual_rep = check_scaling_fresh(
        "descent_mutual_numeric_1x_8x",
        32,
        3,
        |n| {
            let mut src = String::with_capacity(n * 320);
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "@total\neven_{i}(k: int[0..]) -> bool = if k == 0 {{ true }} else {{ odd_{i}(k - 1) }};\n\
                     @total\nodd_{i}(k: int[0..]) -> bool = if k == 0 {{ false }} else {{ even_{i}(k - 1) }};\n\
                     @total\n@preallocated\nlog_{i}(k: int[0..], a: int) -> int = \
                     if k <= 1 {{ a }} else {{ log_{i}(k div 2, a + 1) }};"
                );
            }
            prepare(src)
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
            assert_eq!(typed.termination_table().len(), prep.parsed.top_decls.len());
            black_box((typed, prep))
        },
    )?;
    assert_pmu_ok(&mutual_rep, BytesExpectation::MustAllocate)?;

    // 3. N closed-form call/memory bound synthesis workloads across catalog entries (32 -> 256).
    let bounds_rep = check_scaling_fresh(
        "descent_call_memory_bounds_1x_8x",
        32,
        3,
        |n| {
            let mut src = String::with_capacity(n * 340);
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "@total\n@preallocated\nacyc_{i}(x: int) -> int = x + 1;\n\
                     @total\ndc_{i}(k: int[0..]) -> int = if k <= 1 {{ 1 }} else {{ dc_{i}(k div 2) + dc_{i}(k div 2) }};\n\
                     @total\nlp_{i}(k: int[0..]) = for j in 0..<k {{ j }};"
                );
            }
            prepare(src)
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
            let mut dc_count = 0usize;
            for v in typed.termination_table().verdicts.values() {
                if v.call_bound == CallBound::LinearLog {
                    dc_count += 1;
                }
            }
            assert_eq!(dc_count, prep.parsed.top_decls.len() / 3);
            black_box((typed, prep))
        },
    )?;
    assert_pmu_ok(&bounds_rep, BytesExpectation::MustAllocate)?;

    // 4. Zero-allocation query scaling over `TerminationTable::{get, is_proven_total}` (4096 -> 32768).
    let mut query_src = String::with_capacity(64 * 80);
    for i in 0..64 {
        let _ = writeln!(query_src, "@total\nqf_{i}(x: int) -> int = x + {i};");
    }
    let mut qprep = prepare(query_src);
    let qtyped = check_unit(
        &qprep.parsed.arena,
        &qprep.parsed.top_decls,
        &qprep.resolved,
        &mut qprep.interner,
        Some(&qprep.source),
    );
    assert!(!qtyped.has_errors());
    let defs: Vec<DefId> = qtyped.termination_table().def_order.clone();
    let table = qtyped.termination_table();
    let query_rep = check_scaling(
        "descent_table_query_zero_alloc_1x_8x",
        4_096,
        3,
        |n| (0..n).map(|i| defs[i % defs.len()]).collect::<Vec<DefId>>(),
        |queries| {
            let mut acc = 0usize;
            for &d in queries {
                if table.is_proven_total(d)
                    && let Some(v) = table.get(d)
                {
                    acc += usize::from(v.call_bound == CallBound::Constant);
                }
            }
            black_box(acc)
        },
    )?;
    assert_pmu_ok(&query_rep, BytesExpectation::ExpectZero)?;

    // 5. Explicit quadratic negative control proving `check_scaling` rejects O(n^2) (~64x).
    let neg_res = check_scaling(
        "descent_table_quadratic_negative_control",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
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
    match neg_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!(
                "descent_table_quadratic_negative_control: rejected at {ratio:.2}x (expected)"
            );
            assert!(
                ratio > 30.0,
                "expected clearly quadratic ratio > 30x, got {ratio:.2}x"
            );
        }
        other => {
            return Err(format!("expected BenchError::WorkLimitExceeded, got {other:?}").into());
        }
    }

    if std::env::var("ZED_BENCH_REQUIRE_PMU").is_ok_and(|v| v == "1" || v == "true") {
        assert_eq!(bkn_rep.metric, WorkMetric::RetiredInstructions);
        assert_eq!(mutual_rep.metric, WorkMetric::RetiredInstructions);
        assert_eq!(bounds_rep.metric, WorkMetric::RetiredInstructions);
        assert_eq!(query_rep.metric, WorkMetric::RetiredInstructions);
    }
    Ok(())
}
