#![forbid(unsafe_code)]
//! Strict `O(n log n)` 1x-vs-8x hardware-PMU scaling suite for `R4-02a/rec-scc`:
//! 1. `N` independent recursive type/struct SCCs with field-wise splitting (`1x -> 8x`)
//! 2. `N` mutually-recursive function SCCs under Bourdoncle WTO widening (`1x -> 8x`)
//! 3. `N` loop `fix`/`gen` classifications (`1x -> 8x`)
//! 4. `N` diagnostic-heavy unmasked-block verified repairs (`O(D)` vs `O(D * |src|)`)
//! 5. Explicit quadratic negative control verifying `BenchError::WorkLimitExceeded`.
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
}

fn prepare(source: String) -> PreparedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &source, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let _ = interner.intern("divByZero");
    let _ = interner.intern("outOfBounds");
    let _ = interner.intern("notFound");
    let _ = interner.intern("empty");
    let _ = interner.intern("errs");
    PreparedUnit {
        source,
        parsed,
        resolved,
        interner,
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
fn rec_scc_hardware_pmu_scaling_suite() -> TestRes {
    // 1. N independent recursive type + struct SCCs with field-wise SCC splitting (64 -> 512).
    let type_scc_rep = check_scaling_fresh(
        "rec_type_struct_scc_field_split_1x_8x",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 180);
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "type Tree_{i} = #leaf(int) | #node(Tree_{i}, Tree_{i});\n\
                     struct Meta_{i} {{ w: int, s: Utf8String }}\n\
                     struct Node_{i} {{ tag: int, meta: Meta_{i}, kids: [Node_{i}] }}"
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
                typed.rec_summary().type_sccs.len(),
                2 * (prep.parsed.top_decls.len() / 3)
            );
            black_box(typed)
        },
    )?;
    assert_linear_pmu(&type_scc_rep)?;

    // 2. N independent mutually-recursive unannotated function SCCs under Bourdoncle WTO widening (32 -> 256).
    let fn_wto_rep = check_scaling_fresh(
        "mutual_fn_scc_wto_widening_1x_8x",
        32,
        3,
        |n| {
            let mut src = String::with_capacity(n * 220);
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "even_{i}(k: int) = if k == 0 {{ true }} else {{ odd_{i}(k - 1) }};\n\
                     odd_{i}(k: int) = if k == 0 {{ false }} else {{ even_{i}(k - 1) }};\n\
                     up_{i}(k: int) = if k <= 0 {{ 0 }} else {{ up_{i}(k - 1) + 1 }};"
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
                typed.rec_summary().fn_sccs.len(),
                2 * (prep.parsed.top_decls.len() / 3)
            );
            black_box(typed)
        },
    )?;
    assert_linear_pmu(&fn_wto_rep)?;

    // 3. N independent loop fix/gen classifications (64 -> 512 loops: Lattice + Definedness + Gen).
    let fix_cls_rep = check_scaling_fresh(
        "fix_check_loop_classification_1x_8x",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 260);
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "fl_{i}(x: int, k: int, v: int) {{\n\
                       a = loop {{ initial .hi = 0; hi' = max(hi, x); until hi' == hi; }};\n\
                       b = loop {{ initial .m = Map((0, 0)); m' = if k in m {{ m }} else {{ m.patch({{ k -> #set(v) }}) }}; until m' == m; }};\n\
                       c = loop {{ initial .y = 0; y' = y + 1; until y' > 5; }};\n\
                       (a, b, c)\n\
                     }}"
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
            assert!(
                !typed.has_errors(),
                "expected clean loop classification, got {:?}",
                typed.diags.as_slice()
            );
            assert_eq!(
                typed.fix_classifications().len(),
                3 * prep.parsed.top_decls.len()
            );
            black_box(typed)
        },
    )?;
    assert_linear_pmu(&fix_cls_rep)?;

    // 4. `#1077` quadratic-repair regression: N = 64 -> 512 functions EACH triggering
    //    `E_BLOCK_BARE_WITH_EXPOSED` (the `DotAssign` successor of the legacy
    //    `E_UNMASKED_BLOCK_BINDING`) with verified repairs against `Some(&prep.source)`.
    //    Proves `crate::repairs::verify_repair` stays linear `<= 9.0x` work & heap bytes
    //    (reverting to `RepairOption::apply` clones full source per diag -> ~30x blowup!).
    let repairs_rep = check_scaling_fresh(
        "block_diags_verified_repairs_64_to_512",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 80);
            for i in 0..n {
                let _ = writeln!(
                    src,
                    "bad_{i}(x: int) -> int {{\n  .tmp = x + {i};\n  tmp * 2\n}}"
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
            assert_eq!(typed.diags.len(), prep.parsed.top_decls.len());
            let all_verified =
                typed.diags.as_slice().iter().all(|d| {
                    d.code.as_str() == "E_BLOCK_BARE_WITH_EXPOSED" && d.repairs.len() >= 2
                });
            assert!(all_verified, "{:?}", typed.diags.as_slice());
            black_box(typed)
        },
    )?;
    assert_linear_pmu(&repairs_rep)?;

    // 4. Explicit quadratic negative control proving `check_scaling` rejects O(n^2) work (~64x).
    let neg_res = check_scaling(
        "rec_scc_quadratic_negative_control",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b).wrapping_add(1));
                }
            }
            black_box(acc)
        },
    );
    match neg_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("rec_scc_quadratic_negative_control: rejected at {ratio:.2}x (expected)");
            assert!(
                ratio > 30.0,
                "expected ~64x quadratic ratio, got {ratio:.2}x"
            );
        }
        other => {
            return Err(format!("expected BenchError::WorkLimitExceeded, got {other:?}").into());
        }
    }

    if std::env::var("ZED_BENCH_REQUIRE_PMU").is_ok_and(|v| v == "1" || v == "true") {
        assert_eq!(type_scc_rep.metric, WorkMetric::RetiredInstructions);
        assert_eq!(fn_wto_rep.metric, WorkMetric::RetiredInstructions);
        assert_eq!(fix_cls_rep.metric, WorkMetric::RetiredInstructions);
        assert_eq!(repairs_rep.metric, WorkMetric::RetiredInstructions);
    }
    Ok(())
}
