#![forbid(unsafe_code)]
//! Dedicated `zed-benchkit` `1x -> 8x` hardware-PMU scaling benchmark for
//! generation-loop variant scanning (`crates/zed-check/src/descent/loops.rs`):
//! verifies linear `O(n)` scaling of `check_gen_loop_variant` on a single
//! generation `loop` containing `n = 512 -> 4096` distinct initialized
//! non-affine state updates, with zero setup or teardown inside measured
//! closures and negative controls proving `WorkLimitExceeded` and
//! `UnexpectedAllocation`.

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct PreparedLoopUnit {
    source: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn prepare_loop_unit(n_updates: usize, include_tail_variant: bool) -> PreparedLoopUnit {
    let mut source = String::with_capacity(n_updates * 64 + 256);
    source.push_str("@total\nmany_updates(lim: int[0..]) {\n  loop {\n");
    for i in 0..n_updates {
        let _ = writeln!(source, "    initial v{i} = 1;");
    }
    if include_tail_variant {
        source.push_str("    initial k = lim;\n    while k > 0;\n");
    } else {
        source.push_str("    while v0 < 10;\n");
    }
    for i in 0..n_updates {
        let _ = writeln!(source, "    v{i}' = v{i} * 2;");
    }
    if include_tail_variant {
        source.push_str("    k' = k - 1;\n");
    }
    source.push_str("  }\n}\n");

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
    PreparedLoopUnit {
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
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ceiling",
        report.name, PREFERRED_RATIO
    );
    Ok(())
}

#[test]
fn loop_gen_updates_variant_scan_scales_linearly_1x_to_8x() -> TestRes {
    // 1. Single loop with `n = 512 -> 4096` initialized non-affine updates followed by
    //    one valid countdown variant `k' = k - 1` (scans all `n` updates before proving).
    let proved_rep = check_scaling_fresh(
        "descent_loop_non_affine_updates_proved_512_to_4096",
        512,
        3,
        |n| prepare_loop_unit(n, true),
        |mut prep| {
            let typed = check_unit(
                black_box(&prep.parsed.arena),
                black_box(&prep.parsed.top_decls),
                black_box(&prep.resolved),
                &mut prep.interner,
                Some(prep.source.as_str()),
            );
            assert!(!typed.has_errors());
            assert_eq!(typed.termination_table().len(), 1);
            black_box((prep, typed))
        },
    )?;
    assert_linear_pmu(&proved_rep)?;

    // 2. Single unproved loop with `n = 512 -> 4096` initialized non-affine updates and
    //    zero qualifying variant (exhausts the entire `gen_updates` loop).
    let unproved_rep = check_scaling_fresh(
        "descent_loop_non_affine_updates_unproved_512_to_4096",
        512,
        3,
        |n| prepare_loop_unit(n, false),
        |mut prep| {
            let typed = check_unit(
                black_box(&prep.parsed.arena),
                black_box(&prep.parsed.top_decls),
                black_box(&prep.resolved),
                &mut prep.interner,
                Some(prep.source.as_str()),
            );
            assert!(typed.has_errors());
            black_box((prep, typed))
        },
    )?;
    assert_linear_pmu(&unproved_rep)?;

    // 3. Negative control A: `BytesExpectation::ExpectZero` must fail on an allocating run.
    let zero_err = proved_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(zero_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation on ExpectZero negative control, got {zero_err:?}"
    );

    // 4. Negative control B: quadratic `O(n^2)` work must fail `check_scaling`.
    let quad_err = check_scaling(
        "descent_loop_quadratic_negative_control",
        512,
        2,
        |n| (0..n).collect::<Vec<usize>>(),
        |xs| {
            let n = xs.len();
            let mut acc = 0u64;
            for &i in xs {
                for &j in xs {
                    acc = acc.wrapping_add(black_box((i ^ j ^ n) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic negative control, got {quad_err:?}"
    );
    Ok(())
}
