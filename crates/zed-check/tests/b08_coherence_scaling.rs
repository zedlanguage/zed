//! Hardware-PMU `1x -> 8x` scaling benchmarks for overload
//! coherence: proves atom-discriminated struct overloads and disjoint non-NaN
//! float-interval overloads scale linearly (`<= 9.0x` on both
//! `RetiredInstructions` and `CountingAllocator` heap bytes), plus a negative
//! control proving genuinely overlapping open records exceed the linear bound.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling_fresh,
};
use zed_check::check_unit;
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, ResolvedUnit, resolve_unit};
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
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let _ = interner.intern("divByZero");
    let _ = interner.intern("outOfBounds");
    PreparedUnit {
        source,
        parsed,
        resolved,
        interner,
    }
}

fn run_clean(mut prep: PreparedUnit) -> (PreparedUnit, zed_check::TypedUnit) {
    let typed = check_unit(
        &prep.parsed.arena,
        &prep.parsed.top_decls,
        &prep.resolved,
        &mut prep.interner,
        Some(&prep.source),
    );
    assert!(
        !typed.has_errors(),
        "coherence scaling workload had unexpected errors: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    black_box((prep, typed))
}

fn assert_linear(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work {:.2}x failed Linear(min=4.0)",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must observe heap allocations",
        rep.name
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !rep.above_preferred,
        "{} exceeded preferred bound",
        rep.name
    );
}

#[test]
fn b08_struct_and_float_coherence_scale_linearly_64_to_512() -> TestRes {
    let struct_rep = check_scaling_fresh(
        "b08_struct_discriminant_coherence_64_to_512",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 96);
            for i in 0..n {
                let _ = writeln!(src, "struct S{i} {{ tag: #t{i}, x: int }}");
                let _ = writeln!(src, "handle(s: S{i}) -> int = s.x + {i};");
            }
            prepare(src)
        },
        run_clean,
    )?;
    assert_linear(&struct_rep);

    let float_rep = check_scaling_fresh(
        "b08_float_interval_coherence_64_to_512",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 110);
            for i in 0..n {
                let lo = i * 2;
                let hi = lo + 1;
                let _ = writeln!(src, "fband(x: f64[{lo}.0..={hi}.0]) -> int = {i};");
                let _ = writeln!(src, "sband(x: f32[{lo}.0f32..={hi}.0f32]) -> int = {i};");
            }
            prepare(src)
        },
        run_clean,
    )?;
    assert_linear(&float_rep);

    Ok(())
}

#[test]
fn b08_negative_control_true_overlapping_records_fail_linear_check() {
    // Open records with distinct field names and NO atom discriminant genuinely
    // overlap pairwise, so checking all O(N^2) overlapping pairs must exceed
    // `HARD_LIMIT_RATIO` (10.5x) and be rejected by `zed-benchkit` — proving
    // the harness catches quadratic coherence regressions.
    let res = check_scaling_fresh(
        "b08_neg_ctrl_overlapping_open_records_6_to_48",
        6,
        3,
        |n| {
            let mut src = String::with_capacity(n * 80);
            for i in 0..n {
                let _ = writeln!(src, "struct Open{i} {{ f{i}: int }}");
                let _ = writeln!(src, "ov(r: Open{i}) -> int = r.f{i};");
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
                typed.has_errors(),
                "overlapping open records must emit E_OVERLOAD_OVERLAP"
            );
            black_box((prep, typed))
        },
    );
    let rejected = match &res {
        Err(BenchError::WorkLimitExceeded { name, ratio, .. }) => {
            eprintln!("[neg-ctrl] {name}: rejected WorkLimitExceeded ratio={ratio:.2}x");
            *ratio >= HARD_LIMIT_RATIO
        }
        Err(BenchError::BytesLimitExceeded { name, ratio, .. }) => {
            eprintln!("[neg-ctrl] {name}: rejected BytesLimitExceeded ratio={ratio:.2}x");
            *ratio >= HARD_LIMIT_RATIO
        }
        _ => false,
    };
    assert!(
        rejected,
        "quadratic negative control must fail with WorkLimitExceeded/BytesLimitExceeded (>= {HARD_LIMIT_RATIO:.1}x), got {res:?}"
    );
}
