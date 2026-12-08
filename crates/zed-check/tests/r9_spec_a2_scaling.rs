//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `without`, `interface`, `law`, `proof`, `emit`, `struct` laws, callable
//! `proof { ... }` trailers, and `SpecMetaTables` side-table lookups.
//!
//! Compile in `zed-build` (`--profile bench-test --all-features --no-run`) and
//! run under `ZED_BENCH_REQUIRE_PMU=1 --test-threads=1` on isolated CPUs.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::obligations::{CheckBuildPolicy, check_unit_obligations};
use zed_check::{CheckConfig, check_unit_with_config};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{AstArena, DeclId};
use zed_syntax::{
    ParseOutput, SyntaxMode, format_module_canonical_with_mode, parse_module_with_mode,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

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
        report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report
        .bytes_ratio
        .ok_or("expected measurable bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

fn build_spec_a2_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 240 + 64);
    for i in 0..n {
        let _ = writeln!(
            out,
            "interface I{i:04} {{ x: int, law ok{i:04}() = x == x }}"
        );
        let _ = writeln!(
            out,
            "struct S{i:04} {{ x: int = {i}, law pos{i:04}() = x + 0 == x }}"
        );
        let _ = writeln!(out, "law l{i:04}(a: int) = a + 0 == a;");
        let _ = writeln!(out, "proof p{i:04}(a: int) {{ a == a }}");
        let _ = writeln!(
            out,
            "f{i:04}(v: int) -> int {{ u = (v with names()) without names; emit u; u + {i} }} proof {{ v == v }}"
        );
    }
    out
}

#[test]
fn spec_a2_parse_and_canonical_format_scales_linearly() -> TestRes {
    let report = check_scaling(
        "spec_a2_parse_canon_fmt",
        32,
        RUNS,
        build_spec_a2_module,
        |src| {
            let mut interner = Interner::new();
            let parsed =
                parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
            let out = format_module_canonical_with_mode(
                &parsed.arena,
                &interner,
                &parsed.top_decls,
                SyntaxMode::DotAssign,
            );
            black_box(out.len())
        },
    )?;
    assert_linear_report(&report)
}

struct CheckFixture {
    src: String,
    parsed: ParseOutput,
    interner: Interner,
    prelude: PreludeConfig,
}

fn build_check_fixture(n: usize) -> CheckFixture {
    let src = build_spec_a2_module(n);
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
    let prelude = PreludeConfig::standard(&mut interner);
    CheckFixture {
        src,
        parsed,
        interner,
        prelude,
    }
}

#[test]
fn spec_a2_resolve_check_and_obligations_scales_linearly() -> TestRes {
    let report = check_scaling(
        "spec_a2_resolve_check_oblig",
        24,
        RUNS,
        build_check_fixture,
        |fx| {
            let mut interner = fx.interner.clone();
            let resolved = resolve_unit(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &interner,
                &fx.prelude,
            );
            let typed = check_unit_with_config(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &resolved,
                &mut interner,
                Some(&fx.src),
                CheckConfig::DOT_ASSIGN,
            );
            let ob = check_unit_obligations(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &interner,
                Some(&fx.src),
                CheckBuildPolicy::DEFAULT,
            );
            black_box(typed.diags.len() + ob.obligations.len())
        },
    )?;
    assert_linear_report(&report)
}

struct SideTableFixture {
    arena: AstArena,
    decl_ids: Vec<DeclId>,
}

fn build_side_table_fixture(n: usize) -> SideTableFixture {
    let mut src = String::with_capacity(n * 80);
    for i in 0..n {
        let _ = writeln!(src, "struct S{i:04} {{ x: int, law ok() = x == x }}");
        let _ = writeln!(src, "f{i:04}(x: int) -> int = x proof {{ x == x }}");
    }
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::Legacy);
    SideTableFixture {
        arena: parsed.arena,
        decl_ids: parsed.top_decls,
    }
}

#[test]
fn spec_a2_side_table_lookups_scale_sublinearly_with_zero_allocs() -> TestRes {
    let report = check_scaling(
        "spec_a2_side_table_lookup",
        256,
        RUNS,
        build_side_table_fixture,
        |fx| {
            let len = fx.decl_ids.len();
            let mut hits = 0usize;
            for k in 0..4_096 {
                let did = fx.decl_ids[(k * 17) % len];
                hits += fx.arena.struct_laws(black_box(did)).len();
                hits += fx.arena.decl_proofs(black_box(did)).len();
            }
            black_box(hits)
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?}",
        report.name, report.work_ratio, report.work_small, report.work_large, report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn negative_controls_prove_every_scaling_and_bytes_check_can_fail() -> TestRes {
    let quad = check_scaling(
        "neg_spec_a2_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let linear = check_scaling(
        "neg_spec_a2_linear_in_sublinear",
        1_000,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(
        linear
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert!(linear.assert_bytes(BytesExpectation::MustAllocate).is_err());

    let alloc_rep = check_scaling(
        "neg_spec_a2_alloc_as_zero",
        64,
        RUNS,
        |n| n,
        |&n| (0..n as u64).map(black_box).collect::<Vec<u64>>(),
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}
