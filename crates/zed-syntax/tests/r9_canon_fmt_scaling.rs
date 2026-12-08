//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for the
//! canonical formatter fixes covering annotated block-local bindings under
//! `SyntaxMode::DotAssign` and compact multi-interval / point refinements.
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
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Decl, Type, TypeId};
use zed_syntax::{
    SyntaxMode, format_module_with_mode, format_source_canonical_with_mode, parse_module_with_mode,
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

/// `n` functions, each with annotated block-local bindings of every shape,
/// compact multi-interval / point refinements, and anchored comments.
fn build_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 220 + 64);
    for i in 0..n {
        let _ = writeln!(out, "// helper {i}");
        let _ = writeln!(
            out,
            "f{i:04}(n: int[0..=9, 20..<30], p: (int, int)) -> int[{i}, 100..] {{"
        );
        let _ = writeln!(out, "  @after(n) a{i:04} = n + {i};  // anchored {i}");
        let _ = writeln!(out, "  @after(a{i:04}) (b{i:04}, c{i:04}) = p;");
        let _ = writeln!(out, "  @after(b{i:04}) _ = c{i:04} is int[{i}, 7];");
        let _ = writeln!(out, "  a{i:04} + b{i:04}");
        out.push_str("}\n\n");
    }
    out
}

#[test]
fn canonical_format_of_annotated_blocks_and_intervals_linear_scaling() -> TestRes {
    let probe = build_module(8);
    let formatted = format_source_canonical_with_mode(FileId(0), &probe, SyntaxMode::DotAssign)?;
    assert!(!formatted.formatted.contains("local "));
    assert!(formatted.formatted.contains("n: int[0..=9, 20..<30]"));

    let report = check_scaling(
        "canon_fmt_annotated_blocks_intervals",
        48,
        RUNS,
        build_module,
        |src| {
            format_source_canonical_with_mode(
                FileId(0),
                black_box(src.as_str()),
                SyntaxMode::DotAssign,
            )
            .ok()
        },
    )?;
    assert_linear_report(&report)
}

struct ParsedFixture {
    arena: AstArena,
    interner: Interner,
    decls: Vec<zed_syntax::ast::DeclId>,
}

fn build_parsed(n: usize) -> ParsedFixture {
    let src = build_module(n);
    let mut interner = Interner::new();
    let out = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
    ParsedFixture {
        arena: out.arena,
        interner,
        decls: out.top_decls,
    }
}

#[test]
fn plain_format_of_annotated_blocks_and_intervals_linear_scaling() -> TestRes {
    let probe = build_parsed(8);
    let plain = format_module_with_mode(
        &probe.arena,
        &probe.interner,
        &probe.decls,
        SyntaxMode::DotAssign,
    );
    assert!(!plain.contains("local "));
    assert!(plain.contains("int[0..=9, 20..<30]"));

    let report = check_scaling(
        "plain_fmt_annotated_blocks_intervals",
        48,
        RUNS,
        build_parsed,
        |fx| {
            format_module_with_mode(
                &fx.arena,
                &fx.interner,
                black_box(&fx.decls),
                SyntaxMode::DotAssign,
            )
        },
    )?;
    assert_linear_report(&report)
}

struct IntervalFixture {
    arena: AstArena,
    unions: Vec<TypeId>,
}

fn build_interval_fixture(n: usize) -> IntervalFixture {
    let parsed = build_parsed(n);
    let mut unions = Vec::new();
    for &d in &parsed.decls {
        if let Some(Decl::Function { params, .. }) = parsed.arena.decl(d) {
            for p in params {
                if let Some(ty) = p.ty
                    && matches!(parsed.arena.ty(ty), Some(Type::Or(_)))
                {
                    unions.push(ty);
                }
            }
        }
    }
    IntervalFixture {
        arena: parsed.arena,
        unions,
    }
}

fn shared_base(arena: &AstArena, id: TypeId) -> bool {
    let Some(Type::Or(items)) = arena.ty(id) else {
        return false;
    };
    let mut base: Option<TypeId> = None;
    for &it in items {
        let Some(Type::Range { base: b, .. }) = arena.ty(it) else {
            return false;
        };
        if base.is_some_and(|prev| prev != *b) {
            return false;
        }
        base = Some(*b);
    }
    base.is_some()
}

#[test]
fn interval_shared_base_probe_sublinear_zero_alloc() -> TestRes {
    let probe = build_interval_fixture(8);
    assert_eq!(probe.unions.len(), 8);
    assert!(probe.unions.iter().all(|&u| shared_base(&probe.arena, u)));

    let report = check_scaling(
        "interval_shared_base_probe",
        128,
        RUNS,
        build_interval_fixture,
        |fx| {
            let len = fx.unions.len().max(1);
            let mut hits = 0usize;
            for k in 0..512usize {
                let id = fx.unions[(k * 31) % len];
                if shared_base(&fx.arena, black_box(id)) {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?}",
        report.name, report.work_ratio, report.work_small, report.work_large, report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn negative_controls_prove_every_scaling_and_bytes_check_can_fail() -> TestRes {
    let quad = check_scaling(
        "neg_canon_fmt_quadratic",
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
        "neg_canon_fmt_linear_in_sublinear",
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
        "neg_canon_fmt_alloc_as_zero",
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
