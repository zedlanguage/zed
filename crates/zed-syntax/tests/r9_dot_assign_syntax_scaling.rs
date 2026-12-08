//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! default-local / dot-exposed block syntax, brace-less `if..then..else`,
//! 110-column canonical formatting, and extended loop syntax analysis.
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
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, Stmt, StmtId};
use zed_syntax::{
    SyntaxMode, analyze_loop_syntax_ext, format_module_canonical_with_mode,
    format_source_canonical_with_mode, parse_module_with_mode,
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

fn build_dot_assign_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 96 + 128);
    out.push_str("compute(p: (int, int), r: { a: int, b: int }) {\n");
    for i in 0..n {
        let _ = writeln!(out, "  l{i:04} = {i};");
        let _ = writeln!(out, "  .e{i:04}: int = l{i:04} + 1;");
        if i % 4 == 0 {
            let _ = writeln!(out, "  (.ta{i:04}, tb{i:04}) = p;");
            let _ = writeln!(out, "  {{ a: .ra{i:04}, b: rb{i:04} }} = r;");
        } else if i % 4 == 1 {
            let _ = writeln!(out, "  .(wa{i:04}, wb{i:04}) = p;");
        } else {
            let _ = writeln!(out, "  c{i:04} = if l{i:04} > 0 then e{i:04} else 0;");
        }
    }
    out.push_str("}\n");
    out
}

fn build_if_then_else_chain(n: usize) -> String {
    let mut out = String::with_capacity(n * 36 + 64);
    out.push_str("classify(x: int) -> int = ");
    for i in 0..n {
        if i > 0 {
            out.push_str(" else ");
        }
        let _ = write!(out, "if x == {i} then {i}");
    }
    out.push_str(" else -1;\n");
    out
}

fn build_loop_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 64 + 128);
    out.push_str("run(n: int) {\n  res = loop i {\n");
    for k in 0..n {
        let _ = writeln!(out, "    initial .v{k:04} = {k};");
    }
    out.push_str("    while i < n;\n    _ = loop j {\n      while j < 2;\n");
    for k in 0..n {
        let _ = writeln!(out, "      v{k:04}' = v{k:04} + 1;");
    }
    out.push_str("    };\n");
    for k in 0..n {
        let _ = writeln!(out, "    v{k:04}' = v{k:04} + 1;");
    }
    out.push_str("  };\n  res\n}\n");
    out
}

#[test]
fn dot_assign_parse_and_canonical_format_linear_scaling() -> TestRes {
    let probe = build_dot_assign_module(16);
    let formatted = format_source_canonical_with_mode(FileId(0), &probe, SyntaxMode::DotAssign)?;
    assert!(!formatted.formatted.is_empty());

    let report = check_scaling(
        "dot_assign_parse_and_canon_fmt",
        64,
        RUNS,
        build_dot_assign_module,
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

#[test]
fn braceless_if_then_else_chain_linear_scaling() -> TestRes {
    let probe = build_if_then_else_chain(16);
    let formatted = format_source_canonical_with_mode(FileId(0), &probe, SyntaxMode::DotAssign)?;
    assert!(formatted.formatted.contains("then 0 else if"));

    let report = check_scaling(
        "dot_assign_if_then_else_chain",
        64,
        RUNS,
        build_if_then_else_chain,
        |src| {
            let mut interner = Interner::new();
            let parsed = parse_module_with_mode(
                FileId(0),
                black_box(src.as_str()),
                &mut interner,
                SyntaxMode::DotAssign,
            );
            (parsed, interner)
        },
    )?;
    assert_linear_report(&report)
}

struct LoopFixture {
    arena: AstArena,
    interner: Interner,
    loop_id: ExprId,
}

fn build_loop_fixture(n: usize) -> LoopFixture {
    let src = build_loop_module(n);
    let mut interner = Interner::new();
    let out = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
    let loop_id = out
        .top_decls
        .first()
        .and_then(|&d| out.arena.decl(d))
        .and_then(|d| match d {
            Decl::Function { body, .. } => out.arena.expr(*body),
            _ => None,
        })
        .and_then(|e| match e {
            Expr::Block { stmts, .. } => stmts.first().and_then(|&s| out.arena.stmt(s)),
            _ => None,
        })
        .and_then(|s| match s {
            Stmt::Bind { value, .. } => Some(*value),
            _ => None,
        })
        .unwrap_or(ExprId(0));
    LoopFixture {
        arena: out.arena,
        interner,
        loop_id,
    }
}

#[test]
fn analyze_loop_syntax_ext_linear_scaling() -> TestRes {
    let probe = build_loop_fixture(16);
    let ext = analyze_loop_syntax_ext(&probe.arena, &probe.interner, probe.loop_id);
    assert_eq!(ext.exposed_gen_vars.len(), 16);
    assert_eq!(ext.outer_loop_updates.len(), 16);

    let report = check_scaling(
        "dot_assign_analyze_loop_syntax_ext",
        64,
        RUNS,
        build_loop_fixture,
        |fx| analyze_loop_syntax_ext(&fx.arena, &fx.interner, black_box(fx.loop_id)),
    )?;
    assert_linear_report(&report)
}

struct LookupFixture {
    arena: AstArena,
    stmt_ids: Vec<StmtId>,
    if_ids: Vec<ExprId>,
}

fn build_lookup_fixture(n: usize) -> LookupFixture {
    let src = build_dot_assign_module(n);
    let mut interner = Interner::new();
    let out = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
    let mut stmt_ids = Vec::new();
    let mut if_ids = Vec::new();
    if let Some(Decl::Function { body, .. }) =
        out.top_decls.first().and_then(|&d| out.arena.decl(d))
        && let Some(Expr::Block { stmts, .. }) = out.arena.expr(*body)
    {
        for &s in stmts {
            stmt_ids.push(s);
            if let Some(Stmt::Bind { value, .. }) = out.arena.stmt(s)
                && matches!(out.arena.expr(*value), Some(Expr::If { .. }))
            {
                if_ids.push(*value);
            }
        }
    }
    LookupFixture {
        arena: out.arena,
        stmt_ids,
        if_ids,
    }
}

#[test]
fn side_table_metadata_lookup_sublinear_zero_alloc() -> TestRes {
    let report = check_scaling(
        "dot_assign_side_table_lookup",
        128,
        RUNS,
        build_lookup_fixture,
        |fx| {
            let mut hits = 0usize;
            let slen = fx.stmt_ids.len().max(1);
            let ilen = fx.if_ids.len().max(1);
            for k in 0..512usize {
                let sid = fx.stmt_ids[(k * 17) % slen];
                if fx.arena.is_stmt_exposed(black_box(sid)) {
                    hits += 1;
                }
                let eid = fx.if_ids[(k * 13) % ilen];
                if fx.arena.if_style(black_box(eid)) == zed_syntax::IfStyle::ThenElse {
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
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn build_wildcard_else_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 48 + 64);
    out.push_str("handle_many(x: int, d: int) -> int {\n");
    for i in 0..n {
        let _ = writeln!(out, "  v{i} = (x div (d + {i})) else _ -> {i};");
    }
    out.push_str("  v0\n}\n");
    out
}

#[test]
fn wildcard_else_parse_and_canon_fmt_scales_linearly() -> TestRes {
    let report = check_scaling(
        "a5_wildcard_else_parse_and_fmt",
        64,
        RUNS,
        build_wildcard_else_module,
        |src| {
            let mut interner = Interner::new();
            let out = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
            assert!(out.errors.is_empty());
            let formatted = format_module_canonical_with_mode(
                &out.arena,
                &interner,
                &out.top_decls,
                SyntaxMode::DotAssign,
            );
            black_box(formatted.len())
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn negative_controls_prove_every_scaling_and_bytes_check_can_fail() -> TestRes {
    let quad = check_scaling(
        "neg_dot_assign_quadratic",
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
        "neg_dot_assign_linear_in_sublinear",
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
        "neg_dot_assign_alloc_as_zero",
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
