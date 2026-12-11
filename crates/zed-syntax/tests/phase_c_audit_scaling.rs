//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for Phase C
//! `zed-syntax` performance fixes:
//! - PERF-1: canonical formatting of long non-fluent postfix chains (`x.a.a...a`)
//! - PERF-2: comment reflow with escaped dollar signs (`// \$a \$a ...`)
//! - PERF-3: `interface_imported_field_bindings` over wide shared-import DAGs
//! - PERF-4: remap parenthesized expression lookahead with deep nesting
//! - PERF-7(1): `CompiledUserGrammar::compile` on deep nested repeat chains

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_syntax::user_grammar::{CompiledUserGrammar, parse_user_grammar_spec};
use zed_syntax::{
    SyntaxMode, format_source_canonical_with_mode, parse_expr_with_mode, parse_module,
    reflow_comment_block,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn assert_linear(report: &ScalingReport, allow_hard_cap: bool) -> TestRes {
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
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    let limit = if allow_hard_cap {
        HARD_LIMIT_RATIO
    } else {
        PREFERRED_RATIO
    };
    assert!(
        report.work_ratio <= limit,
        "{} work_ratio {:.2}x exceeded {:.1}x",
        report.name,
        report.work_ratio,
        limit,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report.bytes_ratio.ok_or("expected bytes ratio")?;
    assert!(
        br <= limit,
        "{} bytes_ratio {:.2}x exceeded {:.1}x",
        report.name,
        br,
        limit,
    );
    Ok(())
}

fn build_postfix_chain_src(n: usize) -> String {
    let mut s = String::with_capacity(n * 2 + 32);
    s.push_str("f(x: int) -> int = x");
    for _ in 0..n {
        s.push_str(".a");
    }
    s.push_str(";\n");
    s
}

#[test]
fn perf1_canon_fmt_non_fluent_postfix_chain_linear() -> TestRes {
    let report = check_scaling(
        "perf1_canon_fmt_postfix_chain",
        128,
        RUNS,
        build_postfix_chain_src,
        |src| {
            format_source_canonical_with_mode(
                FileId(0),
                black_box(src.as_str()),
                SyntaxMode::DotAssign,
            )
            .ok()
        },
    )?;
    assert_linear(&report, false)
}

fn build_escaped_dollar_comment(n: usize) -> String {
    let mut s = String::with_capacity(n * 4 + 8);
    for i in 0..n {
        if i > 0 {
            s.push(' ');
        }
        s.push_str(r"\$a");
    }
    s
}

#[test]
fn perf2_comment_reflow_escaped_dollars_linear() -> TestRes {
    let report = check_scaling(
        "perf2_comment_reflow_escaped_dollars",
        256,
        RUNS,
        build_escaped_dollar_comment,
        |body| reflow_comment_block("//", black_box(&[body.as_str()]), 0, 80),
    )?;
    assert_linear(&report, false)
}

struct IfaceFixture {
    arena: AstArena,
    top_decl: DeclId,
}

fn build_iface_dag(n: usize) -> IfaceFixture {
    let mut src = String::with_capacity(n * 48 + 128);
    src.push_str("interface Base { shared: int }\n");
    for i in 0..n {
        let _ = writeln!(src, "interface Mid{i} {{ import Base, f{i}: int }}");
    }
    src.push_str("interface Top {\n");
    for i in 0..n {
        let _ = writeln!(src, "  import Mid{i},");
    }
    src.push_str("}\n");
    let mut interner = Interner::new();
    let out = parse_module(FileId(0), &src, &mut interner);
    assert!(out.errors.is_empty());
    let top_decl = out.top_decls.last().copied().unwrap_or(DeclId(0));
    IfaceFixture {
        arena: out.arena,
        top_decl,
    }
}

#[test]
fn perf3_interface_imported_field_bindings_linear() -> TestRes {
    let report = check_scaling(
        "perf3_interface_imported_field_bindings",
        64,
        RUNS,
        build_iface_dag,
        |fx| {
            let Some(Decl::Interface { members, .. }) = fx.arena.decl(fx.top_decl) else {
                return Vec::new();
            };
            fx.arena
                .interface_imported_field_bindings(black_box(members))
        },
    )?;
    // BTreeMap/BTreeSet gives O(N log N) work; stays cleanly <= HARD_LIMIT_RATIO.
    assert_linear(&report, true)
}

fn build_remap_paren_expr(n: usize) -> String {
    let mut s = String::with_capacity(n * 8 + 32);
    s.push_str("xs as (");
    for _ in 0..n {
        s.push_str("(1 + 2) + ");
    }
    s.push_str("x -> x)");
    s
}

#[test]
fn perf4_remap_paren_lookahead_linear() -> TestRes {
    let report = check_scaling(
        "perf4_remap_paren_lookahead",
        128,
        RUNS,
        build_remap_paren_expr,
        |src| {
            let mut interner = Interner::new();
            let (arena, _expr, _errs) = parse_expr_with_mode(
                FileId(0),
                black_box(src.as_str()),
                &mut interner,
                SyntaxMode::DotAssign,
            );
            black_box(arena.expr_count())
        },
    )?;
    assert_linear(&report, false)
}

fn build_nested_repeat_grammar(n: usize) -> Option<zed_syntax::user_grammar::UserGrammarSpec> {
    let mut src = String::with_capacity(n * 16 + 64);
    src.push_str("struct S grammar { v: ");
    for _ in 0..n {
        src.push('(');
    }
    src.push_str("digit");
    for _ in 0..n {
        src.push_str(")*");
    }
    src.push_str(" }\n");
    parse_user_grammar_spec(&src).ok()
}

#[test]
fn perf7_user_grammar_compile_nested_repeats_linear() -> TestRes {
    let report = check_scaling(
        "perf7_user_grammar_compile",
        64,
        RUNS,
        build_nested_repeat_grammar,
        |spec| {
            spec.as_ref()
                .and_then(|s| CompiledUserGrammar::compile(black_box(s)).ok())
        },
    )?;
    assert_linear(&report, true)
}

#[test]
fn negative_control_quadratic_rejected() -> TestRes {
    let quad = check_scaling(
        "neg_syntax_phase_c_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * 17 + j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
