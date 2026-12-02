//! Hardware-PMU `1x -> 8x` scaling benchmarks for generation syntax parsing,
//! iterative formatting, `analyze_loop_syntax`, zero-allocation primed-name
//! lookup, and explicit quadratic / wrong-expectation negative controls
//! (`R4-01a/gen-ast`).

#![forbid(unsafe_code)]

use std::fmt::Write;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr, ExprId, analyze_loop_syntax, is_primed_name, primed_base_name};
use zed_syntax::format::format_module;
use zed_syntax::parser::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn generate_gen_module(n: usize) -> String {
    let mut out = String::with_capacity(n * 340);
    for i in 0..n {
        let _ = writeln!(
            out,
            "cdf_{i}[k in 0..<n] = cdf_{i}[k - 1] + p[k] with cdf_{i}[-1] = 0;\n\
             sim_{i}(p0: int, n: int) {{\n  \
               w = loop t {{\n    \
                 initial pos = p0;\n    \
                 initial vel: int = 1 with carryForward;\n    \
                 initial w::frames[-2].pos = -1;\n    \
                 while t < n;\n    \
                 local tmp = pos + vel;\n    \
                 pos' = pos + tmp;\n    \
                 vel' = vel + 1;\n    \
                 hist'[t + 1] <- pos;\n    \
                 grid[t]*.relax();\n    \
                 if tmp < 0 {{ break; }};\n    \
                 until pos' > 100;\n  \
               }};\n  \
               w::frames with bound(4)\n\
             }}"
        );
    }
    out
}

fn generate_single_giant_loop(n: usize) -> String {
    let mut out = String::with_capacity(n * 130 + 256);
    out.push_str("giant(n: int) {\n  w = loop t {\n");
    for i in 0..n {
        let _ = writeln!(
            out,
            "    initial g{i} = {i};\n    \
             local tmp{i} = g{i} + t;\n    \
             g{i}' = g{i} + tmp{i};\n    \
             p{i}*.step(w::frames[t - 2].g{i});"
        );
    }
    out.push_str("    while t < n;\n    if t == n { break; };\n    until t >= n;\n  };\n  w\n}\n");
    out
}

fn assert_linear_report(rep: &ScalingReport, bytes_exp: BytesExpectation) {
    eprintln!(
        "[scaling_gen_ast] {}: work={:.2}x ({} -> {}, {:?}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.metric,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes_exp).is_ok(),
        "bytes expectation failed for `{}`: {:?}",
        rep.name,
        rep.assert_bytes(bytes_exp)
    );
    let work_res = rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 });
    assert!(
        work_res.is_ok(),
        "linear work expectation failed for `{}`: {work_res:?}",
        rep.name
    );
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "benchmark `{}` exceeded hard limit {HARD_LIMIT_RATIO:.1}x (work={:.2}x)",
        rep.name,
        rep.work_ratio
    );
    assert!(
        !rep.above_preferred,
        "benchmark `{}` exceeded preferred <= {PREFERRED_RATIO:.1}x (work={:.2}x, bytes={:?})",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br < HARD_LIMIT_RATIO);
    }
}

#[test]
fn gen_ast_parse_format_analyze_and_negative_controls() {
    // 1. Parse scaling over generation modules (`1x -> 8x`).
    let parse_rep = check_scaling("gen_ast_parse_module", 120, 3, generate_gen_module, |src| {
        let mut interner = Interner::new();
        let out = parse_module(FileId(0), src, &mut interner);
        assert!(out.errors.is_empty());
        black_box(out.top_decls.len());
    })
    .expect("parse scaling");
    assert_linear_report(&parse_rep, BytesExpectation::MustAllocate);

    // 2. Iterative formatter scaling (pre-parsed outside measured closure).
    let format_rep = check_scaling(
        "gen_ast_format_module",
        120,
        3,
        |n| {
            let src = generate_gen_module(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            (parsed, interner)
        },
        |(parsed, interner)| {
            let text = format_module(&parsed.arena, interner, &parsed.top_decls);
            black_box(text.len());
        },
    )
    .expect("format scaling");
    assert_linear_report(&format_rep, BytesExpectation::MustAllocate);

    // 3. `analyze_loop_syntax` scaling over a single loop with `N` distinct gen vars
    //    (proves `O(1)` SymSet deduplication and `O(V + E)` iterative traversal).
    let analyze_rep = check_scaling(
        "gen_ast_analyze_loop_syntax",
        150,
        3,
        |n| {
            let src = generate_single_giant_loop(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
            let loop_id: ExprId = match parsed.arena.decl(parsed.top_decls[0]) {
                Some(Decl::Function { body, .. }) => match parsed.arena.expr(*body) {
                    Some(Expr::Block { stmts, .. }) => match parsed.arena.stmt(stmts[0]) {
                        Some(zed_syntax::ast::Stmt::Bind { value, .. }) => *value,
                        _ => ExprId(0),
                    },
                    _ => ExprId(0),
                },
                _ => ExprId(0),
            };
            assert!(matches!(
                parsed.arena.expr(loop_id),
                Some(Expr::Loop { .. })
            ));
            (parsed.arena, interner, loop_id)
        },
        |(arena, interner, loop_id)| {
            let summary = analyze_loop_syntax(arena, interner, *loop_id);
            black_box(summary.gen_vars.len() + summary.frame_lookbacks.len());
        },
    )
    .expect("analyze_loop_syntax scaling");
    assert_linear_report(&analyze_rep, BytesExpectation::MustAllocate);

    // 4. Zero-allocation `is_primed_name` + `primed_base_name` batch lookup (`ExpectZero`).
    let primed_rep = check_scaling(
        "gen_ast_primed_lookup_zero_alloc",
        4_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let mut syms: Vec<SymId> = Vec::with_capacity(n);
            for i in 0..n {
                let _ = interner.intern(&format!("v{i}"));
                syms.push(interner.intern(&format!("v{i}'")));
            }
            (interner, syms)
        },
        |(interner, syms)| {
            let mut hits = 0usize;
            for &sym in syms {
                if primed_base_name(interner, sym).is_some()
                    && is_primed_name(interner, sym).is_some()
                {
                    hits += 1;
                }
            }
            black_box(hits);
        },
    )
    .expect("primed lookup scaling");
    assert_linear_report(&primed_rep, BytesExpectation::ExpectZero);

    // 5. Negative controls: prove both quadratic scaling and wrong allocation/work expectations FAIL!
    let quad_err = check_scaling(
        "gen_ast_quadratic_negative_control",
        120,
        2,
        |n| (0..n).map(|i| i as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        quad_err.is_err(),
        "expected quadratic negative control to fail scaling check, got: {quad_err:?}"
    );
    assert!(
        parse_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "negative control: allocating parse report must reject ExpectZero"
    );
    assert!(
        primed_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "negative control: zero-alloc lookup must reject MustAllocate"
    );
}
