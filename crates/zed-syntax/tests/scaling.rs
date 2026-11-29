//! Strict 1x-vs-8x scaling tests (`< 10.5x` hard limit, `<= 9.0x` goal) in BOTH
//! retired CPU instructions and allocated heap bytes for all `zed-syntax` passes.

use std::fmt::Write;
use std::hint::black_box;

use zed_benchkit::{
    CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, check_scaling,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::format::format_module;
use zed_syntax::lexer::lex;
use zed_syntax::parser::parse_module;
use zed_syntax::peg::{parse_peg, verify_peg};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn generate_valid_program(n: usize) -> String {
    let mut out = String::with_capacity(n * 180);
    for i in 0..n {
        let _ = writeln!(
            out,
            "struct S{i}(positional A) {{ x: int[0..=255] = {i}, y: A }}\n\
             f{i}(a: int, b: int = 1) -> int {{\n  \
               v = (a + b) * 2 - {i};\n  \
               r = if v > 0 {{ v ~combine~ (a + 1) }} else {{ 0 }};\n  \
               r else #err -> 0\n\
             }}"
        );
    }
    out
}

fn generate_broken_program(n: usize) -> String {
    let mut out = String::with_capacity(n * 110);
    for i in 0..n {
        let _ = writeln!(
            out,
            "broken_{i} = 1 + * ;\n\
             struct {{ bad_{i} }}\n\
             ok_{i}(x: int) -> int = x + {i};"
        );
    }
    out
}

fn generate_peg_grammar(n: usize) -> String {
    let mut out = String::with_capacity(n * 64);
    for i in 0..n {
        if i + 1 == n {
            let _ = writeln!(out, "R{i} = 'a'? L1");
        } else if i % 5 == 0 {
            let _ = writeln!(out, "R{i} = R{i} '+' R{} | R{} L1", i + 1, i + 1);
        } else {
            let _ = writeln!(out, "R{i} = R{} 'x'? L1", i + 1);
        }
    }
    out
}

fn report_and_assert(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: work={:.2}x ({} -> {}, {:?}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.metric,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    assert!(
        !rep.above_preferred,
        "benchmark `{}` exceeded preferred <= {PREFERRED_RATIO:.1}x target (work={:.2}x, bytes={:?})",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br < HARD_LIMIT_RATIO);
    }
}

#[test]
fn zed_syntax_scaling_suite() {
    let lex_rep = check_scaling("zed_syntax_lex", 300, 3, generate_valid_program, |src| {
        let mut interner = Interner::new();
        let toks = lex(FileId(0), src, &mut interner).unwrap();
        black_box(toks.len());
    })
    .unwrap();
    report_and_assert(&lex_rep);

    let parse_rep = check_scaling("zed_syntax_parse", 250, 3, generate_valid_program, |src| {
        let mut interner = Interner::new();
        let out = parse_module(FileId(0), src, &mut interner);
        assert!(out.errors.is_empty());
        black_box(out.top_decls.len());
    })
    .unwrap();
    report_and_assert(&parse_rep);

    let fmt_rep = check_scaling(
        "zed_syntax_format",
        250,
        3,
        |n| {
            let src = generate_valid_program(n);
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
    .unwrap();
    report_and_assert(&fmt_rep);

    let rec_rep = check_scaling(
        "zed_syntax_error_recovery",
        250,
        3,
        generate_broken_program,
        |src| {
            let mut interner = Interner::new();
            let out = parse_module(FileId(0), src, &mut interner);
            assert!(!out.errors.is_empty());
            black_box(out.top_decls.len());
        },
    )
    .unwrap();
    report_and_assert(&rec_rep);

    let peg_rep = check_scaling(
        "zed_syntax_peg_verify",
        250,
        3,
        generate_peg_grammar,
        |src| {
            let grammar = parse_peg(src).unwrap();
            let report = verify_peg(&grammar, &[]).unwrap();
            black_box(report.rules.len());
        },
    )
    .unwrap();
    report_and_assert(&peg_rep);
}
