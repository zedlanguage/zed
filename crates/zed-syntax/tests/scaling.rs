//! Strict 1x-vs-8x scaling tests (`< 10.5x` hard limit, `<= 9.0x` goal) in BOTH
//! retired CPU instructions and allocated heap bytes for all `zed-syntax` passes,
//! including the Squirrel O(1) cycle-closing left-recursive PEG engine.

use std::fmt::Write;
use std::fs;
use std::hint::black_box;
use std::path::Path;

use zed_benchkit::{
    CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport, check_scaling,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::diag::syntax_errors_to_diags;
use zed_syntax::format::{format_expr, format_module};
use zed_syntax::lexer::lex;
use zed_syntax::parser::{parse_expr, parse_module};
use zed_syntax::peg::{CompiledPeg, parse_peg, verify_peg};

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
    let mut out = String::with_capacity(n * 160);
    for i in 0..n {
        let _ = writeln!(
            out,
            "broken_{i} = foo(1, +, {i});\n\
             struct S{i} {{ a: +, b: int }}\n\
             m_{i} = match x {{ 1 -> +, 2 -> {i} }};\n\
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

fn generate_lr_expr_input(n: usize) -> String {
    let mut out = String::with_capacity(n * 4);
    for i in 0..n {
        if i > 0 {
            out.push(if i % 3 == 0 { '+' } else { '*' });
        }
        let digit = b'0' + (i % 10) as u8;
        out.push(digit as char);
    }
    out
}

fn generate_if_head_chain(n: usize) -> String {
    let mut out = String::with_capacity(n * 4 + 32);
    out.push_str("if a");
    for _ in 1..n {
        out.push_str(" + a");
    }
    out.push_str(" { 1 } else { 2 }");
    out
}

fn generate_long_expr(n: usize) -> String {
    let mut out = String::with_capacity(n * 8);
    out.push_str("x0");
    for i in 1..n {
        let op = if i % 2 == 0 { " + " } else { " * " };
        let _ = write!(out, "{op}x{}", i % 64);
    }
    out
}

fn generate_long_block(n: usize) -> String {
    let mut out = String::with_capacity(n * 24 + 32);
    out.push_str("f(a: int) -> int {\n");
    for i in 0..n {
        let _ = writeln!(out, "  v{i} = a + {i};");
    }
    out.push_str("  a\n}\n");
    out
}

fn generate_unicode_nfc_program(n: usize) -> String {
    let mut out = String::with_capacity(n * 128);
    for i in 0..n {
        let _ = writeln!(
            out,
            "// naïve résumé αβγδ 日本語 {i}\n\
             msg_{i} = \"café résumé naïve αβγδ — item {i}\";"
        );
    }
    out
}

fn generate_transparent_lr_input(n: usize) -> String {
    "x".repeat(n)
}

fn generate_display_and_brace_program(n: usize) -> String {
    let mut out = String::with_capacity(n * 110 + 128);
    out.push_str("wide_set = { ");
    for i in 0..n {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{i}");
    }
    out.push_str(" };\nwide_map = { ");
    for i in 0..n {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{i} -> ({i} + 1)");
    }
    out.push_str(" };\n");
    for i in 0..n {
        let _ = writeln!(
            out,
            "f{i}(k: int) -> int {{\n  \
               empty = {{}};\n  \
               rec = {{ a: k, b: {{ k, k + 1 }} }};\n  \
               if k in {{ {i}, {i} + 1 }} {{ rec.a }} else {{ k }}\n\
             }}"
        );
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
        |n| parse_peg(&generate_peg_grammar(n)).unwrap(),
        |grammar| {
            let report = verify_peg(grammar, &[]).unwrap();
            black_box(report.rules.len());
        },
    )
    .unwrap();
    report_and_assert(&peg_rep);

    let lr_grammar = parse_peg(
        "E = E '+' T | T L1\n\
         T = T '*' F | F L1\n\
         F = '(' E ')' | [0-9]+ L1",
    )
    .unwrap();
    verify_peg(&lr_grammar, &[]).unwrap();
    let compiled_lr = CompiledPeg::compile(&lr_grammar).unwrap();

    let lr_rep = check_scaling(
        "zed_syntax_peg_lr_parse",
        250,
        3,
        generate_lr_expr_input,
        |input| {
            let res = compiled_lr.parse("E", input).unwrap();
            assert!(res.full_match);
            assert!(res.stats.cycles_closed >= 1);
            black_box(res.tree.node_count());
        },
    )
    .unwrap();
    report_and_assert(&lr_rep);

    let diag_rep = check_scaling(
        "zed_syntax_diag_conversion",
        250,
        3,
        |n| {
            let src = generate_broken_program(n);
            let mut interner = Interner::new();
            parse_module(FileId(0), &src, &mut interner).errors
        },
        |errors| {
            let diags = syntax_errors_to_diags(errors);
            black_box(diags.len());
        },
    )
    .unwrap();
    report_and_assert(&diag_rep);

    // S2-26 / S2-39: long `if`-head chain catches quadratic `head_unsafe` formatting.
    let head_chain_rep = check_scaling(
        "zed_syntax_format_if_head_chain",
        500,
        3,
        |n| {
            let src = generate_if_head_chain(n);
            let mut interner = Interner::new();
            let (arena, root, errs) = parse_expr(FileId(0), &src, &mut interner);
            assert!(errs.is_empty());
            (arena, root, interner)
        },
        |(arena, root, interner)| {
            let text = format_expr(arena, interner, *root);
            black_box(text.len());
        },
    )
    .unwrap();
    report_and_assert(&head_chain_rep);

    // S2-26: long single expression (parse + iterative format).
    let long_expr_rep = check_scaling(
        "zed_syntax_parse_format_long_expr",
        500,
        3,
        generate_long_expr,
        |src| {
            let mut interner = Interner::new();
            let (arena, root, errs) = parse_expr(FileId(0), src, &mut interner);
            assert!(errs.is_empty());
            let text = format_expr(&arena, &interner, root);
            black_box(text.len());
        },
    )
    .unwrap();
    report_and_assert(&long_expr_rep);

    // S2-26: single function with long sequential block.
    let long_block_rep = check_scaling(
        "zed_syntax_parse_format_long_block",
        300,
        3,
        generate_long_block,
        |src| {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty());
            let text = format_module(&parsed.arena, &interner, &parsed.top_decls);
            black_box(text.len());
        },
    )
    .unwrap();
    report_and_assert(&long_block_rep);

    // Sparse PEG memo scaling on real `lexical.peg`.
    let lex_peg_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/grammar/lexical.peg");
    let lex_peg_src = fs::read_to_string(&lex_peg_path).expect("read lexical.peg");
    let lex_peg_compiled = CompiledPeg::compile(&parse_peg(&lex_peg_src).unwrap()).unwrap();
    let sparse_peg_rep = check_scaling(
        "zed_syntax_peg_lexical_sparse",
        100,
        3,
        generate_valid_program,
        |src| {
            let res = lex_peg_compiled.parse("Source", src).unwrap();
            assert!(res.full_match);
            black_box(res.tree.node_count());
        },
    )
    .unwrap();
    report_and_assert(&sparse_peg_rep);

    // Non-ASCII NFC lexing scaling (exercises `lexer/nfc.rs` without ASCII fast-exit).
    let nfc_lex_rep = check_scaling(
        "zed_syntax_lex_unicode_nfc",
        300,
        3,
        generate_unicode_nfc_program,
        |src| {
            let mut interner = Interner::new();
            let toks = lex(FileId(0), src, &mut interner).unwrap();
            black_box(toks.len());
        },
    )
    .unwrap();
    report_and_assert(&nfc_lex_rep);

    // Transparent left recursion `E = ~E T | T` scaling in both work and heap bytes.
    let trans_grammar = parse_peg("E = ~E T | T L1\nT = 'x' L1").unwrap();
    verify_peg(&trans_grammar, &[]).unwrap();
    let compiled_trans = CompiledPeg::compile(&trans_grammar).unwrap();
    let trans_lr_rep = check_scaling(
        "zed_syntax_peg_transparent_lr",
        500,
        3,
        generate_transparent_lr_input,
        |input| {
            let res = compiled_trans.parse("E", input).unwrap();
            assert!(res.full_match);
            let root = res.root.unwrap();
            assert_eq!(res.tree.children(root).len(), input.len());
            black_box(res.tree.node_count());
        },
    )
    .unwrap();
    report_and_assert(&trans_lr_rep);

    let display_rep = check_scaling(
        "zed_syntax_parse_format_display_braces",
        200,
        3,
        generate_display_and_brace_program,
        |src| {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
            let text = format_module(&parsed.arena, &interner, &parsed.top_decls);
            black_box(text.len());
        },
    )
    .unwrap();
    report_and_assert(&display_rep);
}
