//! Strict 1x-vs-8x scaling tests (`< 10.5x` hard limit, `<= 9.0x` goal) in BOTH
//! retired CPU instructions and allocated heap bytes for all `zed-syntax` passes,
//! including the Squirrel O(1) cycle-closing left-recursive PEG engine.

use std::fmt::Write;
use std::fs;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box,
    check_scaling, keep,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::decode_string_literal;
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

/// S2-26: right-deep (`^` and `->`) expression chains of depth `n` (`32 -> 256`,
/// strictly below `MAX_PARSE_DEPTH = 384`, repeated 8x to separate from startup noise).
/// Any `O(depth^2)` right-spine walk in parsing or formatting trips ~64x.
fn generate_right_deep_expr(depth: usize) -> String {
    let mut out = String::with_capacity(8 * depth * 12 + 64);
    out.push('[');
    for r in 0..8 {
        if r > 0 {
            out.push_str(", ");
        }
        out.push('(');
        for i in 0..depth {
            let _ = write!(out, "x{} -> ", i % 32);
        }
        out.push_str("y, ");
        for i in 0..depth {
            if i > 0 {
                out.push('^');
            }
            let _ = write!(out, "a{}", i % 32);
        }
        out.push(')');
    }
    out.push(']');
    out
}

/// S2-40: 128-rule PEG grammar where only 3 rules match at runtime, verifying
/// sparse memoization allocates `O(N)` bytes instead of dense `O(R * N)`.
fn generate_many_rule_sparse_peg() -> String {
    let mut g = String::with_capacity(4_096);
    g.push_str("Start = Entry+ L1\nEntry = R0");
    for i in 1..128 {
        let _ = write!(g, " | R{i}");
    }
    g.push_str(" L1\nR0 = 'a' L1\n");
    for i in 1..128 {
        let _ = writeln!(g, "R{i} = 'z{i}' L1");
    }
    g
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

fn generate_triple_dedent_and_interp_program(n: usize) -> String {
    let mut out = String::with_capacity(n * 180 + 64);
    for i in 0..n {
        let _ = writeln!(
            out,
            "s{i}(x: Utf8String, y: Utf8String) -> Utf8String = \"\"\"\n\
               \x20\x20\x20\x20line_a_{i} ${{x}}\n\
               \x20\x20\x20\x20  line_b_{i} ${{y}}\n\
               \x20\x20\x20\x20\"\"\";\n\
             d{i} = \"\"\"\n\
               \x20\x20\x20\x20plain_{i}\\n\\t\\u{{00E9}}\n\
               \x20\x20\x20\x20\"\"\";"
        );
    }
    out
}

fn generate_triple_string_lines(n: usize) -> String {
    let mut out = String::with_capacity(n * 32 + 16);
    out.push_str("\"\"\"\n");
    for i in 0..n {
        let _ = writeln!(out, "    item_{i}_text\\t\\$");
    }
    out.push_str("    \"\"\"");
    out
}

fn generate_nested_string_interp(depth: usize) -> String {
    let mut out = String::with_capacity(depth * 14 + 48);
    out.push_str("f(x: Utf8String) -> Utf8String = ");
    for _ in 0..depth {
        out.push_str("\"p${");
    }
    out.push('x');
    for _ in 0..depth {
        out.push_str("}s\"");
    }
    out.push_str(";\n");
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
    assert!(
        assert_work_expectation(rep, WorkExpectation::Linear { min_ratio: 4.0 }).is_ok(),
        "benchmark `{}` work must scale linearly (>= 4.0x): {rep:?}",
        rep.name
    );
    assert!(
        assert_bytes_ratio(rep, BytesExpectation::MustAllocate).is_ok(),
        "benchmark `{}` must allocate O(n) heap bytes: {rep:?}",
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "benchmark `{}` bytes exceeded preferred <= {PREFERRED_RATIO:.1}x ({br:.2}x)",
            rep.name
        );
    }
}

#[test]
fn zed_syntax_scaling_suite() {
    let lex_rep = check_scaling("zed_syntax_lex", 300, 3, generate_valid_program, |src| {
        let mut interner = Interner::new();
        let toks = lex(FileId(0), src, &mut interner).unwrap();
        assert!(!toks.is_empty());
        black_box((toks, interner))
    })
    .unwrap();
    report_and_assert(&lex_rep);

    let parse_rep = check_scaling("zed_syntax_parse", 250, 3, generate_valid_program, |src| {
        let mut interner = Interner::new();
        let out = parse_module(FileId(0), src, &mut interner);
        assert!(out.errors.is_empty());
        black_box((out, interner))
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
            black_box(text)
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
            black_box((out, interner))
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
            black_box(report)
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
            black_box(res)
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
            black_box(diags)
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
            black_box(text)
        },
    )
    .unwrap();
    report_and_assert(&head_chain_rep);

    // S2-26: long single expression (left-deep `+`/`*`, parse + iterative format).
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
            black_box((arena, text, interner))
        },
    )
    .unwrap();
    report_and_assert(&long_expr_rep);

    // S2-26: right-deep (`^` and `->`) expression chains (parse + iterative format).
    let right_deep_rep = check_scaling(
        "zed_syntax_parse_format_right_deep_expr",
        32,
        3,
        generate_right_deep_expr,
        |src| {
            let mut interner = Interner::new();
            let (arena, root, errs) = parse_expr(FileId(0), src, &mut interner);
            assert!(errs.is_empty(), "{errs:?}");
            let text = format_expr(&arena, &interner, root);
            black_box((arena, text, interner))
        },
    )
    .unwrap();
    report_and_assert(&right_deep_rep);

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
            black_box((parsed, text, interner))
        },
    )
    .unwrap();
    report_and_assert(&long_block_rep);

    // S2-40: Sparse PEG memo scaling on real `lexical.peg`.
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
            black_box(res)
        },
    )
    .unwrap();
    report_and_assert(&sparse_peg_rep);

    // S2-40: 128-rule sparse-memo PEG grammar proving O(N) bytes vs dense O(R * N) explosion.
    let many_rule_peg =
        CompiledPeg::compile(&parse_peg(&generate_many_rule_sparse_peg()).unwrap()).unwrap();
    let many_rule_rep = check_scaling(
        "zed_syntax_peg_128_rule_sparse_memo",
        500,
        3,
        |n| "a".repeat(n),
        |input| {
            let res = many_rule_peg.parse("Start", input).unwrap();
            assert!(res.full_match);
            black_box(res)
        },
    )
    .unwrap();
    report_and_assert(&many_rule_rep);
    assert!(
        many_rule_rep.bytes_large < 4_000_000,
        "S2-40 128-rule sparse PEG allocated dense O(R*N) bytes: {} B",
        many_rule_rep.bytes_large
    );

    // Non-ASCII NFC lexing scaling (exercises `lexer/nfc.rs` without ASCII fast-exit).
    let nfc_lex_rep = check_scaling(
        "zed_syntax_lex_unicode_nfc",
        300,
        3,
        generate_unicode_nfc_program,
        |src| {
            let mut interner = Interner::new();
            let toks = lex(FileId(0), src, &mut interner).unwrap();
            assert!(!toks.is_empty());
            black_box((toks, interner))
        },
    )
    .unwrap();
    report_and_assert(&nfc_lex_rep);

    // A2-25: Transparent left recursion `E = ~E T | T` scaling in both work and heap bytes.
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
            black_box(res)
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
            black_box((parsed, text, interner))
        },
    )
    .unwrap();
    report_and_assert(&display_rep);

    // Triple-quoted dedent decoding scales linearly O(n) in CPU instructions and heap bytes.
    let dedent_rep = check_scaling(
        "zed_syntax_triple_string_dedent",
        1_000,
        3,
        generate_triple_string_lines,
        |raw| {
            let decoded = decode_string_literal(raw).expect("valid triple string");
            black_box(decoded)
        },
    )
    .unwrap();
    report_and_assert(&dedent_rep);

    // Interpolated triple-string parse + format scales linearly O(n).
    let interp_rep = check_scaling(
        "zed_syntax_parse_format_triple_interp",
        150,
        3,
        generate_triple_dedent_and_interp_program,
        |src| {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
            let text = format_module(&parsed.arena, &interner, &parsed.top_decls);
            black_box((parsed, text, interner))
        },
    )
    .unwrap();
    report_and_assert(&interp_rep);

    // Deeply nested `${"...${...}..."}` string interpolation (`8 -> 64` depth) scales O(N).
    let nested_interp_rep = check_scaling(
        "zed_syntax_nested_string_interp_depth",
        8,
        3,
        generate_nested_string_interp,
        |src| {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
            let text = format_module(&parsed.arena, &interner, &parsed.top_decls);
            black_box((parsed, text, interner))
        },
    )
    .unwrap();
    report_and_assert(&nested_interp_rep);

    // Nested triple-quoted strings closing on the same line with 256-byte padding per level
    // (`6 -> 48` depth) must exit `analyze_triple_dedent` in O(1) and scale linearly O(N).
    let same_line_triple_rep = check_scaling(
        "zed_syntax_triple_same_line_nested_pad",
        6,
        3,
        |depth| {
            let pad = "x".repeat(256);
            let mut body = "\"leaf\"".to_owned();
            for _ in 0..depth {
                body = format!("\"\"\"\n${{{body}}}{pad}\"\"\"");
            }
            format!("f() -> Utf8String = {body};\n")
        },
        |src| {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
            black_box((parsed, interner))
        },
    )
    .unwrap();
    report_and_assert(&same_line_triple_rep);

    // Nested tuple-destructuring lambda params + `asc`/`desc` `SortArg` calls (`64 -> 512`)
    // must parse and format in O(N log N) or better with linear heap allocation.
    let tuple_sort_rep = check_scaling(
        "zed_syntax_tuple_params_and_sort_args",
        64,
        3,
        |n| {
            let mut src = String::with_capacity(n * 96);
            for i in 0..n {
                src.push_str(&format!(
                    "f{i}(es: [int]) = es.sort(desc e -> e, asc).foldl((0, 0), (((s, b), _), x) -> (s + x, b));\n"
                ));
            }
            src
        },
        |src| {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), src, &mut interner);
            assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
            let text = format_module(&parsed.arena, &interner, &parsed.top_decls);
            black_box((parsed, text, interner))
        },
    )
    .unwrap();
    report_and_assert(&tuple_sort_rep);

    // Negative control: quadratic string scan workload MUST fail the scaling check.
    let quad_ctrl = check_scaling(
        "zed_syntax_quadratic_negative_control",
        100,
        3,
        generate_triple_string_lines,
        |raw| {
            let bytes = raw.as_bytes();
            let mut acc = 0u64;
            let mut i = 0usize;
            while i < bytes.len() {
                for &b in bytes {
                    acc = acc.wrapping_add(u64::from(b));
                }
                i += 64;
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_ctrl, Err(BenchError::WorkLimitExceeded { .. })),
        "negative control must reject O(n^2) workload with WorkLimitExceeded, got: {quad_ctrl:?}"
    );
}

#[test]
fn zed_syntax_decode_unterminated_unicode_escape_scaling() -> Result<(), Box<dyn std::error::Error>>
{
    let rep = check_scaling(
        "zed_syntax_decode_unterminated_unicode_escape",
        2_000,
        3,
        |n| format!("\"{}\"", "\\u{".repeat(n)),
        |raw| {
            let decoded = decode_string_literal(black_box(raw));
            assert!(decoded.is_some());
            keep(&decoded);
            decoded
        },
    )?;
    report_and_assert(&rep);
    Ok(())
}

#[test]
fn zed_syntax_parse_interp_unterminated_unicode_escape_scaling()
-> Result<(), Box<dyn std::error::Error>> {
    let rep = check_scaling(
        "zed_syntax_parse_interp_unterminated_unicode_escape",
        2_000,
        3,
        |n| format!("x = \"${{a}}{}\";\n", "\\u{".repeat(n)),
        |src| {
            let mut interner = Interner::new();
            let out = parse_module(FileId(0), black_box(src), &mut interner);
            assert!(!out.errors.is_empty());
            keep(&out);
            (out, interner)
        },
    )?;
    report_and_assert(&rep);
    Ok(())
}

#[test]
fn zed_syntax_recover_unmatched_openers_scaling() -> Result<(), Box<dyn std::error::Error>> {
    let rep = check_scaling(
        "zed_syntax_recover_unmatched_openers",
        500,
        3,
        |n| {
            let mut src = String::with_capacity(n * 20);
            for i in 0..n {
                let _ = writeln!(src, "f{i} = 1 2 (;");
            }
            (src, n)
        },
        |(src, n)| {
            let mut interner = Interner::new();
            let out = parse_module(FileId(0), black_box(src), &mut interner);
            assert_eq!(out.top_decls.len(), *n);
            keep(&out);
            (out, interner)
        },
    )?;
    report_and_assert(&rep);
    Ok(())
}

#[test]
fn zed_syntax_annot_expr_args_scaling() -> Result<(), Box<dyn std::error::Error>> {
    let rep = check_scaling(
        "zed_syntax_annot_expr_args",
        1_000,
        3,
        |n| {
            let mut src = String::with_capacity(n * 48);
            for i in 0..n {
                let _ = writeln!(src, "x{i} = @a(k: {i}) @b (y + {i}) * 2;");
            }
            src
        },
        |src| {
            let mut interner = Interner::new();
            let out = parse_module(FileId(0), black_box(src), &mut interner);
            assert!(out.errors.is_empty(), "{:?}", out.errors);
            keep(&out);
            (out, interner)
        },
    )?;
    report_and_assert(&rep);
    Ok(())
}
