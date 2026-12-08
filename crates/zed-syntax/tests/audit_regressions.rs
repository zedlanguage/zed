//! Comprehensive regression suite verifying all confirmed Slice 02 `zed-syntax`
//! audit fixes (`S2-03`, `S2-04`, `S2-05`, `S2-15`, `S2-16`, `S2-17`, `S2-18`,
//! `S2-20`, `S2-21`, `S2-22`, `S2-29`, `S2-31`, `S2-36`, `S2-40`).

use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, Decl, Expr, ImportKind, Pat, Stmt, Type, UnaryOp};
use zed_syntax::diag::syntax_error_to_diag;
use zed_syntax::error::SyntaxError;
use zed_syntax::format::{format_expr, format_module, format_pat, format_stmt, format_type};
use zed_syntax::lexer::{lex, lex_recovering};
use zed_syntax::parser::{parse_expr, parse_module, parse_pat, parse_type};
use zed_syntax::peg::{CompiledPeg, PegExecError, parse_peg};
use zed_syntax::token::TokenKind;

#[test]
fn s2_03_and_s2_17_non_associative_comparisons_ranges_and_reduce_rhs() {
    let mut interner = Interner::new();

    for chained in [
        "a == b == c",
        "a == b != c",
        "0 < x < 10",
        "a < b <= c",
        "a > b >= c",
        "a in s in t",
        "a < b not in s",
        "a is int is bool",
        "a is int is not bool",
        "a is int < b",
        "a < b is bool",
        "1..<2..<3",
        "1..=2..=3",
        "1..=2..",
    ] {
        let (_, _, errs) = parse_expr(FileId(0), chained, &mut interner);
        assert!(
            errs.iter()
                .any(|e| matches!(e, SyntaxError::NonAssociativeOp { .. })),
            "expected NonAssociativeOp for `{chained}`, got {errs:?}"
        );
        let diag = syntax_error_to_diag(&errs[0]);
        assert_eq!(diag.code, "E_SYN_NON_ASSOCIATIVE");
    }

    // Valid cross-tier and explicitly parenthesized forms round-trip cleanly.
    for (valid, expected_fmt) in [
        ("a < b == c < d", "a < b == c < d"),
        ("a is int == true", "a is int == true"),
        ("(a == b) == c", "(a == b) == c"),
        ("(a < b) < c", "(a < b) < c"),
        ("(a is int) is bool", "(a is int) is bool"),
        ("(1..<2) == (1..<2)", "1..<2 == 1..<2"),
        ("xs >< (+)", "xs >< (+)"),
        ("xs >< f(1)", "xs >< f(1)"),
        ("a + b >< f", "a + b >< f"),
        ("(xs >< f) + 1", "(xs >< f) + 1"),
        ("xs >< (f + 1)", "xs >< (f + 1)"),
        ("1..=10 >< (+)", "1..=10 >< (+)"),
    ] {
        let (a1, e1, errs1) = parse_expr(FileId(0), valid, &mut interner);
        assert!(errs1.is_empty(), "errors on `{valid}`: {errs1:?}");
        let formatted = format_expr(&a1, &interner, e1);
        let (_, _, errs2) = parse_expr(FileId(1), &formatted, &mut interner);
        assert!(
            errs2.is_empty(),
            "reparse error for `{valid}` -> `{formatted}`: {errs2:?}"
        );
        assert_eq!(formatted, expected_fmt, "canonical formatting mismatch");
    }

    // `><` RHS is strictly Postfix (`syntax.peg:142`).
    for bad_reduce in ["xs >< f + 1", "xs >< -f", "a is int + 1", "1.. + 2"] {
        let (_, _, errs) = parse_expr(FileId(0), bad_reduce, &mut interner);
        assert!(!errs.is_empty(), "expected parse error for `{bad_reduce}`");
    }
}

#[test]
fn s2_04_s2_18_s2_20_s2_21_s2_22_s2_31_parser_and_formatter_roundtrip_fixes() {
    let mut interner = Interner::new();

    // S2-04: `(a.f)(x)` preserves Call{Field} instead of collapsing to MethodCall.
    let (a1, e1, errs) = parse_expr(FileId(0), "(a.f)(x)", &mut interner);
    assert!(errs.is_empty());
    assert!(
        matches!(a1.expr(e1), Some(Expr::Call { callee, .. }) if matches!(a1.expr(*callee), Some(Expr::Field { .. })))
    );
    let fmt_call = format_expr(&a1, &interner, e1);
    assert_eq!(fmt_call, "(a.f)(x)");
    let (a2, e2, errs2) = parse_expr(FileId(1), &fmt_call, &mut interner);
    assert!(errs2.is_empty());
    assert!(
        matches!(a2.expr(e2), Some(Expr::Call { callee, .. }) if matches!(a2.expr(*callee), Some(Expr::Field { .. })))
    );

    let (am, em, em_err) = parse_expr(FileId(0), "a.f(x)", &mut interner);
    assert!(em_err.is_empty());
    assert!(matches!(am.expr(em), Some(Expr::MethodCall { .. })));
    assert_eq!(format_expr(&am, &interner, em), "a.f(x)");

    // S2-18: `with { ... }` resumes `Suffix*` loop (`syntax.peg:145`).
    for src in [
        "p with { x = 1 }.x",
        "p with { x = 1 }.x.y",
        "p with { x = 1 }.f(2)",
        "p with { x = 1 }[0]",
        "p with { x = 1 }?.y",
        "p with { x = 1 }::units",
    ] {
        let (a, e, errs) = parse_expr(FileId(0), src, &mut interner);
        assert!(errs.is_empty(), "errors for `{src}`: {errs:?}");
        let formatted = format_expr(&a, &interner, e);
        let (_, _, errs2) = parse_expr(FileId(1), &formatted, &mut interner);
        assert!(errs2.is_empty(), "reparse `{formatted}`: {errs2:?}");
    }

    // S2-20: atom payload supports RangePat, IsPat, and OrPat cleanly.
    for pat_src in [
        "#p(0..=9)",
        "#p(0..<10)",
        "#p(0..)",
        "#some(n is int)",
        "#some(is int | f64)",
        "#x(#a | #b)",
        "#ok()",
    ] {
        let (a, p, errs) = parse_pat(FileId(0), pat_src, &mut interner);
        assert!(errs.is_empty(), "pat error for `{pat_src}`: {errs:?}");
        let formatted = format_pat(&a, &interner, p);
        let (_, _, errs2) = parse_pat(FileId(1), &formatted, &mut interner);
        assert!(errs2.is_empty(), "reparse pat `{formatted}`: {errs2:?}");
        if pat_src != "#ok()" {
            assert_eq!(formatted, pat_src);
        }
    }

    // S2-21: `ends_with_open_if` walks rightmost descendants and earlier `else` arm bodies.
    for expr_src in [
        "(a + if c { b }) else _ -> { d }",
        "(!if c { b }) else _ -> { d }",
        "(a ~f~ if c { b }) else _ -> { d }",
        "(0..=if c { b }) else _ -> { d }",
        "x else _ -> (if c { 1 }) else _ -> { 2 }",
        "x else _ -> (a + if c { 1 }) else _ -> { 2 }",
        "a * (b + if c { 1 }) else _ -> { d }",
        "a ~f~ (b + c) else _ -> { d }",
        "!(a + b) else _ -> { d }",
        "0..=(a + b) else _ -> { d }",
        "x else #err(msg) -> msg",
        "x else _ -> #err(1)",
        "x else _ -> (1)",
    ] {
        let (a, e, errs) = parse_expr(FileId(0), expr_src, &mut interner);
        assert!(errs.is_empty(), "error on `{expr_src}`: {errs:?}");
        let formatted = format_expr(&a, &interner, e);
        let (_, _, errs2) = parse_expr(FileId(1), &formatted, &mut interner);
        assert!(errs2.is_empty(), "reparse `{formatted}`: {errs2:?}");
        let (a_re, e_re, _) = parse_expr(FileId(2), &formatted, &mut interner);
        assert_eq!(format_expr(&a_re, &interner, e_re), formatted);
    }

    // S2-22: canonical tight `^` formatting (`design/02-03 §4`).
    let (ap, ep, ep_err) = parse_expr(
        FileId(0),
        "(-x) ^ 2 + -(x ^ 2) + (a ^ b) ^ c + a ^ b ^ c",
        &mut interner,
    );
    assert!(ep_err.is_empty());
    assert_eq!(
        format_expr(&ap, &interner, ep),
        "(-x)^2 + -x^2 + (a^b)^c + a^b^c"
    );

    // S2-31: `(x else #a) -> y` parens before `->` & custom import pin annotation preservation.
    let m_src = r#"import geo.point as pt @blake3("abc");

f(x: int) = x test { (x else _ -> #a) -> y }

g(v: int) = match v { p where (x else _ -> #a) -> 1 };
"#;
    let out = parse_module(FileId(0), m_src, &mut interner);
    assert!(out.errors.is_empty(), "errors: {:?}", out.errors);
    let formatted = format_module(&out.arena, &interner, &out.top_decls);
    assert!(
        formatted.contains("@blake3(\"abc\")"),
        "import pin annotation lost: {formatted}"
    );
    assert!(
        formatted.contains("(x else _ -> #a) -> y"),
        "test input parens lost: {formatted}"
    );
    assert!(
        formatted.contains("where (x else _ -> #a) -> 1"),
        "match guard parens lost: {formatted}"
    );
    let out2 = parse_module(FileId(1), &formatted, &mut interner);
    assert!(out2.errors.is_empty(), "reparse errors: {:?}", out2.errors);
    assert_eq!(
        format_module(&out2.arena, &interner, &out2.top_decls),
        formatted
    );

    // Synthetic `Decl::Import` without recorded custom pin annotation defaults to `@hash`.
    let mut synth = AstArena::new();
    let p_sym = interner.intern("mod_a");
    let h_sym = interner.intern("\"sha256:0\"");
    let d_id = synth.alloc_decl(
        Decl::Import {
            path: vec![p_sym],
            kind: ImportKind::Unit { alias: None },
            pin: Some(h_sym),
        },
        Span::synthetic(),
    );
    assert_eq!(
        format_module(&synth, &interner, &[d_id]),
        "import mod_a @hash(\"sha256:0\");\n"
    );
    // Overwriting an existing recorded pin annot updates in place.
    let a_sym = interner.intern("pin");
    let b_sym = interner.intern("blake3");
    synth.set_import_pin_annot(d_id, a_sym);
    synth.set_import_pin_annot(d_id, b_sym);
    assert_eq!(synth.import_pin_annot(d_id), Some(b_sym));
}

#[test]
fn s2_15_s2_16_s2_29_lexer_nested_strings_bom_nfc_and_line_breaks() {
    let mut interner = Interner::new();

    // S2-15: nested strings with `${...}` inside interpolation holes.
    for valid_str in [
        r#""${ "${ "}" }" }""#,
        r#""a ${ "b ${ "c }" } d" } e""#,
        "\"\"\"outer ${ \"inner ${ \"}\" }\" }\"\"\"",
        "\"\"\"${ /* multi\nline */ \"ok\" }\"\"\"",
    ] {
        let res = lex(FileId(0), valid_str, &mut interner);
        assert!(res.is_ok(), "failed to lex `{valid_str}`: {res:?}");
        let toks = res.unwrap();
        assert_eq!(
            toks.len(),
            2,
            "expected single StringLit + Eof for `{valid_str}`"
        );
        assert_eq!(toks[0].kind, TokenKind::StringLit);
    }
    assert!(matches!(
        lex(
            FileId(0),
            "\"\"\"outer ${ \"broken\n }\"\"\"",
            &mut interner
        ),
        Err(SyntaxError::UnterminatedString { .. })
    ));

    // S2-16: leading UTF-8 BOM rejected with verified repair.
    let bom_src = "\u{FEFF}x = 1;";
    let bom_err = lex(FileId(0), bom_src, &mut interner).unwrap_err();
    assert!(matches!(bom_err, SyntaxError::ForbiddenBom { .. }));
    let bom_diag = syntax_error_to_diag(&bom_err);
    assert_eq!(bom_diag.code, "E_LEX_FORBIDDEN_BOM");
    let fixed_bom = bom_diag.repairs[0].apply(bom_src).unwrap();
    assert_eq!(fixed_bom, "x = 1;");
    assert!(lex(FileId(1), &fixed_bom, &mut interner).is_ok());

    // S2-16: non-NFC source rejected (NFD, QC=No, combining order, Hangul L+V & LV+T, non-boundary CCC=0).
    for non_nfc in [
        "// cafe\u{0301}\n",             // e + combining acute
        "// \u{212B}\n",                 // Angstrom sign (NFC_QC=No)
        "// \u{00E9}\u{0323}\n",         // precomposed é + dot below -> ẹ́
        "// \u{1100}\u{1161}\n",         // Hangul L + V -> 가
        "// \u{AC00}\u{11A8}\n",         // Hangul LV + T -> 각
        "// \u{09C7}\u{09BE}\n",         // Bengali vowel sign E + AA -> O (non-boundary CCC=0)
        "// \u{1EBF}\u{0323}\n",         // multi-step decomp ế + dot below
        "\"\u{0301}a\u{0323}\u{0301}\"", // non-starter leading + combining reorder
    ] {
        let err = lex(FileId(0), non_nfc, &mut interner).unwrap_err();
        assert!(
            matches!(err, SyntaxError::NonNfcSource { .. }),
            "expected NonNfcSource for `{non_nfc:?}`, got {err:?}"
        );
        assert_eq!(syntax_error_to_diag(&err).code, "E_LEX_NON_NFC");
    }

    // Valid NFC Unicode (precomposed, blocked same-CCC marks, Hangul syllables, CJK, emoji) accepted!
    let valid_nfc =
        "// café \u{1EB9}\u{0301} \u{00E9}\u{0300} \u{AC00} \u{AC01} αβγ 日本語 😀\nx = 1;\n";
    assert!(lex(FileId(0), valid_nfc, &mut interner).is_ok());

    // S2-29: strict `[ \t\r\n]` whitespace (`\x0c` rejected), bare `\r` endings,
    // unknown escape does NOT consume `\n`/`\r`, multi-line block comment in single-line hole rejected.
    assert!(matches!(
        lex(FileId(0), "\x0cx = 1;", &mut interner),
        Err(SyntaxError::UnexpectedChar { ch: '\x0c', .. })
    ));
    let cr_comment = lex(FileId(0), "// hi\rx = 1;", &mut interner).unwrap();
    assert_eq!(cr_comment.len(), 5); // x = 1 ; Eof
    assert!(matches!(
        lex(FileId(0), "\"hi\r\"", &mut interner),
        Err(SyntaxError::UnterminatedString { .. })
    ));
    assert!(matches!(
        lex(FileId(0), "\"${ x\r }\"", &mut interner),
        Err(SyntaxError::UnterminatedString { .. })
    ));
    assert!(matches!(
        lex(FileId(0), "~a\r~", &mut interner),
        Err(SyntaxError::InvalidInfix { .. })
    ));
    assert!(matches!(
        lex(FileId(0), "\"${ /* a\nb */ }\"", &mut interner),
        Err(SyntaxError::UnterminatedString { .. })
    ));
    assert!(matches!(
        lex(FileId(0), "\"${ /* unclosed", &mut interner),
        Err(SyntaxError::UnterminatedString { .. })
    ));
    let esc_nl = lex_recovering(FileId(0), "\"\\\n\"", &mut interner);
    assert!(
        esc_nl
            .errors
            .iter()
            .any(|e| matches!(e, SyntaxError::InvalidEscape { .. })),
        "missing InvalidEscape: {:?}",
        esc_nl.errors
    );
    assert!(
        esc_nl
            .errors
            .iter()
            .any(|e| matches!(e, SyntaxError::UnterminatedString { .. })),
        "unknown escape swallowed newline: {:?}",
        esc_nl.errors
    );
}

#[test]
fn s2_05_deep_100k_nesting_zero_stack_overflow_across_all_passes() {
    const N: usize = 100_000;
    let mut interner = Interner::new();

    // 1. Lexer: 100k nested interpolation holes and 100k nested block comments.
    let deep_holes = format!("{}\"x\"", "\"${".repeat(N));
    assert!(matches!(
        lex(FileId(0), &deep_holes, &mut interner),
        Err(SyntaxError::UnterminatedString { .. })
    ));
    let deep_comments = format!("{}{}", "/*".repeat(N), "*/".repeat(N));
    assert!(lex(FileId(0), &deep_comments, &mut interner).is_ok());

    // 2. Parser: 100k nested parens, unclosed parens, brackets, blocks, unary `-`,
    // right-assoc `^`, lambdas, `else if`, patterns, types, `!` types, arrow types, decls.
    let deep_exprs = [
        format!("{}1{}", "(".repeat(N), ")".repeat(N)),
        "(".repeat(N),
        format!("{}1{}", "[".repeat(N), "]".repeat(N)),
        format!("{}1{}", "{".repeat(N), "}".repeat(N)),
        format!("{}1", "-".repeat(N)),
        format!("{}1", "a ^ ".repeat(N)),
        format!("{}1", "x -> ".repeat(N)),
    ];
    for src in &deep_exprs {
        let (_, _, errs) = parse_expr(FileId(0), src, &mut interner);
        assert!(
            errs.iter()
                .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. })),
            "expected NestingTooDeep for deep expr (len={}), got {} errs",
            src.len(),
            errs.len()
        );
    }

    // Iterative `else if` chain handles deep flat branches (`10_000` arms) with O(1) stack!
    let long_if_chain = format!(
        "if c {{ 1 }}{} else {{ 2 }}",
        " else if c { 1 }".repeat(10_000)
    );
    let (if_arena, if_root, if_errs) = parse_expr(FileId(0), &long_if_chain, &mut interner);
    assert!(if_errs.is_empty(), "iterative else-if failed: {if_errs:?}");
    assert!(format_expr(&if_arena, &interner, if_root).len() > long_if_chain.len());

    let deep_pat = format!("{}_{}", "(".repeat(N), ")".repeat(N));
    let (_, _, pat_errs) = parse_pat(FileId(0), &deep_pat, &mut interner);
    assert!(
        pat_errs
            .iter()
            .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. }))
    );

    for deep_ty in [
        format!("{}int{}", "(".repeat(N), ")".repeat(N)),
        format!("{}int", "!".repeat(N)),
        format!("{}int", "int -> ".repeat(N)),
        format!("{}int[0..=1]{}", "(".repeat(900), ")".repeat(900)),
    ] {
        let (_, _, ty_errs) = parse_type(FileId(0), &deep_ty, &mut interner);
        assert!(
            ty_errs
                .iter()
                .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. }))
        );
    }

    // Deeply nested block declarations hit `parse_decl`'s depth guard at exact limit 384.
    // Top-level `parse_decl` (1) + 383 nested blocks via `parse_expr_ctx` = 384!
    let deep_decl = format!("{}local x = 1;{}", "{".repeat(383), "}".repeat(383));
    let decl_out = parse_module(FileId(0), &deep_decl, &mut interner);
    assert!(
        decl_out
            .errors
            .iter()
            .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. }))
    );

    // 3. Parser + iterative Formatter on 100k left-deep arithmetic spine (valid syntax!).
    let mut wide_sum = String::with_capacity(N * 4);
    wide_sum.push('a');
    for _ in 1..N {
        wide_sum.push_str(" + a");
    }
    let (arena_sum, sum_id, sum_errs) = parse_expr(FileId(0), &wide_sum, &mut interner);
    assert!(sum_errs.is_empty());
    let formatted_sum = format_expr(&arena_sum, &interner, sum_id);
    assert_eq!(formatted_sum.len(), wide_sum.len());

    // 4. Iterative Formatter on 100k-deep synthetic AST (Expr, Type, Pat, Stmt, Decl).
    let mut synth = AstArena::new();
    let sp = Span::synthetic();
    let x_sym = interner.intern("x");
    let mut e = synth.alloc_expr(Expr::Name(x_sym), sp);
    let mut t = synth.alloc_type(Type::Infer, sp);
    let mut p = synth.alloc_pat(Pat::Wild, sp);
    for _ in 0..N {
        e = synth.alloc_expr(
            Expr::Unary {
                op: UnaryOp::Neg,
                operand: e,
            },
            sp,
        );
        t = synth.alloc_type(Type::Not(t), sp);
        p = synth.alloc_pat(Pat::Tuple(vec![p]), sp);
    }
    assert_eq!(format_expr(&synth, &interner, e).len(), N + 1);
    assert_eq!(format_type(&synth, &interner, t).len(), N + 1);
    assert_eq!(format_pat(&synth, &interner, p).len(), N * 3 + 1);
    let st = synth.alloc_stmt(Stmt::Expr(e), sp);
    assert_eq!(format_stmt(&synth, &interner, st).len(), N + 2);

    // 5. PEG Engine: 100k nested parens returns NestingTooDeep with zero stack overflow.
    let peg_g = parse_peg("E = '(' E ')' | '1' L1").unwrap();
    let compiled = CompiledPeg::compile(&peg_g).unwrap();
    let peg_input = format!("{}1{}", "(".repeat(N), ")".repeat(N));
    assert!(matches!(
        compiled.parse("E", &peg_input),
        Err(PegExecError::NestingTooDeep { .. })
    ));
}

#[test]
fn s2_36_and_s2_40_peg_lr_lookahead_eviction_and_sparse_memo_memory() {
    // S2-36: LR cycle interacting with negative lookahead must not leak stale memo entries
    // for sibling rules evaluated during intermediate or aborted LR iterations.
    let g1 = parse_peg("S = A 'z' | B L1\nA = B 'x' | 'a' L1\nB = !A 'a' | A 'b' L1").unwrap();
    let c1 = CompiledPeg::compile(&g1).unwrap();
    let r1 = c1.parse("S", "ab").unwrap();
    assert!(r1.full_match, "B should match `ab` after A settles to `a`");
    let r2 = c1.parse("S", "a").unwrap();
    assert!(!r2.full_match, "!A must fail once A settles to `a`");

    // S2-40: Sparse memo handles a 150-rule grammar over a 1 MiB input with tiny O(visited)
    // memory (dense table would allocate ~2.4 GiB and OOM!).
    let mut big_grammar_src = String::new();
    big_grammar_src.push_str("Top = 'z' R1 L1\n");
    for i in 1..150 {
        big_grammar_src.push_str(&format!("R{i} = 'a' R{} | 'b' L1\n", i + 1));
    }
    big_grammar_src.push_str("R150 = 'c' L1\n");
    let big_g = parse_peg(&big_grammar_src).unwrap();
    let big_c = CompiledPeg::compile(&big_g).unwrap();
    let one_mib = "x".repeat(1_000_000);
    let res = big_c.parse("Top", &one_mib).unwrap();
    assert!(!res.full_match);
    assert_eq!(res.matched_len, 0);

    // Exercise SparseMemo version-table growth (> 16 distinct LR positions).
    let lr_g = parse_peg("S = (A ';')+ L1\nA = A 'a' | 'a' L1").unwrap();
    let lr_c = CompiledPeg::compile(&lr_g).unwrap();
    let many_lr_positions = "aa;".repeat(40);
    let lr_res = lr_c.parse("S", &many_lr_positions).unwrap();
    assert!(lr_res.full_match);
    assert!(lr_res.stats.cycles_closed >= 40);
}
