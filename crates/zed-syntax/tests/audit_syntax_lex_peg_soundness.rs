//! Adversarial soundness, security, UTF-8 boundary, stack-overflow, and
//! backtracking-DoS regression suite for `zed-syntax` Slice A
//! (`lexer`, `peg`, `user_grammar`, `ast_eq`, `diag`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena as RichAstArena, BinOp as RichBinOp, Expr as RichExpr};
use zed_syntax::diag::{RepairApplyError, SyntaxEdit, SyntaxRepair};
use zed_syntax::user_grammar::{
    CompiledUserGrammar, GrammarExecError, GrammarVerifyError, fmt_canon_f64,
    parse_user_grammar_spec, verify_user_grammar,
};
use zed_syntax::{
    CompiledPeg, SyntaxError, TokenKind, check_exprs_structurally_equal, decode_string_literal,
    lex, lex_recovering, parse_peg, syntax_error_to_diag,
};

type TestRes = Result<(), Box<dyn Error>>;

fn compile_user_grammar(src: &str) -> Result<CompiledUserGrammar, Box<dyn Error>> {
    let spec = parse_user_grammar_spec(src)?;
    Ok(CompiledUserGrammar::compile(&spec)?)
}

#[test]
fn lexer_bom_crlf_and_multibyte_utf8_boundaries_are_sound() -> TestRes {
    let mut interner = Interner::new();
    let bom_err = lex(FileId(0), "\u{FEFF}a = 1;", &mut interner)
        .err()
        .ok_or("expected leading UTF-8 BOM to be rejected")?;
    assert!(matches!(bom_err, SyntaxError::ForbiddenBom { .. }));
    let src = "a = 1;\r\n// café 🚀\r\nb = \"héllo 🌍\";\r\n";
    let tokens = lex(FileId(0), src, &mut interner)?;
    assert!(!tokens.is_empty());
    for tok in &tokens {
        let s = tok.span.start.0 as usize;
        let e = tok.span.end.0 as usize;
        assert!(s <= e && e <= src.len());
        assert!(src.is_char_boundary(s));
        assert!(src.is_char_boundary(e));
    }

    // Invalid multi-byte characters and mid-file BOM must produce valid UTF-8 error spans.
    let bad_src = "x = 1; \u{FEFF} § 🚀 `";
    let lexed = lex_recovering(FileId(0), bad_src, &mut interner);
    assert!(!lexed.errors.is_empty());
    for err in &lexed.errors {
        let diag = syntax_error_to_diag(err);
        for lbl in &diag.labels {
            let s = lbl.span.start.0 as usize;
            let e = lbl.span.end.0 as usize;
            assert!(s <= e && e <= bad_src.len());
            assert!(bad_src.is_char_boundary(s));
            assert!(bad_src.is_char_boundary(e));
        }
    }
    Ok(())
}

#[test]
fn lexer_malformed_unicode_escapes_and_non_nfc_fail_closed() {
    for bad in [
        r#""\u{}""#,
        r#""\u{D800}""#,
        r#""\u{DFFF}""#,
        r#""\u{110000}""#,
        r#""\u{1234567}""#,
        r#""\u{41""#,
        r#""\q""#,
        r#""unterminated"#,
    ] {
        let mut interner = Interner::new();
        assert!(
            lex(FileId(0), bad, &mut interner).is_err(),
            "expected lex({bad}) to fail closed"
        );
    }

    assert!(decode_string_literal(r#""trailing\"#).is_none());

    // Non-NFC decomposed combining sequence (e + U+0301) must be rejected with valid byte spans.
    let mut interner = Interner::new();
    let non_nfc = "x = \"cafe\u{0301}\";";
    let lexed = lex_recovering(FileId(0), non_nfc, &mut interner);
    assert!(
        !lexed.errors.is_empty(),
        "non-NFC source must emit an NFC diagnostic"
    );
    for err in &lexed.errors {
        let diag = syntax_error_to_diag(err);
        for lbl in &diag.labels {
            let s = lbl.span.start.0 as usize;
            let e = lbl.span.end.0 as usize;
            assert!(non_nfc.is_char_boundary(s) && non_nfc.is_char_boundary(e));
        }
    }
}

#[test]
fn lexer_deep_nested_block_comments_and_interpolations_do_not_overflow_stack() -> TestRes {
    let depth = 2_000usize;
    let mut nested = String::with_capacity(depth * 6 + 16);
    for _ in 0..depth {
        nested.push_str("/* ");
    }
    nested.push_str("inner");
    for _ in 0..depth {
        nested.push_str(" */");
    }
    nested.push_str(" x = 42;");

    let mut interner = Interner::new();
    let toks = lex(FileId(0), &nested, &mut interner)?;
    assert!(toks.iter().any(|t| matches!(t.kind, TokenKind::IntLit)));

    // Unclosed deeply nested block comment must fail closed cleanly.
    let unclosed = "/* ".repeat(500) + "eof";
    assert!(lex(FileId(0), &unclosed, &mut interner).is_err());

    // Deeply nested string interpolation must lex iteratively without stack overflow.
    let interp_depth = 128usize;
    let mut interp = String::new();
    for _ in 0..interp_depth {
        interp.push_str("\"${");
    }
    interp.push('1');
    for _ in 0..interp_depth {
        interp.push_str("}\"");
    }
    let lexed = lex_recovering(FileId(0), &interp, &mut interner);
    assert!(lexed.errors.is_empty());
    Ok(())
}

#[test]
fn lexer_numeric_literal_edges_and_malformed_numbers_fail_closed() -> TestRes {
    let mut interner = Interner::new();
    let good = "a = 9223372036854775807; b = 0xFFFF_FFFF_FFFF_FFFF; c = 1.5e-10; d = 0b1010_0101; e = 0o77_55;";
    let toks = lex(FileId(0), good, &mut interner)?;
    assert!(toks.len() > 10);

    for bad in ["1__2", "1_", "0x_1", "0b2", "0o8", "1e", "1e+", "0x", "0b"] {
        let mut i2 = Interner::new();
        let res = lex(FileId(0), bad, &mut i2);
        assert!(res.is_err(), "expected malformed numeric `{bad}` to error");
    }
    Ok(())
}

#[test]
fn peg_deep_nesting_fails_closed_and_backtracking_is_packrat_linear() -> TestRes {
    // Exceeding MAX_PEG_PARSE_DEPTH (256) must return an error, never stack overflow.
    let depth = 300usize;
    let deep_spec = format!("S = {}\"a\"{}\n", "(".repeat(depth), ")".repeat(depth));
    let err = parse_peg(&deep_spec)
        .err()
        .ok_or("expected deep PEG nesting to fail closed")?;
    assert!(
        err.to_string().contains("depth"),
        "unexpected error message: {err}"
    );

    // Classic exponential-without-memoization PEG grammar: S <- "a" S "b" / "a" S "c" / "a".
    let exp_grammar = parse_peg("S = \"a\" S \"b\" | \"a\" S \"c\" | \"a\"\n")?;
    let compiled = CompiledPeg::compile(&exp_grammar)?;
    let n = 80usize;
    let input = format!("{}{}", "a".repeat(n + 1), "c".repeat(n));
    let res = compiled.parse("S", &input)?;
    assert!(res.full_match);
    assert_eq!(res.matched_len, input.len());
    assert!(
        res.stats.cache_hits > 0,
        "packrat memoization must absorb exponential backtracking"
    );

    // Guarded left-recursive PEG rule must terminate and match full input.
    let lr_grammar = parse_peg("E = E \"+\" \"n\" | \"n\"\n")?;
    let lr = CompiledPeg::compile(&lr_grammar)?;
    let lr_input = "n+n+n+n+n+n+n+n";
    let lr_res = lr.parse("E", lr_input)?;
    assert!(lr_res.full_match);
    assert_eq!(lr_res.matched_len, lr_input.len());
    Ok(())
}

#[test]
fn user_grammar_rejects_mixed_mode_and_binary_oom_length_prefix() -> TestRes {
    // Binary-only scalar mixed with text literal must fail strict mode separation.
    let mixed = r#"struct Bad grammar { "x" v: u8 }"#;
    let spec = parse_user_grammar_spec(mixed)?;
    let err = verify_user_grammar(&spec)
        .err()
        .ok_or("expected mixed text/binary grammar to fail verification")?;
    assert!(matches!(err, GrammarVerifyError::MixedTextAndBinary { .. }));

    // Binary length-prefix OOM attack: claims u32::MAX elements in a 4-byte payload.
    let bin_src = r#"
        struct Packet grammar {
            n: u32 with endian(#big)
            body: u8* with length(n)
        }
    "#;
    let compiled = compile_user_grammar(bin_src)?;
    let oom_payload = [0xFFu8, 0xFF, 0xFF, 0xFF];
    let dec_err = compiled
        .parse_bytes("Packet", &oom_payload)
        .err()
        .ok_or("expected OOM length-prefix payload to fail closed")?;
    assert!(matches!(dec_err, GrammarExecError::Syntax(_)));
    Ok(())
}

#[test]
fn user_grammar_deep_nesting_recovery_and_canon_f64_edges() -> TestRes {
    let nested_src = r#"
        struct Wrap grammar { "(" inner: Val ")" }
        struct Leaf grammar { n: int }
        type Val = Wrap | Leaf;
    "#;
    let compiled = compile_user_grammar(nested_src)?;
    let depth = 600usize;
    let input = format!("{}42{}", "(".repeat(depth), ")".repeat(depth));
    let doc = compiled.parse_text("Val", &input)?;
    let printed = compiled.serialize_text(&doc)?;
    assert_eq!(printed, input);

    // Multi-record recovery with multi-byte UTF-8 around broken records.
    let rec_src = r#"struct Item grammar { "k" "=" v: int }"#;
    let rec_g = compile_user_grammar(rec_src)?;
    let rec_in = "k=1;k=café;k=2;k=🚀;k=3;";
    let recovered = rec_g.parse_text_recovering("Item", rec_in, b';')?;
    assert_eq!(recovered.ok_count, 3);
    assert_eq!(recovered.error_count, 2);

    // Canonical f64 formatting edge cases.
    assert_eq!(fmt_canon_f64(0.0), "0.0");
    assert_eq!(fmt_canon_f64(-0.0), "-0.0");
    assert_eq!(fmt_canon_f64(f64::NAN), "nan");
    assert_eq!(fmt_canon_f64(f64::INFINITY), "inf");
    assert_eq!(fmt_canon_f64(f64::NEG_INFINITY), "-inf");
    assert_eq!(fmt_canon_f64(1e-6), "0.000001");
    assert_eq!(fmt_canon_f64(1e-7), "1.0e-7");
    assert_eq!(fmt_canon_f64(1e21), "1.0e21");
    assert!(fmt_canon_f64(f64::MIN_POSITIVE).contains('e'));
    assert!(fmt_canon_f64(f64::MAX).contains('e'));
    Ok(())
}

#[test]
fn ast_eq_handles_20k_deep_expression_iteratively() -> TestRes {
    let depth = 20_000usize;
    let syn = Span::synthetic();
    let mut a = RichAstArena::new();
    let mut b = RichAstArena::new();
    let mut ia = Interner::new();
    let mut ib = Interner::new();

    let s0a = ia.intern("0");
    let s0b = ib.intern("0");
    let s1a = ia.intern("1");
    let s1b = ib.intern("1");
    let mut ea = a.alloc_expr(RichExpr::Int(s0a), syn);
    let mut eb = b.alloc_expr(RichExpr::Int(s0b), syn);
    for _ in 0..depth {
        let ra = a.alloc_expr(RichExpr::Int(s1a), syn);
        let rb = b.alloc_expr(RichExpr::Int(s1b), syn);
        ea = a.alloc_expr(
            RichExpr::Binary {
                op: RichBinOp::Add,
                lhs: ea,
                rhs: ra,
            },
            syn,
        );
        eb = b.alloc_expr(
            RichExpr::Binary {
                op: RichBinOp::Add,
                lhs: eb,
                rhs: rb,
            },
            syn,
        );
    }

    check_exprs_structurally_equal(&a, &ia, ea, &b, &ib, eb)?;

    // Mutate the deepest leaf in a separate clone and confirm mismatch detection.
    let mut c = RichAstArena::new();
    let s999 = ib.intern("999999");
    let mut ec = c.alloc_expr(RichExpr::Int(s999), syn);
    for _ in 0..depth {
        let rc = c.alloc_expr(RichExpr::Int(s1b), syn);
        ec = c.alloc_expr(
            RichExpr::Binary {
                op: RichBinOp::Add,
                lhs: ec,
                rhs: rc,
            },
            syn,
        );
    }
    assert!(check_exprs_structurally_equal(&a, &ia, ea, &c, &ib, ec).is_err());
    Ok(())
}

#[test]
fn syntax_repair_apply_rejects_oob_non_boundary_and_overlapping_edits() {
    let src = "café = 1;";
    // Reversed span (start > end).
    let rev = SyntaxRepair::single(
        "reversed",
        Span {
            file: FileId(0),
            start: BytePos(4),
            end: BytePos(2),
        },
        "",
    );
    assert!(matches!(
        rev.apply(src),
        Err(RepairApplyError::OutOfBounds { .. })
    ));

    // Out-of-bounds span (end > src.len()).
    let oob = SyntaxRepair::single("oob", Span::new(FileId(0), BytePos(0), BytePos(999)), "");
    assert!(matches!(
        oob.apply(src),
        Err(RepairApplyError::OutOfBounds { .. })
    ));

    // Mid-UTF-8-char-boundary ('é' is bytes 3..5 in "café = 1;").
    let mid = SyntaxRepair::single(
        "mid-utf8",
        Span::new(FileId(0), BytePos(4), BytePos(5)),
        "e",
    );
    assert!(matches!(
        mid.apply(src),
        Err(RepairApplyError::InvalidUtf8Boundary { .. })
    ));

    // Overlapping edits.
    let ov = SyntaxRepair::multi(
        "overlap",
        vec![
            SyntaxEdit {
                span: Span::new(FileId(0), BytePos(0), BytePos(3)),
                replacement: "a".to_owned(),
            },
            SyntaxEdit {
                span: Span::new(FileId(0), BytePos(2), BytePos(6)),
                replacement: "b".to_owned(),
            },
        ],
    );
    assert!(matches!(
        ov.apply(src),
        Err(RepairApplyError::OverlappingEdits { .. })
    ));
}
