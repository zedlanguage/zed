//! Regression tests for lexical parity, interpolation & triple-string dedent,
//! Fortress/brace formatting, arrow type & 1-tuple parsing, balanced recovery,
//! delimiter/escaped-char diagnostics, deep stack safety, and transparent LR.

use std::fs;
use std::path::Path;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr, Stmt, Type};
use zed_syntax::diag::{syntax_error_to_diag, syntax_errors_to_diags};
use zed_syntax::error::SyntaxError;
use zed_syntax::format::{format_expr, format_type, infix_operand_needs_parens};
use zed_syntax::lexer::{lex, lex_recovering};
use zed_syntax::parser::{parse_expr, parse_module, parse_pat, parse_type};
use zed_syntax::peg::{
    CompiledPeg, LEXICAL_EXTERNAL_RULES, PegAlt, PegError, PegExecError, PegExpr, PegGrammar,
    PegRule, parse_peg, verify_peg,
};
use zed_syntax::token::TokenKind;

#[test]
fn deep_match_guards_test_tables_and_peg_chains_are_stack_safe() {
    let mut interner = Interner::new();

    // Deep nested match guards `G_{n+1} = match x { _ where G_n -> true, _ -> false }`.
    let n_guards = 1_500usize;
    let mut guard_src = String::from("true");
    for _ in 0..n_guards {
        guard_src = format!("match x {{ _ where {guard_src} -> true, _ -> false }}");
    }
    let (_, _, errs) = parse_expr(FileId(0), &guard_src, &mut interner);
    assert!(
        errs.iter()
            .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. })),
        "expected NestingTooDeep for nested match guards, got {errs:?}"
    );

    // Deep nested PEG `!`, `&`, `(`, `*`, and `%` chains in `parse_peg`.
    let n_peg = 2_000usize;
    for bad_peg in [
        format!("A = {}'x' L1", "!".repeat(n_peg)),
        format!("A = {}'x' L1", "&".repeat(n_peg)),
        format!("A = {}'x'{} L1", "(".repeat(n_peg), ")".repeat(n_peg)),
        format!("A = 'x'{} L1", "*".repeat(n_peg)),
        format!("A = {}'x' L1", "'a' % ".repeat(n_peg)),
    ] {
        assert!(
            matches!(parse_peg(&bad_peg), Err(PegError::Syntax { .. })),
            "expected PEG syntax depth error for deep chain"
        );
    }

    // Programmatically constructed 10,000-deep `PegExpr` must verify, compile,
    // fail cleanly with `NestingTooDeep` on execute, and drop without overflow.
    let mut deep = PegExpr::Literal("x".to_owned());
    for i in 0..10_000usize {
        deep = match i % 5 {
            0 => PegExpr::NotPred(Box::new(deep)),
            1 => PegExpr::AndPred(Box::new(deep)),
            2 => PegExpr::Optional(Box::new(deep)),
            3 => PegExpr::OneOrMore(Box::new(deep)),
            _ => PegExpr::ZeroOrMore(Box::new(deep)),
        };
    }
    let grammar = PegGrammar {
        rules: vec![PegRule {
            name: "A".to_owned(),
            line: 1,
            alternatives: vec![PegAlt {
                expr: deep,
                layer: Some(1),
                line: 1,
            }],
        }],
    };
    let report = verify_peg(&grammar, &[]).expect("iterative verify_peg handles deep PegExpr");
    assert_eq!(report.rules.len(), 1);
    let compiled = CompiledPeg::compile(&grammar).expect("iterative compile handles deep PegExpr");
    assert!(matches!(
        compiled.parse("A", "x"),
        Err(PegExecError::NestingTooDeep { .. })
    ));
    drop(grammar);
}

#[test]
fn formatter_preserves_fortress_infix_and_brace_body_parens() {
    let mut interner = Interner::new();

    // Fortress `E_INFIX_PRECEDENCE` parentheses must be preserved by `format_expr`.
    for (src, expected) in [
        ("p ~scale~ (k * 2)", "p ~scale~ (k * 2)"),
        ("(a + b) ~dot~ (c - d)", "(a + b) ~dot~ (c - d)"),
        ("(-p) ~plus~ v", "(-p) ~plus~ v"),
        ("(-1) ~plus~ v", "(-1) ~plus~ v"),
        ("p ~plus~ -1", "p ~plus~ -1"),
        ("p ~plus~ -1.5", "p ~plus~ -1.5"),
        ("p ~plus~ -1r", "p ~plus~ -1r"),
        ("p ~plus~ (-v)", "p ~plus~ (-v)"),
        ("(!a) ~xor~ (!b)", "(!a) ~xor~ (!b)"),
        ("(a^2) ~f~ b", "(a^2) ~f~ b"),
        ("a ~f~ b ~g~ c", "a ~f~ b ~g~ c"),
        ("a ~f~ (b ~g~ c)", "a ~f~ (b ~g~ c)"),
    ] {
        let (arena, root, errs) = parse_expr(FileId(0), src, &mut interner);
        assert!(errs.is_empty(), "parse error on `{src}`: {errs:?}");
        assert_eq!(format_expr(&arena, &interner, root), expected);
    }

    // Direct predicate sanity check on `infix_operand_needs_parens`.
    let (arena, root, errs) = parse_expr(FileId(0), "p ~scale~ (k * 2)", &mut interner);
    assert!(errs.is_empty());
    assert!(matches!(arena.expr(root), Some(Expr::InfixCall { .. })));
    if let Some(Expr::InfixCall { lhs, rhs, .. }) = arena.expr(root) {
        assert!(!infix_operand_needs_parens(&arena, *lhs, true));
        assert!(infix_operand_needs_parens(&arena, *rhs, false));
    }

    // `{...}`-prefixed bodies on `Lambda`, `MatchArm`, and `ElseArm` must stay parenthesized,
    // while standalone `Block`/`Record` bodies remain clean and unparenthesized.
    for (src, expected) in [
        ("x -> ({ a: 1 }.a)", "x -> ({ a: 1 }.a)"),
        ("x -> ({ y = 1; y } + 1)", "x -> ({\n  y = 1;\n  y\n} + 1)"),
        (
            "match v { _ -> ({ a: 1 }.a) }",
            "match v { _ -> ({ a: 1 }.a) }",
        ),
        ("y else #err -> ({ a: 1 }.a)", "y else #err -> ({ a: 1 }.a)"),
        ("y else _ -> ({ a: 1 }.a)", "y else _ -> ({ a: 1 }.a)"),
        ("x -> ({ a: 1 })", "x -> ({ a: 1 })"),
        ("x -> ({ 1, 2 })", "x -> ({ 1, 2 })"),
        ("x -> ({})", "x -> ({})"),
    ] {
        let (a1, e1, errs1) = parse_expr(FileId(0), src, &mut interner);
        assert!(errs1.is_empty(), "parse1 error on `{src}`: {errs1:?}");
        let formatted = format_expr(&a1, &interner, e1);
        assert_eq!(formatted, expected);
        let (a2, e2, errs2) = parse_expr(FileId(1), &formatted, &mut interner);
        assert!(
            errs2.is_empty(),
            "reparse error on `{formatted}`: {errs2:?}"
        );
        assert_eq!(format_expr(&a2, &interner, e2), formatted);
    }
}

#[test]
fn arrow_types_preserve_one_tuple_and_reject_unparenthesized_unions() {
    let mut interner = Interner::new();

    let (a1, t1, e1) = parse_type(FileId(0), "(int,) -> bool", &mut interner);
    assert!(e1.is_empty(), "unexpected errors: {e1:?}");
    assert!(matches!(
        a1.ty(t1),
        Some(Type::Arrow { params, .. }) if params.len() == 1
            && matches!(a1.ty(params[0].ty), Some(Type::Tuple(xs)) if xs.len() == 1)
    ));
    assert_eq!(format_type(&a1, &interner, t1), "((int,)) -> bool");

    // `((int,)) -> bool` parses to the exact same 1-tuple parameter shape (no double tuple).
    let (a2, t2, e2) = parse_type(FileId(0), "((int,)) -> bool", &mut interner);
    assert!(e2.is_empty());
    assert!(matches!(
        a2.ty(t2),
        Some(Type::Arrow { params, .. }) if params.len() == 1
            && matches!(a2.ty(params[0].ty), Some(Type::Tuple(xs)) if xs.len() == 1)
    ));

    // `(positional int) -> bool` and `(positional 123) -> bool` are rejected.
    for bad in ["(positional int) -> bool", "(positional 123) -> bool"] {
        let (_, _, errs) = parse_type(FileId(0), bad, &mut interner);
        assert!(!errs.is_empty(), "expected error for `{bad}`");
    }

    // Unparenthesized union/intersection/difference before `->` MUST be rejected with guidance.
    for bad in [
        "int | #a -> int",
        "int & bool -> int",
        "int \\ 0 -> int",
        "(int | #a) | bool -> int",
    ] {
        let (_, _, errs) = parse_type(FileId(0), bad, &mut interner);
        assert!(!errs.is_empty(), "expected arrow LHS error for `{bad}`");
        let msg = errs[0].to_string();
        assert!(
            msg.contains("(A | B) -> C") && msg.contains("A | (B -> C)"),
            "expected both parenthesized readings in diagnostic, got: {msg}"
        );
    }
    for good in [
        "(int | #a) -> int",
        "int | (#a -> int)",
        "!#none -> int",
        "int[0..=10] -> int",
    ] {
        let (_, _, errs) = parse_type(FileId(0), good, &mut interner);
        assert!(errs.is_empty(), "expected `{good}` to parse, got {errs:?}");
    }
}

#[test]
fn differential_lexical_peg_matches_lexer_and_detects_bidi_in_infix() {
    let lex_peg_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/grammar/lexical.peg");
    let lex_peg_src = fs::read_to_string(&lex_peg_path).expect("read lexical.peg");
    let grammar = parse_peg(&lex_peg_src).expect("parse lexical.peg");
    verify_peg(&grammar, LEXICAL_EXTERNAL_RULES).expect("verify lexical.peg");
    let compiled = CompiledPeg::compile(&grammar).expect("compile lexical.peg");
    let mut interner = Interner::new();

    let cases = [
        // Valid forms.
        ("in'", true),
        ("match'", true),
        ("type'", true),
        ("~in'~", true),
        ("~if'~", true),
        ("~infix~", true),
        ("0x2A", true),
        ("0X2A", true),
        ("0o77", true),
        ("0O77", true),
        ("0b1010", true),
        ("0B1010", true),
        ("1.foo", true),
        ("1._foo", true),
        ("// comment\r\nx = 1;", true),
        ("/* outer /* inner */ */ x", true),
        ("\"ok ${1 + 2}\"", true),
        // Invalid forms — BOTH `lexical.peg` and `zed_syntax::lex` MUST reject.
        ("~if~", false),
        ("~in~", false),
        ("/*x", false),
        ("/* unclosed /* inner */", false),
        ("/* \u{202E} */", false),
        ("\"a\rb\"", false),
        ("\"a\nb\"", false),
        ("1._5", false),
        ("1.__5", false),
        ("1_.5", false),
        ("07", false),
        ("10_", false),
        ("0x_1", false),
    ];

    for (src, expect_ok) in cases {
        let peg_ok = compiled.parse("Source", src).expect("run peg").full_match;
        let lex_ok = lex(FileId(0), src, &mut interner).is_ok();
        assert_eq!(
            peg_ok, expect_ok,
            "lexical.peg verdict mismatch for `{src}`"
        );
        assert_eq!(lex_ok, expect_ok, "lexer verdict mismatch for `{src}`");
    }

    // Verify `in'` lexes as `TokenKind::Ident` and `~in'~` as `TokenKind::Infix`.
    let toks = lex(FileId(0), "in' ~in'~ 0X2A", &mut interner).unwrap();
    assert!(matches!(toks[0].kind, TokenKind::Ident(_)));
    assert!(matches!(toks[1].kind, TokenKind::Infix(_)));
    assert_eq!(toks[2].kind, TokenKind::IntLit);

    // `1._5` specifically emits `SyntaxError::InvalidNumber`.
    assert!(matches!(
        lex(FileId(0), "1._5", &mut interner),
        Err(SyntaxError::InvalidNumber { .. })
    ));

    // Bidi control inside malformed closed or unterminated `~...~` emits `ForbiddenBidiChar`.
    for bad in ["~foo\u{202E}bar~", "~foo\u{202E}bar"] {
        let lexed = lex_recovering(FileId(0), bad, &mut interner);
        assert!(
            lexed
                .errors
                .iter()
                .any(|e| matches!(e, SyntaxError::ForbiddenBidiChar { ch: '\u{202E}', .. })),
            "expected ForbiddenBidiChar for `{bad}`, got {:?}",
            lexed.errors
        );
    }
}

#[test]
fn interpolation_expression_validation_and_triple_string_dedent() {
    let mut interner = Interner::new();

    // Invalid expressions inside `${...}` MUST be rejected with original source offsets.
    for (src, expected_offset) in [
        ("\"${1 +}\"", 6u32),
        ("\"${}\"", 3u32),
        ("\"${   }\"", 6u32),
        ("\"${1 2}\"", 5u32),
        ("\"${07}\"", 3u32),
        ("\"${a == b == c}\"", 10u32),
        ("\"${\"inner ${1 +}\"}\"", 15u32),
    ] {
        let (_, _, errs) = parse_expr(FileId(0), src, &mut interner);
        assert!(
            !errs.is_empty(),
            "expected error for malformed interpolation `{src}`"
        );
        assert_eq!(
            errs[0].span().start.0,
            expected_offset,
            "unexpected span offset for `{src}`: {:?}",
            errs[0]
        );
    }

    // Malformed `${...}` is also rejected in type, pattern, and import-pin strings.
    let (_, _, ty_e) = parse_type(FileId(0), "\"${1 +}\"", &mut interner);
    let (_, _, pat_e) = parse_pat(FileId(0), "\"${1 +}\"", &mut interner);
    let pin_m = parse_module(FileId(0), "import a @hash(\"${1 +}\");", &mut interner);
    assert!(!ty_e.is_empty() && !pat_e.is_empty() && !pin_m.errors.is_empty());

    // Valid interpolations (nested braces, triple strings, escapes, comments) and `\$`.
    for ok in [
        "\"${1 + 2}\"",
        "\"${ { a = 1; a } }\"",
        "\"${ /* /* } */ */ 1 }\"",
        "\"${\"nested ${ { a = 1; a } }\"}\"",
        "\"${\"esc \\\"quote\\\"\"}\"",
        "\"\"\"${ \"\"\"inner\"\"\" }\"\"\"",
        "\"\"\"${ // line comment\n 1 }\"\"\"",
        "\"\\${1 +}\"",
        "\"\\\\${1 + 2}\"",
        "\"\"\"\"\"\"",
        "\"\"\"\n  a ${1 + 2}\n  b\n  \"\"\"",
    ] {
        let (_, _, errs) = parse_expr(FileId(0), ok, &mut interner);
        assert!(errs.is_empty(), "expected valid `{ok}`, got {errs:?}");
    }

    // Deep nested interpolation hits `NestingTooDeep` without stack overflow.
    let deep_interp = format!("{}1{}", "\"${".repeat(450), "}\"".repeat(450));
    let (_, _, errs) = parse_expr(FileId(0), &deep_interp, &mut interner);
    assert!(
        errs.iter()
            .any(|e| matches!(e, SyntaxError::NestingTooDeep { .. })),
        "expected NestingTooDeep for deep interpolation, got {errs:?}"
    );

    // Triple-quoted canonical dedent validation (`design/02-01 §6.2`).
    let under_indented = "\"\"\"\n  ok\nbad\n  \"\"\"";
    let err = lex(FileId(0), under_indented, &mut interner).expect_err("under-indented must fail");
    assert!(matches!(err, SyntaxError::InvalidStringIndent { .. }));
    assert_eq!(err.span().start.0, 9);
    assert_eq!(
        syntax_error_to_diag(&err).code,
        "E_LEX_INVALID_STRING_INDENT"
    );

    let mixed_ws = "\"\"\"\n  ok\n\tbad\n  \"\"\"";
    assert!(matches!(
        lex(FileId(0), mixed_ws, &mut interner),
        Err(SyntaxError::InvalidStringIndent { .. })
    ));

    // Blank lines, `\r\n`, hole-continuation lines, and verbatim triple strings are valid.
    for valid_triple in [
        "\"\"\"\n  ok\n \n\n  more\n  \"\"\"",
        "\"\"\"\r\n  ok\r\n  more\r\n  \"\"\"",
        "\"\"\"\n  hi ${\n1 + 2\n  }\n  \"\"\"",
        "\"\"\"inline\nverbatim\"\"\"",
        "\"\"\"\n  trailing\"\"\"",
    ] {
        assert!(
            lex(FileId(0), valid_triple, &mut interner).is_ok(),
            "valid triple string failed: `{valid_triple}`"
        );
    }
}

#[test]
fn balanced_stmt_and_col1_decl_recovery_preserve_subsequent_items() {
    let mut interner = Interner::new();

    // Missing `;` on `a = 1` must preserve BOTH `b = 2;` and `c = 3;`.
    let out = parse_module(FileId(0), "a = 1\nb = 2;\nc = 3;\n", &mut interner);
    assert_eq!(
        out.errors.len(),
        1,
        "expected 1 error, got {:?}",
        out.errors
    );
    assert_eq!(out.top_decls.len(), 3, "both b and c must survive recovery");
    for &d in &out.top_decls {
        assert!(matches!(out.arena.decl(d), Some(Decl::Bind { .. })));
    }

    // Col-1 malformed expression `+ + +` recovers cleanly at next col-1 decl `b = 2;`.
    let out_col1 = parse_module(FileId(0), "+ + +\nb = 2;\n", &mut interner);
    assert_eq!(out_col1.errors.len(), 1);
    assert_eq!(out_col1.top_decls.len(), 2);
    assert!(matches!(
        out_col1.arena.decl(out_col1.top_decls[1]),
        Some(Decl::Bind { .. })
    ));

    // `sync_to_stmt` skips balanced `{ inner = 1; inner }` in O(1), keeping `ok = 2;` inside `f()`.
    let stmt_src = "f() {\n  x = + { inner = 1; inner };\n  ok = 2;\n  ok\n}\n";
    let out_stmt = parse_module(FileId(0), stmt_src, &mut interner);
    assert_eq!(
        out_stmt.top_decls.len(),
        1,
        "f() must not be prematurely closed: {:?}",
        out_stmt.errors
    );
    let Some(Decl::Function { body, .. }) = out_stmt.arena.decl(out_stmt.top_decls[0]) else {
        unreachable!("expected Function decl");
    };
    let Some(Expr::Block { stmts, tail }) = out_stmt.arena.expr(*body) else {
        unreachable!("expected Block body");
    };
    assert_eq!(stmts.len(), 2);
    assert!(matches!(
        out_stmt.arena.stmt(stmts[1]),
        Some(Stmt::Bind { .. })
    ));
    assert!(tail.is_some());
}

#[test]
fn delimiter_repairs_relex_cleanly_and_control_chars_are_escaped() {
    let mut interner = Interner::new();

    // Triple string and nested block comments get exact self-lexing repairs.
    for (broken, expected_fixed) in [
        ("x = \"\"\"abc", "x = \"\"\"abc\"\"\""),
        ("x = \"\"\"abc\\\"", "x = \"\"\"abc\\\"\"\"\""),
        ("/* outer /* inner", "/* outer /* inner */ */"),
        ("/* a /* b /* c", "/* a /* b /* c */ */ */"),
    ] {
        let lexed = lex_recovering(FileId(0), broken, &mut interner);
        assert_eq!(lexed.errors.len(), 1);
        let diag = syntax_error_to_diag(&lexed.errors[0]);
        assert_eq!(diag.repairs.len(), 1);
        let fixed = diag.repairs[0].apply(broken).expect("apply repair");
        assert_eq!(fixed, expected_fixed);
        assert!(
            lex(FileId(1), &fixed, &mut interner).is_ok(),
            "repaired `{fixed}` failed to lex"
        );
    }

    // Ambiguous unterminated strings withhold repairs instead of emitting broken edits.
    for ambiguous in [
        "x = \"hello \\",
        "x = \"${ 1",
        "x = \"${ \"inner",
        "x = \"\"\"abc\"",
        "x = \"\"\"abc\"\"",
        "x = \"\"\"\"",
    ] {
        let lexed = lex_recovering(FileId(0), ambiguous, &mut interner);
        let diags = syntax_errors_to_diags(&lexed.errors);
        let unterminated = diags
            .iter()
            .find(|d| d.code == "E_LEX_UNTERMINATED_STRING")
            .expect("expected E_LEX_UNTERMINATED_STRING");
        assert!(
            unterminated.repairs.is_empty(),
            "expected no broken repair for `{ambiguous}`, got {:?}",
            unterminated.repairs
        );
    }

    // Nested block comments at any depth emit verified self-lexing repairs.
    for depth in [64usize, 65, 70, 1000] {
        let src = "/*".repeat(depth);
        let lexed = lex_recovering(FileId(0), &src, &mut interner);
        let diag = syntax_error_to_diag(&lexed.errors[0]);
        assert_eq!(diag.repairs.len(), 1);
        let fixed = diag.repairs[0].apply(&src).expect("apply comment repair");
        assert!(lex(FileId(1), &fixed, &mut interner).is_ok());
    }
    let zero_comment = SyntaxError::UnterminatedBlockComment {
        unclosed_depth: 0,
        span: zed_span::Span::synthetic(),
    };
    assert!(syntax_error_to_diag(&zero_comment).repairs.is_empty());

    // Control, invisible, and Unicode noncharacter scalars are escaped as `U+XXXX`.
    for (ch, expected_escape) in [
        ('\0', "U+0000"),
        ('\x1b', "U+001B"),
        ('\u{200B}', "U+200B"),
        ('\u{FDD0}', "U+FDD0"),
    ] {
        let src = format!("x = 1 {ch} 2;");
        let lexed = lex_recovering(FileId(0), &src, &mut interner);
        let diag = syntax_error_to_diag(&lexed.errors[0]);
        assert!(diag.headline.contains(expected_escape));
        assert!(!diag.headline.contains(ch));
        assert!(diag.labels[0].message.contains(expected_escape));
        assert!(!diag.labels[0].message.contains(ch));
        assert!(diag.repairs[0].title.contains(expected_escape));
        assert!(!diag.repairs[0].title.contains(ch));
    }
}
