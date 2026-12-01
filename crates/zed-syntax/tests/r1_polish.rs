//! Structured syntax diagnostics, verified source repairs, unclosed delimiter
//! secondary spans, and multi-error non-cascading recovery tests.

use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::Decl;
use zed_syntax::diag::{
    RepairApplyError, SyntaxEdit, SyntaxRepair, SyntaxSeverity, syntax_error_to_diag,
    syntax_errors_to_diags,
};
use zed_syntax::error::SyntaxError;
use zed_syntax::lexer::{lex, lex_recovering};
use zed_syntax::parser::parse_module;

#[test]
fn converts_every_syntax_error_to_structured_diag_with_verified_repairs() {
    let sp = Span::new(FileId(0), BytePos(0), BytePos(2));
    let open_sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let end_sp = Span::new(FileId(0), BytePos(4), BytePos(4));

    let all_errors = [
        SyntaxError::UnexpectedChar { ch: '$', span: sp },
        SyntaxError::ForbiddenBidiChar {
            ch: '\u{202E}',
            span: sp,
        },
        SyntaxError::ForbiddenBom { span: sp },
        SyntaxError::NonNfcSource { span: sp },
        SyntaxError::SourceTooLarge {
            len: 5_000_000_000,
            span: sp,
        },
        SyntaxError::NestingTooDeep {
            limit: 256,
            span: sp,
        },
        SyntaxError::NonAssociativeOp { op: "==", span: sp },
        SyntaxError::UnterminatedString {
            repair: Some("\"".to_owned()),
            span: sp,
        },
        SyntaxError::UnterminatedBlockComment {
            unclosed_depth: 1,
            span: sp,
        },
        SyntaxError::InvalidStringIndent {
            reason: "bad indent",
            span: sp,
        },
        SyntaxError::InvalidEscape {
            reason: "unknown escape sequence",
            span: sp,
        },
        SyntaxError::InvalidNumber {
            reason: "leading zeros",
            repair: Some("7".to_owned()),
            span: sp,
        },
        SyntaxError::InvalidNumber {
            reason: "bad underscores",
            repair: None,
            span: sp,
        },
        SyntaxError::InvalidInfix {
            reason: "bad infix",
            span: sp,
        },
        SyntaxError::InvalidAtom { span: sp },
        SyntaxError::UnclosedDelimiter {
            open: "{",
            close: "}",
            open_span: open_sp,
            span: end_sp,
        },
        SyntaxError::UnexpectedToken {
            expected: ";",
            found: "x".to_owned(),
            span: sp,
        },
        SyntaxError::UnexpectedToken {
            expected: "->",
            found: "x".to_owned(),
            span: sp,
        },
        SyntaxError::UnexpectedToken {
            expected: "expression",
            found: ";".to_owned(),
            span: sp,
        },
    ];

    for err in &all_errors {
        let diag = syntax_error_to_diag(err);
        assert_eq!(diag.severity, SyntaxSeverity::Error);
        assert!(!diag.code.is_empty());
        assert!(!diag.headline.is_empty());
        assert!(diag.labels.iter().any(|l| l.primary));
    }

    // UnclosedDelimiter carries BOTH primary (missing closer) and secondary (opening delimiter) spans.
    let unclosed_diag = syntax_error_to_diag(&all_errors[15]);
    assert_eq!(unclosed_diag.code, "E_SYN_UNCLOSED_DELIMITER");
    assert_eq!(unclosed_diag.labels.len(), 2);
    assert!(unclosed_diag.labels[0].primary);
    assert!(!unclosed_diag.labels[1].primary);
    assert_eq!(unclosed_diag.labels[1].span, open_sp);
    assert_eq!(unclosed_diag.repairs.len(), 1);

    // Deterministic sorting and deduplication.
    let doubled = vec![
        all_errors[7].clone(),
        all_errors[0].clone(),
        all_errors[7].clone(),
    ];
    let diags = syntax_errors_to_diags(&doubled);
    assert_eq!(diags.len(), 2);
    assert_eq!(diags[0].code, "E_LEX_UNEXPECTED_CHAR");
    assert_eq!(diags[1].code, "E_LEX_UNTERMINATED_STRING");
}

#[test]
fn verified_repairs_apply_cleanly_to_source_and_produce_valid_zed() {
    let mut interner = Interner::new();
    let repairable_lex_cases = [
        ("x = 07f64;", "x = 7.0f64;"),
        ("x = 42f32;", "x = 42.0f32;"),
        ("x = 1; // \u{202E}hi\n", "x = 1; // hi\n"),
        ("x = $ 1;", "x =  1;"),
        ("x = \"abc", "x = \"abc\""),
        ("/* open", "/* open */"),
    ];
    for (broken, expected_fixed) in repairable_lex_cases {
        let lexed = lex_recovering(FileId(0), broken, &mut interner);
        assert!(
            !lexed.errors.is_empty(),
            "expected lex error for `{broken}`"
        );
        let diag = syntax_error_to_diag(&lexed.errors[0]);
        assert!(!diag.repairs.is_empty(), "expected repair for `{broken}`");
        let repaired = diag.repairs[0].apply(broken).unwrap();
        assert_eq!(repaired, expected_fixed);
        assert!(
            lex(FileId(1), &repaired, &mut interner).is_ok(),
            "repaired source `{repaired}` failed to lex"
        );
    }

    // Parser unclosed delimiter repair inserts missing `)` / `]` / `}` cleanly.
    for (broken, expected_close) in [
        ("f(x: int) = (x + 1;", ")"),
        ("f() = [1, 2;", "]"),
        ("struct S { x: int", "}"),
        ("f() { x = 1;", "}"),
    ] {
        let out = parse_module(FileId(0), broken, &mut interner);
        let diags = syntax_errors_to_diags(&out.errors);
        let unclosed = diags
            .iter()
            .find(|d| d.code == "E_SYN_UNCLOSED_DELIMITER")
            .unwrap();
        assert_eq!(unclosed.labels.len(), 2);
        assert!(!unclosed.labels[1].primary);
        assert_eq!(unclosed.repairs[0].edits[0].replacement, expected_close);
        let repaired = unclosed.repairs[0].apply(broken).unwrap();
        let out2 = parse_module(FileId(1), &repaired, &mut interner);
        assert!(
            out2.errors.is_empty(),
            "repaired `{broken}` -> `{repaired}` still had errors: {:?}",
            out2.errors
        );
    }

    // Repair apply error guards: out-of-bounds, inverted span, invalid UTF-8 boundary, overlap.
    let inv = SyntaxRepair::single(
        "inv",
        Span {
            file: FileId(0),
            start: BytePos(4),
            end: BytePos(2),
        },
        "x",
    );
    assert!(matches!(
        inv.apply("hello"),
        Err(RepairApplyError::OutOfBounds { .. })
    ));

    let oob = SyntaxRepair::single("oob", Span::new(FileId(0), BytePos(0), BytePos(99)), "x");
    assert!(matches!(
        oob.apply("hello"),
        Err(RepairApplyError::OutOfBounds { .. })
    ));

    let mid_start =
        SyntaxRepair::single("utf8s", Span::new(FileId(0), BytePos(1), BytePos(2)), "a");
    assert!(matches!(
        mid_start.apply("é"),
        Err(RepairApplyError::InvalidUtf8Boundary { offset: 1 })
    ));

    let mid_end = SyntaxRepair::single("utf8e", Span::new(FileId(0), BytePos(0), BytePos(1)), "a");
    assert!(matches!(
        mid_end.apply("é"),
        Err(RepairApplyError::InvalidUtf8Boundary { offset: 1 })
    ));

    let overlap = SyntaxRepair {
        title: "overlap".to_owned(),
        edits: vec![
            SyntaxEdit {
                span: Span::new(FileId(0), BytePos(0), BytePos(3)),
                replacement: "a".to_owned(),
            },
            SyntaxEdit {
                span: Span::new(FileId(0), BytePos(2), BytePos(4)),
                replacement: "b".to_owned(),
            },
        ],
        safety: zed_syntax::diag::SyntaxRepairSafety::FormatOnly,
    };
    assert!(matches!(
        overlap.apply("hello"),
        Err(RepairApplyError::OverlappingEdits { offset: 2 })
    ));
}

#[test]
fn multi_error_non_cascading_recovery_returns_all_errors_in_one_pass() {
    let mut interner = Interner::new();
    let src = r#"
a = 07f64;
ok1(x: int) -> int = x + 1;
b = ~if~;
ok2 = 10;
struct { bad_struct }
ok3: int -> bool;
@checked
ok4(x: int) = x * 2;
c = (1 + 2;
ok5 = 20;
d = 1 + ;
ok6 = 30;
"#;
    let out = parse_module(FileId(0), src, &mut interner);
    let diags = syntax_errors_to_diags(&out.errors);
    assert!(
        diags.len() >= 5,
        "expected >= 5 independent diagnostics, got {}: {diags:?}",
        diags.len()
    );
    // No duplicate errors at identical primary spans (non-cascading).
    let mut primary_spans: Vec<Span> = diags.iter().map(|d| d.labels[0].span).collect();
    let before = primary_spans.len();
    primary_spans.sort();
    primary_spans.dedup();
    assert_eq!(primary_spans.len(), before);

    // All 6 valid declarations interleaved between errors recovered cleanly!
    let valid_count = out
        .top_decls
        .iter()
        .filter(|&&d| {
            matches!(
                out.arena.decl(d),
                Some(
                    Decl::Function { .. }
                        | Decl::Bind { .. }
                        | Decl::Signature { .. }
                        | Decl::Annotated { .. }
                )
            )
        })
        .count();
    assert!(
        valid_count >= 6,
        "expected at least 6 recovered valid declarations, got {valid_count}"
    );
}
