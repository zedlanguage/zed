//! Regression tests for frontend syntax, formatter round-trip, and recovery edge cases.

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::{
    SyntaxError, SyntaxMode, format_module_with_mode, format_source_canonical_with_mode,
    parse_module,
};

#[test]
fn canon_and_fmt_preserve_parens_on_then_else_block_and_open_if_arms() {
    let cases = [
        "f(a: bool) -> int = if a then ({ x = 1; x }) else 2;\n",
        "f(a: bool) -> int = if a then 1 else ({ x = 1; x });\n",
        "f(a: bool) -> int = if a then ({ x = 1; x } + 1) else 2;\n",
        "f(a: bool, b: bool) -> int = if a then (if b { 1 }) else 2;\n",
    ];
    for src in cases {
        let mut interner = Interner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "input should parse cleanly, got {:?} for:\n{src}",
            parsed.errors
        );

        let canon = format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign);
        assert!(
            canon.is_ok(),
            "canonical formatter must round-trip cleanly for:\n{src}\ngot: {canon:?}"
        );
        let formatted = canon.unwrap().formatted;
        let canon2 =
            format_source_canonical_with_mode(FileId(0), &formatted, SyntaxMode::DotAssign)
                .expect("canonical formatter must be idempotent");
        assert_eq!(canon2.formatted, formatted);

        let direct = format_module_with_mode(
            &parsed.arena,
            &interner,
            &parsed.top_decls,
            SyntaxMode::DotAssign,
        );
        let mut re_interner = Interner::new();
        let reparsed = parse_module(FileId(0), &direct, &mut re_interner);
        assert!(
            reparsed.errors.is_empty(),
            "direct Fmt output must reparse cleanly for:\n{src}\nformatted:\n{direct}\nerrors: {:?}",
            reparsed.errors
        );
    }
}

#[test]
fn missing_semi_before_dot_bind_ignores_dots_inside_comments() {
    let src = "f() -> { x: int } {\n    g() // see foo.bar\n    .x = 1;\n}\n";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let dot_err = parsed.errors.iter().find_map(|err| match err {
        SyntaxError::MissingSemiBeforeDotBind { dot_start, .. } => Some(*dot_start),
        _ => None,
    });
    let dot_start = dot_err.expect("expected MissingSemiBeforeDotBind diagnostic");
    let expected_dot = src.find(".x = 1").expect("dot bind in source");
    assert_eq!(
        dot_start.start.as_usize(),
        expected_dot,
        "dot_start must point at `.x = 1`, not inside the `// see foo.bar` comment"
    );
}
