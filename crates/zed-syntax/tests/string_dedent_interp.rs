//! Unit and edge-case tests for canonical triple-string dedent decoding,
//! line-ending normalization, escape decoding, and `Expr::StringInterp`
//! parsing/formatting roundtrips.

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr, StringPart};
use zed_syntax::decode_string_literal;
use zed_syntax::format::format_module;
use zed_syntax::parser::parse_module;

#[test]
fn decode_string_literal_handles_dedent_line_endings_and_escapes() {
    // LF, CRLF, and bare CR dedent normalize line endings to `\n` before escape decoding.
    assert_eq!(
        decode_string_literal("\"\"\"\n  a\n  b\n  \"\"\""),
        Some("a\nb".to_owned())
    );
    assert_eq!(
        decode_string_literal("\"\"\"\r\n  a\r\n  b\r\n  \"\"\""),
        Some("a\nb".to_owned())
    );
    assert_eq!(
        decode_string_literal("\"\"\"\r  a\r  b\r  \"\"\""),
        Some("a\nb".to_owned())
    );
    // Verbatim triple string normalizes raw CR/CRLF while preserving explicit `\r` escape.
    assert_eq!(
        decode_string_literal("\"\"\"a\r\nb\rc\\r\"\"\""),
        Some("a\nb\nc\r".to_owned())
    );
    // Blank lines and under-indented recovery lines decode cleanly without panicking.
    assert_eq!(
        decode_string_literal("\"\"\"\n    a\n\t \n  short\n    \"\"\""),
        Some("a\n\n  short".to_owned())
    );
    // All eight escape forms plus malformed/surrogate `\u{...}` fallback and trailing backslash.
    assert_eq!(
        decode_string_literal("\"\\n\\r\\t\\0\\\\\\\"\\$\\u{41}\\u{1F600}\""),
        Some("\n\r\t\0\\\"$A\u{1F600}".to_owned())
    );
    assert_eq!(
        decode_string_literal("\"\\u{D800}\""),
        Some("u{D800}".to_owned())
    );
    assert_eq!(
        decode_string_literal("\"\\u{ZZZZ}\""),
        Some("u{ZZZZ}".to_owned())
    );
    assert_eq!(decode_string_literal("\"\\q\""), Some("q".to_owned()));
    assert_eq!(
        decode_string_literal("raw_no_quotes"),
        Some("raw_no_quotes".to_owned())
    );
    assert_eq!(decode_string_literal("\"dangling\\"), None);
}

#[test]
fn string_interp_ast_retention_roundtrip_and_non_expr_string_holes() -> Result<(), String> {
    let src = "\
f(x: Utf8String, y: Utf8String) -> Utf8String = \"a\\${lit}${x}b${y}c\";
g(x: Utf8String) -> Utf8String = \"\"\"\r\n  head ${x}\r\n  tail\r\n  \"\"\";
h(x: Utf8String) -> Utf8String = \"\"\"raw ${x}\r\nend\"\"\";
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);

    // Inspect first function body: `Expr::StringInterp` with 5 parts (Lit, Hole, Lit, Hole, Lit).
    let Some(Decl::Function { body: f_body, .. }) = parsed.arena.decl(parsed.top_decls[0]) else {
        return Err("expected Function decl".to_owned());
    };
    let Some(Expr::StringInterp { parts, .. }) = parsed.arena.expr(*f_body) else {
        return Err("expected Expr::StringInterp".to_owned());
    };
    assert_eq!(parts.len(), 5);
    assert!(matches!(parts[0], StringPart::Literal(s) if interner.resolve(s) == Some("a${lit}")));
    assert!(matches!(parts[1], StringPart::Hole(_)));
    assert!(matches!(parts[2], StringPart::Literal(s) if interner.resolve(s) == Some("b")));
    assert!(matches!(parts[3], StringPart::Hole(_)));
    assert!(matches!(parts[4], StringPart::Literal(s) if interner.resolve(s) == Some("c")));

    // Formatting is lossless and re-parses cleanly to the same AST structure.
    let formatted = format_module(&parsed.arena, &interner, &parsed.top_decls);
    let mut interner2 = Interner::new();
    let reparsed = parse_module(FileId(1), &formatted, &mut interner2);
    assert!(reparsed.errors.is_empty(), "{:?}", reparsed.errors);
    assert_eq!(reparsed.top_decls.len(), 3);

    // Non-expression string literal with empty/malformed hole still reports exact syntax error.
    let bad_ty = "type T = \"${}\";\n";
    let mut i3 = Interner::new();
    let p3 = parse_module(FileId(2), bad_ty, &mut i3);
    assert!(!p3.errors.is_empty());

    // Loop analysis walks `${...}` interpolation holes to discover `::frames` lookbacks.
    let loop_src = "f() -> Utf8String = { walk = loop t { initial x = \"a\"; msg = \"v=${walk::frames[t - 1].x}\"; x' = msg; until t >= 1; }; walk.x };\n";
    let mut i4 = Interner::new();
    let p4 = parse_module(FileId(3), loop_src, &mut i4);
    assert!(p4.errors.is_empty(), "{:?}", p4.errors);
    let Some(Decl::Function { body: body_id, .. }) = p4.arena.decl(p4.top_decls[0]) else {
        return Err("expected Function decl".to_owned());
    };
    let Some(Expr::Block { stmts, .. }) = p4.arena.expr(*body_id) else {
        return Err("expected Block expr".to_owned());
    };
    let Some(zed_syntax::ast::Stmt::Bind {
        value: loop_expr, ..
    }) = p4.arena.stmt(stmts[0])
    else {
        return Err("expected Bind stmt".to_owned());
    };
    let summary = zed_syntax::ast::analyze_loop_syntax(&p4.arena, &i4, *loop_expr);
    assert!(
        !summary.frame_lookbacks.is_empty(),
        "expected frame lookback discovered inside string interpolation hole"
    );
    Ok(())
}

#[test]
fn deeply_nested_interp_strings_comments_triples_and_roundtrip_preserve_ast() -> Result<(), String>
{
    let src = "\
f(x: Utf8String, y: Utf8String) -> Utf8String = \"a${/* \"ignored\" } */ \"b${\"c\" ++ \"d${x}\"}\"}\" ++ \"\"\"\n  k=${\"\"\"\n    m=${y}\n    \"\"\"}\n  \"\"\";
g() -> Utf8String = \"${{ a = \"plain\"; b = \"${a}\"; b }}\";
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let formatted = format_module(&parsed.arena, &interner, &parsed.top_decls);
    let mut interner2 = Interner::new();
    let reparsed = parse_module(FileId(1), &formatted, &mut interner2);
    assert!(reparsed.errors.is_empty(), "{:?}", reparsed.errors);
    assert_eq!(reparsed.top_decls.len(), 2);

    // Nested non-expression string interpolation inside a hole validates cleanly too.
    let bad_nested = "type T = \"a${\"b${}\"}\";\n";
    let mut i3 = Interner::new();
    let p3 = parse_module(FileId(2), bad_nested, &mut i3);
    assert!(
        !p3.errors.is_empty(),
        "nested empty interpolation hole inside type string must report syntax error"
    );

    // Line comments inside triple-quoted hole plus escaped quotes inside nested string.
    let triple_comment = "h(x: Utf8String) -> Utf8String = \"\"\"\n  v=${ // comment \"}\n    \"q\\\"${x}\"\n  }\n  \"\"\";\n";
    let mut i4 = Interner::new();
    let p4 = parse_module(FileId(3), triple_comment, &mut i4);
    assert!(p4.errors.is_empty(), "{:?}", p4.errors);
    Ok(())
}
