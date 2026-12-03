//! Unit and edge-case tests for canonical triple-string dedent decoding,
//! line-ending normalization, escape decoding, and `Expr::StringInterp`
//! parsing/formatting roundtrips.

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, BindTarget, Decl, Expr, ExprId, Stmt, StringPart};
use zed_syntax::decode_string_literal;
use zed_syntax::format::{format_expr, format_module, format_type};
use zed_syntax::parser::{parse_expr, parse_module};

fn exprs_structurally_equal(
    a: &AstArena,
    ia: &Interner,
    e1: ExprId,
    b: &AstArena,
    ib: &Interner,
    e2: ExprId,
) -> Result<(), String> {
    let mut stack = vec![(e1, e2)];
    while let Some((x, y)) = stack.pop() {
        match (a.expr(x), b.expr(y)) {
            (Some(Expr::Name(s1)), Some(Expr::Name(s2)))
            | (Some(Expr::Int(s1)), Some(Expr::Int(s2)))
            | (Some(Expr::String(s1)), Some(Expr::String(s2))) => {
                if ia.resolve(*s1) != ib.resolve(*s2) {
                    return Err(format!(
                        "leaf mismatch: {:?} vs {:?}",
                        ia.resolve(*s1),
                        ib.resolve(*s2)
                    ));
                }
            }
            (
                Some(Expr::Binary {
                    op: o1,
                    lhs: l1,
                    rhs: r1,
                }),
                Some(Expr::Binary {
                    op: o2,
                    lhs: l2,
                    rhs: r2,
                }),
            ) => {
                if o1 != o2 {
                    return Err(format!("binary op mismatch: {o1:?} vs {o2:?}"));
                }
                stack.push((*l1, *l2));
                stack.push((*r1, *r2));
            }
            (
                Some(Expr::Block {
                    stmts: s1,
                    tail: t1,
                }),
                Some(Expr::Block {
                    stmts: s2,
                    tail: t2,
                }),
            ) => {
                if s1.len() != s2.len() {
                    return Err(format!("stmt count mismatch: {} vs {}", s1.len(), s2.len()));
                }
                for (&a_s, &b_s) in s1.iter().zip(s2.iter()) {
                    match (a.stmt(a_s), b.stmt(b_s)) {
                        (
                            Some(Stmt::Bind {
                                local: loc1,
                                targets: tg1,
                                ty: ty1,
                                value: v1,
                            }),
                            Some(Stmt::Bind {
                                local: loc2,
                                targets: tg2,
                                ty: ty2,
                                value: v2,
                            }),
                        ) => {
                            if loc1 != loc2 || tg1.len() != tg2.len() {
                                return Err(format!(
                                    "bind header mismatch: local=({loc1},{loc2}) targets=({},{})",
                                    tg1.len(),
                                    tg2.len()
                                ));
                            }
                            for (t1, t2) in tg1.iter().zip(tg2.iter()) {
                                match (t1, t2) {
                                    (BindTarget::Name(n1), BindTarget::Name(n2))
                                        if ia.resolve(*n1) == ib.resolve(*n2) => {}
                                    (BindTarget::Wild, BindTarget::Wild) => {}
                                    _ => {
                                        return Err(format!(
                                            "bind target mismatch: {t1:?} vs {t2:?}"
                                        ));
                                    }
                                }
                            }
                            match (ty1, ty2) {
                                (None, None) => {}
                                (Some(a_ty), Some(b_ty))
                                    if format_type(a, ia, *a_ty) == format_type(b, ib, *b_ty) => {}
                                _ => {
                                    return Err(format!("bind type mismatch: {ty1:?} vs {ty2:?}"));
                                }
                            }
                            stack.push((*v1, *v2));
                        }
                        (l, r) => return Err(format!("stmt mismatch: {l:?} vs {r:?}")),
                    }
                }
                match (t1, t2) {
                    (Some(a_t), Some(b_t)) => stack.push((*a_t, *b_t)),
                    (None, None) => {}
                    _ => return Err("block tail presence mismatch".to_owned()),
                }
            }
            (
                Some(Expr::StringInterp { parts: p1, .. }),
                Some(Expr::StringInterp { parts: p2, .. }),
            ) => {
                if p1.len() != p2.len() {
                    return Err(format!(
                        "interp part count mismatch: {} vs {}",
                        p1.len(),
                        p2.len()
                    ));
                }
                for (a_p, b_p) in p1.iter().zip(p2.iter()) {
                    match (a_p, b_p) {
                        (StringPart::Literal(l1), StringPart::Literal(l2)) => {
                            if ia.resolve(*l1) != ib.resolve(*l2) {
                                return Err(format!(
                                    "literal mismatch: {:?} vs {:?}",
                                    ia.resolve(*l1),
                                    ib.resolve(*l2)
                                ));
                            }
                        }
                        (StringPart::Hole(h1), StringPart::Hole(h2)) => stack.push((*h1, *h2)),
                        (l, r) => return Err(format!("part mismatch: {l:?} vs {r:?}")),
                    }
                }
            }
            (l, r) => return Err(format!("expr mismatch: {l:?} vs {r:?}")),
        }
    }
    Ok(())
}

fn assert_exprs_structurally_equal(
    a: &AstArena,
    ia: &Interner,
    e1: ExprId,
    b: &AstArena,
    ib: &Interner,
    e2: ExprId,
) {
    assert_eq!(exprs_structurally_equal(a, ia, e1, b, ib, e2), Ok(()));
}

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
    for (&d1, &d2) in parsed.top_decls.iter().zip(reparsed.top_decls.iter()) {
        if let (Some(Decl::Function { body: b1, .. }), Some(Decl::Function { body: b2, .. })) =
            (parsed.arena.decl(d1), reparsed.arena.decl(d2))
        {
            assert_exprs_structurally_equal(
                &parsed.arena,
                &interner,
                *b1,
                &reparsed.arena,
                &interner2,
                *b2,
            );
        }
    }

    // Subtree formatting (`format_expr`) on nested `Expr::StringInterp` preserves full text & AST
    // across single-quoted, deeply nested, escaped, and triple-quoted inner interpolations.
    let nested_src = "\"outer ${\"inner ${\"deep\\n\\r\\t\\0\\\\\\\"\\${lit}$${x}\"}\"}\"";
    let mut i_sub = Interner::new();
    let (a_sub, root_id, errs_sub) = parse_expr(FileId(4), nested_src, &mut i_sub);
    assert!(errs_sub.is_empty(), "{errs_sub:?}");
    let Some(Expr::StringInterp {
        parts: outer_parts, ..
    }) = a_sub.expr(root_id)
    else {
        return Err("expected outer StringInterp".to_owned());
    };
    let Some(StringPart::Hole(inner_id)) = outer_parts.get(1) else {
        return Err("expected inner hole".to_owned());
    };
    let inner_fmt = format_expr(&a_sub, &i_sub, *inner_id);
    assert!(
        !inner_fmt.is_empty() && inner_fmt.starts_with("\"\"\"inner ${\"\"\"deep"),
        "unexpected formatted inner subtree: {inner_fmt:?}"
    );
    let mut i_re = Interner::new();
    let (a_re, re_id, errs_re) = parse_expr(FileId(5), &inner_fmt, &mut i_re);
    assert!(errs_re.is_empty(), "{errs_re:?} for {inner_fmt:?}");
    assert_exprs_structurally_equal(&a_sub, &i_sub, *inner_id, &a_re, &i_re, re_id);

    // Simple nested subtree exact output check matching `"outer ${"inner ${x}"}"`.
    let mut i_simple = Interner::new();
    let (a_s, root_s, errs_s) = parse_expr(FileId(6), "\"outer ${\"inner ${x}\"}\"", &mut i_simple);
    assert!(errs_s.is_empty(), "{errs_s:?}");
    let Some(Expr::StringInterp { parts: sp, .. }) = a_s.expr(root_s) else {
        return Err("expected outer StringInterp".to_owned());
    };
    let Some(StringPart::Hole(inner_s)) = sp.get(1) else {
        return Err("expected inner hole".to_owned());
    };
    assert_eq!(
        format_expr(&a_s, &i_simple, *inner_s),
        "\"\"\"inner ${x}\"\"\""
    );

    // Nested `Expr::StringInterp` containing a multiline block hole must round-trip losslessly
    // via `format_expr` -> `parse_expr` with zero `UnterminatedString` errors.
    let multi_hole_src = "\"outer ${\"${{ a = \"x\"; a }}\"}\"";
    let mut i_mh = Interner::new();
    let (a_mh, root_mh, errs_mh) = parse_expr(FileId(7), multi_hole_src, &mut i_mh);
    assert!(errs_mh.is_empty(), "{errs_mh:?}");
    let Some(Expr::StringInterp { parts: mhp, .. }) = a_mh.expr(root_mh) else {
        return Err("expected outer multiline StringInterp".to_owned());
    };
    let Some(StringPart::Hole(inner_mh)) = mhp.get(1) else {
        return Err("expected inner multiline hole".to_owned());
    };
    let mh_fmt = format_expr(&a_mh, &i_mh, *inner_mh);
    assert!(
        mh_fmt.starts_with("\"\"\"") && mh_fmt.ends_with("\"\"\"") && mh_fmt.contains('\n'),
        "expected verbatim triple-quoted multiline interpolation, got {mh_fmt:?}"
    );
    let mut i_mh2 = Interner::new();
    let (a_mh2, re_mh, errs_mh2) = parse_expr(FileId(8), &mh_fmt, &mut i_mh2);
    assert!(errs_mh2.is_empty(), "{errs_mh2:?} for {mh_fmt:?}");
    assert_exprs_structurally_equal(&a_mh, &i_mh, *inner_mh, &a_mh2, &i_mh2, re_mh);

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

    // Subtree formatting of nested `Expr::StringInterp` containing bidi overrides,
    // combining/non-NFC code points, control chars, and astral scalars must escape
    // via `\u{...}` so re-lexing produces zero `ForbiddenBidiChar`/`NonNfcSource` errors.
    let tricky_src = "\"outer ${\"a\\u{202E}b\\u{2066}e\\u{0301}\\u{212B}\\u{1100}\\u{1161}\\u{0001}\\u{007F}\\u{0085}\\u{1F600}${x}\"}\"";
    let mut i_tr = Interner::new();
    let (a_tr, root_tr, errs_tr) = parse_expr(FileId(9), tricky_src, &mut i_tr);
    assert!(errs_tr.is_empty(), "{errs_tr:?}");
    let Some(Expr::StringInterp { parts: trp, .. }) = a_tr.expr(root_tr) else {
        return Err("expected outer tricky StringInterp".to_owned());
    };
    let Some(StringPart::Hole(inner_tr)) = trp.get(1) else {
        return Err("expected inner tricky hole".to_owned());
    };
    let tr_fmt = format_expr(&a_tr, &i_tr, *inner_tr);
    assert!(
        tr_fmt.is_ascii() && !tr_fmt.chars().any(char::is_control),
        "formatted nested interpolation must be printable ASCII: {tr_fmt:?}"
    );
    for esc in [
        "\\u{202E}",
        "\\u{0301}",
        "\\u{212B}",
        "\\u{0001}",
        "\\u{1F600}",
    ] {
        assert!(tr_fmt.contains(esc), "missing escape `{esc}` in {tr_fmt:?}");
    }
    let mut i_tr2 = Interner::new();
    let (a_tr2, re_tr, errs_tr2) = parse_expr(FileId(10), &tr_fmt, &mut i_tr2);
    assert!(errs_tr2.is_empty(), "{errs_tr2:?} for {tr_fmt:?}");
    assert_exprs_structurally_equal(&a_tr, &i_tr, *inner_tr, &a_tr2, &i_tr2, re_tr);

    // Negative control: `exprs_structurally_equal` must reject blocks differing only in binder name.
    let mut i_n1 = Interner::new();
    let (a_n1, e_n1, err_n1) = parse_expr(FileId(11), "{ a = \"plain\"; x }", &mut i_n1);
    let mut i_n2 = Interner::new();
    let (a_n2, e_n2, err_n2) = parse_expr(FileId(12), "{ b = \"plain\"; x }", &mut i_n2);
    assert!(err_n1.is_empty() && err_n2.is_empty());
    assert!(
        exprs_structurally_equal(&a_n1, &i_n1, e_n1, &a_n2, &i_n2, e_n2).is_err(),
        "structural equality helper must detect binding target name mismatch"
    );
    Ok(())
}
