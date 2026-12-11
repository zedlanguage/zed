//! Comprehensive syntax, AST, diagnostic-repair, and canonical-formatter
//! round-trip tests for single-binding no-semicolon blocks (`{ a = 1 }`,
//! `{ local a = 1 }`, `{ a: int = 1 }`, `{ a, b = p }`), multi-binding record
//! blocks (`{ a = 1; b = 2; }`), `local`-masked blocks, and zero Display
//! ambiguity (`design/02-02 §2.3, §3.1`, `design/03-02 §2.1`).

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{BindTarget, DisplayExpr, Expr, Stmt, SyntaxMode};
use zed_syntax::diag::syntax_errors_to_diags;
use zed_syntax::format::{format_expr, format_module};
use zed_syntax::parser::{parse_expr, parse_expr_with_mode, parse_module};
use zed_syntax::token::SyntaxError;

fn assert_single_bind_block_with_mode(
    src: &str,
    mode: SyntaxMode,
    expect_local: bool,
    expect_targets: &[Option<&str>],
    expect_typed: bool,
) {
    let mut interner = Interner::new();
    let (arena, root, errs) = parse_expr_with_mode(FileId(0), src, &mut interner, mode);
    assert!(errs.is_empty(), "`{src}` failed to parse: {errs:?}");
    assert!(
        matches!(arena.expr(root), Some(Expr::Block { .. })),
        "`{src}` should parse as Expr::Block, got {:?}",
        arena.expr(root)
    );
    if let Some(Expr::Block { stmts, tail }) = arena.expr(root) {
        assert!(
            tail.is_none(),
            "`{src}` must have tail: None, got {:?}",
            tail
        );
        assert_eq!(stmts.len(), 1, "`{src}` must have 1 stmt");
        assert!(
            matches!(arena.stmt(stmts[0]), Some(Stmt::Bind { .. })),
            "`{src}` stmt 0 must be Stmt::Bind, got {:?}",
            arena.stmt(stmts[0])
        );
        if let Some(Stmt::Bind {
            local, targets, ty, ..
        }) = arena.stmt(stmts[0])
        {
            assert_eq!(*local, expect_local, "`{src}` local flag mismatch");
            assert_eq!(ty.is_some(), expect_typed, "`{src}` typed flag mismatch");
            let got_targets: Vec<Option<&str>> = targets
                .iter()
                .map(|t| match *t {
                    BindTarget::Name(sym) => interner.resolve(sym),
                    BindTarget::Wild => None,
                })
                .collect();
            assert_eq!(got_targets, expect_targets, "`{src}` targets mismatch");
        }
    }
}

fn assert_single_bind_block(
    src: &str,
    expect_local: bool,
    expect_targets: &[Option<&str>],
    expect_typed: bool,
) {
    assert_single_bind_block_with_mode(
        src,
        SyntaxMode::DotAssign,
        expect_local,
        expect_targets,
        expect_typed,
    );
}

#[test]
fn single_binding_blocks_parse_in_expression_and_all_body_positions() {
    assert_single_bind_block("{ .a = 1 }", false, &[Some("a")], false);
    assert_single_bind_block("{ .a = 1; }", false, &[Some("a")], false);
    assert_single_bind_block("{ a = 1 }", true, &[Some("a")], false);
    assert_single_bind_block("{ a = 1; }", true, &[Some("a")], false);
    assert_single_bind_block("{ .a: int = 1 }", false, &[Some("a")], true);
    assert_single_bind_block("{ a: int = 1 }", true, &[Some("a")], true);
    assert_single_bind_block("{ .a: int -> int = x -> x }", false, &[Some("a")], true);
    assert_single_bind_block("{ .r: { x: int } = { x: 1 } }", false, &[Some("r")], true);
    assert_single_bind_block("{ .a, .b = p }", false, &[Some("a"), Some("b")], false);
    assert_single_bind_block("{ a, b = p }", true, &[Some("a"), Some("b")], false);
    assert_single_bind_block("{ _ = f() }", true, &[None], false);
    assert_single_bind_block("{ .a = { .b = 1 } }", false, &[Some("a")], false);
    assert_single_bind_block("{ a = { b = 1 } }", true, &[Some("a")], false);
    assert_single_bind_block("{ .a = x -> x }", false, &[Some("a")], false);
    // Explicit legacy-mode compatibility checks retain coverage of legacy `local` block syntax.
    assert_single_bind_block_with_mode(
        "{ local a = 1 }",
        SyntaxMode::Legacy,
        true,
        &[Some("a")],
        false,
    );
    assert_single_bind_block_with_mode("{ a = 1 }", SyntaxMode::Legacy, false, &[Some("a")], false);

    let mut interner = Interner::new();
    for expr_src in [
        "{ .a = 1; .b = 2; }",
        "{ tmp = 1; .a = tmp; .b = tmp + 1; }",
        "{ tmp = 1; tmp + 2 }",
        "{ .a = 1 }.a",
        "{ .a = 1 } with { a = 2 }",
        "{ .a = 1 } else #err -> { .a = 0 }",
        "if (c) { .a = 1 } else { .a = 2 }",
        "if c { .a = 1 } else { .a = 2 }",
        "if (c) { a = 1 } else { a = 2 }",
        "if (c) { .a = 1; .b = 2; } else { .a = 2; .b = 10; }",
        "if (c1) { if (c2) { .a = 1 } else { .a = 2 } } else if (c3) { .a = 3 } else { .a = 4 }",
        "if (c) { .a = x -> x } else { .a = y -> y }",
        "match x { 0 -> { .a = 1 }, 1 -> { a = 2 }, _ -> { .a = 3; .b = 4; } }",
        "loop { .a = 1 }",
        "loop t { a = t }",
        "for x in xs { .a = x }",
        "for x in xs { tmp = x; .a = tmp; }",
        "x -> { .a = x }",
        "x -> { a = x }",
        "x -> { .a = x; .b = x + 1; }",
        "e else #err -> { .a = 0 }",
        "if ({ .a = 1 }.a == 1) { .b = 2 } else { .b = 3 }",
        r#""v=${ { .a = 1 } }""#,
    ] {
        let (_, _, errs) = parse_expr(FileId(0), expr_src, &mut interner);
        assert!(errs.is_empty(), "expr `{expr_src}` failed: {errs:?}");
    }

    let module_src = r#"
x = { .a = 1 };
y = { a = 1 };
z = { .a = 1; .b = 2; };
w = if (c) { .a = 1; .b = 2; } else { .a = 2; .b = 10; };
f() { .a = 1 }
g() { a = 1 }
h() = { .a = 1 };
Point.m { .a = this.x }
"#;
    let parsed = parse_module(FileId(0), module_src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "module failed: {:?}",
        parsed.errors
    );
    assert_eq!(parsed.top_decls.len(), 8);
}

#[test]
fn zero_display_ambiguity_with_single_binding_blocks() {
    let mut interner = Interner::new();

    for set_src in [
        "{ a == 1 }",
        "{ a != 1 }",
        "{ a <= 1 }",
        "{ a >= 1 }",
        "{ a }",
    ] {
        let (arena, root, errs) = parse_expr(FileId(0), set_src, &mut interner);
        assert!(errs.is_empty(), "set `{set_src}` failed: {errs:?}");
        assert!(
            matches!(arena.expr(root), Some(Expr::Display(DisplayExpr::Set(items))) if items.len() == 1),
            "`{set_src}` must remain singleton DisplayExpr::Set, got {:?}",
            arena.expr(root)
        );
    }

    for rec_src in [
        "{ a: 1 }",
        "{ a: 1, b: }",
        "{ a: { b = 1 } }",
        "{ f: x -> { a = 1 } }",
    ] {
        let (arena, root, errs) = parse_expr(FileId(0), rec_src, &mut interner);
        assert!(errs.is_empty(), "record `{rec_src}` failed: {errs:?}");
        assert!(
            matches!(arena.expr(root), Some(Expr::Record(_))),
            "`{rec_src}` must remain Expr::Record, got {:?}",
            arena.expr(root)
        );
    }

    for map_src in ["{ a -> 1 }", "{ { a = 1 } -> 2 }", "{ x -> { a = 1 } }"] {
        let (arena, root, errs) = parse_expr(FileId(0), map_src, &mut interner);
        assert!(errs.is_empty(), "map `{map_src}` failed: {errs:?}");
        assert!(
            matches!(arena.expr(root), Some(Expr::Display(DisplayExpr::Map(es))) if es.len() == 1),
            "`{map_src}` must remain DisplayExpr::Map, got {:?}",
            arena.expr(root)
        );
    }

    let (a_empty, r_empty, e_empty) = parse_expr(FileId(0), "{}", &mut interner);
    assert!(e_empty.is_empty());
    assert!(matches!(
        a_empty.expr(r_empty),
        Some(Expr::Display(DisplayExpr::Empty))
    ));

    // Bare ungrouped lambda in body position returning a single-binding block still reports DisplayInBody.
    let (_, _, lam_errs) = parse_expr(
        FileId(0),
        "if c { x -> { a = 1 } } else { 0 }",
        &mut interner,
    );
    assert!(lam_errs.iter().any(|e| matches!(
        e,
        SyntaxError::DisplayInBody {
            lambda_span: Some(_),
            ..
        }
    )));
}

#[test]
fn multi_statement_missing_semicolon_and_head_negative_controls() {
    let mut interner = Interner::new();

    // Two or more statements MUST terminate every statement with `;` (`design/02-02 §2.3`).
    for bad_multi in [
        "{ .a = 1; .b = 2 }",
        "{ a = 1; .b = 2 }",
        "{ .a = 1; b = 2 }",
        "{ .a = 1; .b: int = 2 }",
        "{ .a = 1; .b, .c = p }",
        "{ f(); .a = 1 }",
        "{ struct S { x: int } .a = 1 }",
        "{ .a = 1 .b = 2 }",
        "{ .a = 1, .b = 2 }",
        "if (c) { .a = 1; .b = 2 } else { .a = 2; .b = 10; }",
    ] {
        let (_, _, errs) = parse_expr(FileId(0), bad_multi, &mut interner);
        assert!(
            errs.iter()
                .any(|e| matches!(e, SyntaxError::UnexpectedToken { expected: ";", .. })),
            "expected missing `;` diagnostic for `{bad_multi}`, got {errs:?}"
        );
    }

    // Verified repair for `{ a = 1; b = 2 }` inserts `;` and reparses cleanly!
    let bad = "{ a = 1; b = 2 }";
    let (_, _, errs) = parse_expr(FileId(0), bad, &mut interner);
    let diags = syntax_errors_to_diags(&errs);
    assert_eq!(diags[0].code, "E_SYN_UNEXPECTED_TOKEN");
    assert!(!diags[0].repairs.is_empty());
    let fixed = diags[0].repairs[0]
        .apply(bad)
        .expect("apply missing-semi repair");
    let (_, _, re_errs) = parse_expr(FileId(0), &fixed, &mut interner);
    assert!(re_errs.is_empty(), "repaired `{fixed}` failed: {re_errs:?}");

    // Single-binding blocks in `HEAD` position emit `E_SYN_BLOCK_IN_HEAD` with verified `(...)` repair.
    for bad_head in [
        "if { .a = 1 } { 2 } else { 3 }",
        "if { a = 1 } { 2 } else { 3 }",
    ] {
        let (_, _, h_errs) = parse_expr(FileId(0), bad_head, &mut interner);
        assert!(
            h_errs
                .iter()
                .any(|e| matches!(e, SyntaxError::BlockInHead { .. })),
            "expected BlockInHead for `{bad_head}`, got {h_errs:?}"
        );
        let h_diags = syntax_errors_to_diags(&h_errs);
        assert_eq!(h_diags[0].code, "E_SYN_BLOCK_IN_HEAD");
        let h_fixed = h_diags[0].repairs[0]
            .apply(bad_head)
            .expect("apply BlockInHead repair");
        let (_, _, h_re_errs) = parse_expr(FileId(0), &h_fixed, &mut interner);
        assert!(
            h_re_errs.is_empty(),
            "repaired `{h_fixed}` failed: {h_re_errs:?}"
        );
    }

    // Non-value-binding single statements still require `;`, as do top-level bindings.
    for bad_stmt in [
        "{ return 1 }",
        "{ break }",
        "{ p <- 1 }",
        "{ initial a = 0 }",
        "{ a[i] = 1 }",
        "{ while c }",
        "{ until c }",
    ] {
        let (_, _, s_errs) = parse_expr(FileId(0), bad_stmt, &mut interner);
        assert!(
            !s_errs.is_empty(),
            "expected missing `;` error on non-binding `{bad_stmt}`"
        );
    }
    let top_no_semi = parse_module(FileId(0), "a = 1", &mut interner);
    assert!(
        top_no_semi
            .errors
            .iter()
            .any(|e| matches!(e, SyntaxError::UnexpectedToken { expected: ";", .. })),
        "top-level `a = 1` must still require `;`, got {:?}",
        top_no_semi.errors
    );

    // Mixed exposed bindings + bare tail parses at syntax layer (semantic check belongs to `zed-check`).
    let (arena, root, mix_errs) = parse_expr(FileId(0), "{ a = 1; b = 2; c }", &mut interner);
    assert!(
        mix_errs.is_empty(),
        "syntax layer accepts mixed block: {mix_errs:?}"
    );
    assert!(matches!(
        arena.expr(root),
        Some(Expr::Block { stmts, tail: Some(_) }) if stmts.len() == 2
    ));
}

#[test]
fn canonical_formatter_is_idempotent_and_unifies_single_binding_blocks() {
    let mut interner = Interner::new();

    // `{ a = 1 }` and `{ a = 1; }` canonicalize to the exact same formatted output.
    let (a_bare, r_bare, e_bare) = parse_expr(FileId(0), "{ a = 1 }", &mut interner);
    let (a_semi, r_semi, e_semi) = parse_expr(FileId(0), "{ a = 1; }", &mut interner);
    assert!(e_bare.is_empty() && e_semi.is_empty());
    let f_bare = format_expr(&a_bare, &interner, r_bare);
    let f_semi = format_expr(&a_semi, &interner, r_semi);
    assert_eq!(f_bare, f_semi);
    assert_eq!(f_bare, "{\n  a = 1;\n}");

    for src in [
        "{ .a = 1 }",
        "{ a = 1 }",
        "{ .a: int = 1 }",
        "{ .a, .b = p }",
        "{ _ = f() }",
        "{ .a = 1; .b = 2; }",
        "{ tmp = 1; tmp + 2 }",
        "{ tmp = 1; .a = tmp; .b = tmp + 1; }",
        "if (c) { .a = 1 } else { .a = 2 }",
        "if (c) { .a = 1; .b = 2; } else { .a = 2; .b = 10; }",
        "if ({ .a = 1 }) { .b = 2 } else { .b = 3 }",
        "if ({ .a = 1 }.a == 1) { .b = 2 } else { .b = 3 }",
        "match x { 0 -> { .a = 1 }, 1 -> { a = 2 }, _ -> { .a = 3; .b = 4; } }",
        "loop { .a = 1 }",
        "for x in xs { .a = x }",
        "x -> { .a = x }",
        "x -> ({ .a = x }.a)",
        "e else #err -> { .a = 0 }",
    ] {
        let (a1, r1, e1) = parse_expr(FileId(0), src, &mut interner);
        assert!(e1.is_empty(), "parse1 `{src}`: {e1:?}");
        let fmt1 = format_expr(&a1, &interner, r1);
        let (a2, r2, e2) = parse_expr(FileId(1), &fmt1, &mut interner);
        assert!(e2.is_empty(), "parse2 `{fmt1}` (from `{src}`): {e2:?}");
        let fmt2 = format_expr(&a2, &interner, r2);
        assert_eq!(fmt1, fmt2, "formatter not idempotent for `{src}`");
    }

    let mod_src = "\
x = { .a = 1 };
y = { a = 1 };
z = { .a = 1; .b = 2; };
w = if (c) { .a = 1; .b = 2; } else { .a = 2; .b = 10; };
f() { .a = 1 }
g() = { .a = 1 };
({ .a = 1 });
({ .a = 1 }.a);
";
    let p1 = parse_module(FileId(0), mod_src, &mut interner);
    assert!(p1.errors.is_empty(), "{:?}", p1.errors);
    let m1 = format_module(&p1.arena, &interner, &p1.top_decls);
    let p2 = parse_module(FileId(1), &m1, &mut interner);
    assert!(p2.errors.is_empty(), "reparse `{m1}`: {:?}", p2.errors);
    let m2 = format_module(&p2.arena, &interner, &p2.top_decls);
    assert_eq!(m1, m2, "module formatter not idempotent");
}
