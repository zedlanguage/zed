//! Unit, diagnostic-repair, and formatter round-trip tests for `Expr::Display`
//! and brace classification across head, expression, and body positions
//! (`design/02-02 §3.1`).

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{DisplayExpr, Expr};
use zed_syntax::diag::syntax_errors_to_diags;
use zed_syntax::format::{format_expr, format_module};
use zed_syntax::parser::{parse_expr, parse_module};
use zed_syntax::token::SyntaxError;

fn apply_repair(src: &str, repair: &zed_syntax::diag::SyntaxRepair) -> String {
    let mut edits = repair.edits.clone();
    edits.sort_by_key(|a| std::cmp::Reverse(a.span.start));
    let mut out = src.to_owned();
    for edit in edits {
        let s = edit.span.start.as_usize();
        let e = edit.span.end.as_usize();
        out.replace_range(s..e, &edit.replacement);
    }
    out
}

#[test]
fn parses_empty_set_map_record_and_block_expressions_distinctly() {
    let mut interner = Interner::new();

    let (a0, r0, e0) = parse_expr(FileId(0), "{}", &mut interner);
    assert!(e0.is_empty(), "{e0:?}");
    assert!(matches!(
        a0.expr(r0),
        Some(Expr::Display(DisplayExpr::Empty))
    ));

    let (a1, r1, e1) = parse_expr(FileId(0), "{ 1 }", &mut interner);
    assert!(e1.is_empty(), "{e1:?}");
    assert!(matches!(
        a1.expr(r1),
        Some(Expr::Display(DisplayExpr::Set(items))) if items.len() == 1
    ));

    let (a2, r2, e2) = parse_expr(FileId(0), "{ 1, 2, 3, }", &mut interner);
    assert!(e2.is_empty(), "{e2:?}");
    assert!(matches!(
        a2.expr(r2),
        Some(Expr::Display(DisplayExpr::Set(items))) if items.len() == 3
    ));

    let (a3, r3, e3) = parse_expr(FileId(0), r#"{ "a" -> 1, "b" -> 2, }"#, &mut interner);
    assert!(e3.is_empty(), "{e3:?}");
    assert!(matches!(
        a3.expr(r3),
        Some(Expr::Display(DisplayExpr::Map(entries))) if entries.len() == 2
    ));

    let (a4, r4, e4) = parse_expr(FileId(0), "{ x: 1, y: }", &mut interner);
    assert!(e4.is_empty(), "{e4:?}");
    assert!(matches!(a4.expr(r4), Some(Expr::Record(fs)) if fs.len() == 2));

    for block_src in [
        "{ x = 1; x }",
        "{ a, b = (1, 2); a + b }",
        "{ return 1; }",
        "{ p <- 1; 0 }",
        "{ local helper(v: int) -> int = v; helper(1) }",
        "{ @nonblocking f(); 0 }",
        "{ import dep; dep.x }",
        "{ struct S { v: int } S(v: 1) }",
        "{ type T = int; x: T = 1; x }",
    ] {
        let (arena, root, errs) = parse_expr(FileId(0), block_src, &mut interner);
        assert!(errs.is_empty(), "block `{block_src}` failed: {errs:?}");
        assert!(
            matches!(arena.expr(root), Some(Expr::Block { .. })),
            "`{block_src}` should parse as Expr::Block, got {:?}",
            arena.expr(root)
        );
    }
}

#[test]
fn head_position_accepts_displays_and_rejects_blocks_with_verified_repair() {
    let mut interner = Interner::new();

    for ok_src in [
        "if k in { 1, 2 } { 0 } else { 1 }",
        "if r == { x: 1 } { 0 } else { 1 }",
        "if m == {} { 0 } else { 1 }",
        "if { \"a\" -> 1 } == m { 0 } else { 1 }",
        "for x in { 1, 2 } { x }",
        "if ({ x = 1; x > 0 }) { 1 } else { 0 }",
    ] {
        let (_, _, errs) = parse_expr(FileId(0), ok_src, &mut interner);
        assert!(errs.is_empty(), "`{ok_src}` failed: {errs:?}");
    }

    let bad = "if { x = 1; x > 0 } { 1 } else { 0 }";
    let (_, _, errs) = parse_expr(FileId(0), bad, &mut interner);
    assert!(
        errs.iter()
            .any(|e| matches!(e, SyntaxError::BlockInHead { .. })),
        "expected BlockInHead, got {errs:?}"
    );
    let diags = syntax_errors_to_diags(&errs);
    assert_eq!(diags[0].code, "E_SYN_BLOCK_IN_HEAD");
    assert_eq!(diags[0].repairs.len(), 1);
    let fixed = apply_repair(bad, &diags[0].repairs[0]);
    assert_eq!(fixed, "if ({ x = 1; x > 0 }) { 1 } else { 0 }");
    let (_, _, re_errs) = parse_expr(FileId(0), &fixed, &mut interner);
    assert!(re_errs.is_empty(), "repaired `{fixed}` failed: {re_errs:?}");
}

#[test]
fn body_position_accepts_blocks_and_grouped_lambdas_and_repairs_displays_and_bare_lambdas() {
    let mut interner = Interner::new();

    for ok_body in [
        "if c { 1 } else { 2 }",
        "if c {} else {}",
        "if c { (x -> x + 1) } else { ((y: int) -> y) }",
        "if c { (x -> y -> x + y) } else { (z -> w -> z) }",
        "if c { (a, b) -> a + b; 0 } else { 1 }",
        "if c { a else #err -> 0 } else { 1 }",
        "if c { if d { 1 } else { 2 } } else { 3 }",
        "if c { match v { _ -> 1 } } else { 2 }",
        "x -> ({ a: 1 })",
        "x -> ({ 1, 2 })",
        "x -> ({ \"a\" -> 1 })",
        "x -> ({})",
        "match v { _ -> ({ 1, 2 }) }",
        "e else #a -> ({ \"k\" -> 1 })",
        "{ k -> v }",
    ] {
        let (_, _, errs) = parse_expr(FileId(0), ok_body, &mut interner);
        assert!(errs.is_empty(), "`{ok_body}` failed: {errs:?}");
    }

    // Bare ungrouped lambdas directly in body position MUST be rejected with
    // exact offending `{ ... }` span and verified `{ (x -> x) }` repair (`design/02-02 §3.1`).
    let bare_lambda_cases = [
        (
            "if c { x -> x } else { 0 }",
            "{ x -> x }",
            "if c { (x -> x) } else { 0 }",
        ),
        (
            "if c { (a, b) -> a + b } else { 0 }",
            "{ (a, b) -> a + b }",
            "if c { ((a, b) -> a + b) } else { 0 }",
        ),
        (
            "if c { (y: int) -> y } else { 0 }",
            "{ (y: int) -> y }",
            "if c { ((y: int) -> y) } else { 0 }",
        ),
        (
            "if c { x -> y -> x + y } else { 0 }",
            "{ x -> y -> x + y }",
            "if c { (x -> y -> x + y) } else { 0 }",
        ),
        (
            "e else #a -> { k -> v }",
            "{ k -> v }",
            "e else #a -> { (k -> v) }",
        ),
        (
            "match v { _ -> { x -> x } }",
            "{ x -> x }",
            "match v { _ -> { (x -> x) } }",
        ),
    ];
    for (bad, want_span_text, want_fixed) in bare_lambda_cases {
        let (_, _, errs) = parse_expr(FileId(0), bad, &mut interner);
        assert_eq!(errs.len(), 1, "expected 1 error on `{bad}`, got {errs:?}");
        assert!(
            matches!(
                errs[0],
                SyntaxError::DisplayInBody {
                    lambda_span: Some(_),
                    ..
                }
            ),
            "expected DisplayInBody(lambda_span: Some(_)) on `{bad}`, got {errs:?}"
        );
        let span = errs[0].span();
        assert_eq!(
            &bad[span.start.as_usize()..span.end.as_usize()],
            want_span_text,
            "exact span mismatch for `{bad}`"
        );
        let diags = syntax_errors_to_diags(&errs);
        assert_eq!(diags[0].code, "E_SYN_DISPLAY_IN_BODY", "for `{bad}`");
        assert_eq!(diags[0].repairs.len(), 1, "for `{bad}`");
        let fixed = apply_repair(bad, &diags[0].repairs[0]);
        assert_eq!(fixed, want_fixed, "repair mismatch for `{bad}`");
        let (_, _, re_errs) = parse_expr(FileId(0), &fixed, &mut interner);
        assert!(
            re_errs.is_empty(),
            "repaired `{fixed}` from `{bad}` failed: {re_errs:?}"
        );
    }

    let cases = [
        ("x -> { a: 1 }", "x -> ({ a: 1 })"),
        ("x -> { 1, 2 }", "x -> ({ 1, 2 })"),
        (r#"x -> { "a" -> 1 }"#, r#"x -> ({ "a" -> 1 })"#),
        ("x -> { a -> 1, b -> 2 }", "x -> ({ a -> 1, b -> 2 })"),
        ("match v { _ -> { 1, 2 } }", "match v { _ -> ({ 1, 2 }) }"),
        (
            r#"e else #a -> { "k" -> 1 }"#,
            r#"e else #a -> ({ "k" -> 1 })"#,
        ),
        ("if c { 1, 2 } else { 0 }", "if c { ({ 1, 2 }) } else { 0 }"),
        ("if c { a: 1 } else { 0 }", "if c { ({ a: 1 }) } else { 0 }"),
        (
            "if c { a -> 1, b -> 2 } else { 0 }",
            "if c { ({ a -> 1, b -> 2 }) } else { 0 }",
        ),
    ];
    for (bad, want_fixed) in cases {
        let (_, _, errs) = parse_expr(FileId(0), bad, &mut interner);
        assert!(
            errs.iter()
                .any(|e| matches!(e, SyntaxError::DisplayInBody { .. })),
            "expected DisplayInBody on `{bad}`, got {errs:?}"
        );
        let diags = syntax_errors_to_diags(&errs);
        assert_eq!(diags[0].code, "E_SYN_DISPLAY_IN_BODY", "for `{bad}`");
        assert_eq!(diags[0].repairs.len(), 1, "for `{bad}`");
        let fixed = apply_repair(bad, &diags[0].repairs[0]);
        assert_eq!(fixed, want_fixed, "repair mismatch for `{bad}`");
        let (_, _, re_errs) = parse_expr(FileId(0), &fixed, &mut interner);
        assert!(
            re_errs.is_empty(),
            "repaired `{fixed}` from `{bad}` failed: {re_errs:?}"
        );
    }
}

#[test]
fn mixed_display_entries_report_diagnostic_and_recover() {
    let mut interner = Interner::new();
    for bad in [r#"{ "a" -> 1, 2 }"#, r#"{ 1, "b" -> 2 }"#] {
        let (_, _, errs) = parse_expr(FileId(0), bad, &mut interner);
        assert!(
            errs.iter()
                .any(|e| matches!(e, SyntaxError::MixedDisplayEntries { .. })),
            "expected MixedDisplayEntries on `{bad}`, got {errs:?}"
        );
        let diags = syntax_errors_to_diags(&errs);
        assert_eq!(diags[0].code, "E_SYN_MIXED_DISPLAY");
    }
}

#[test]
fn formatter_round_trips_displays_and_body_parentheses_idempotently() {
    let mut interner = Interner::new();
    let exprs = [
        "{}",
        "{ 1 }",
        "{ 1, 2, 3 }",
        r#"{ "a" -> 1, "b" -> 2 }"#,
        "{ a: 1, b: }",
        "if k in { 1, 2 } { 0 } else { 1 }",
        "if r == { a: 1 } { 0 } else { 1 }",
        "if ({ x = 1; x }) { 0 } else { 1 }",
        "x -> ({ a: 1 })",
        "x -> ({ 1, 2 })",
        r#"x -> ({ "a" -> 1 })"#,
        "x -> ({})",
        "match v { _ -> ({ 1, 2 }), #none -> ({}) }",
        r#"e else #a -> ({ "k" -> 1 })"#,
    ];
    for src in exprs {
        let (a1, r1, e1) = parse_expr(FileId(0), src, &mut interner);
        assert!(e1.is_empty(), "parse1 `{src}`: {e1:?}");
        let fmt1 = format_expr(&a1, &interner, r1);
        let (a2, r2, e2) = parse_expr(FileId(0), &fmt1, &mut interner);
        assert!(e2.is_empty(), "parse2 `{fmt1}` (from `{src}`): {e2:?}");
        let fmt2 = format_expr(&a2, &interner, r2);
        assert_eq!(fmt1, fmt2, "formatter not idempotent for `{src}`");
    }

    let module_src = r#"
empty_m = {};
set_v = { 1, 2, 3 };
map_v = { "a" -> 1, "b" -> 2 };
mk_rec(x: int) -> { a: int } = { a: x };
lam_rec = x -> ({ a: x });
lam_set = x -> ({ x, x + 1 });
check_head(k: int) -> int = if k in { 1, 2 } { 10 } else { 20 };
"#;
    let p1 = parse_module(FileId(0), module_src, &mut interner);
    assert!(p1.errors.is_empty(), "{:?}", p1.errors);
    let m1 = format_module(&p1.arena, &interner, &p1.top_decls);
    let p2 = parse_module(FileId(0), &m1, &mut interner);
    assert!(p2.errors.is_empty(), "reparse `{m1}`: {:?}", p2.errors);
    let m2 = format_module(&p2.arena, &interner, &p2.top_decls);
    assert_eq!(m1, m2);
}

#[test]
fn deeply_nested_display_respects_depth_limit_and_recovers_unclosed_braces() {
    let mut interner = Interner::new();
    let depth = 450;
    let mut deep = String::with_capacity(depth * 2 + 4);
    for _ in 0..depth {
        deep.push('{');
    }
    deep.push('1');
    for _ in 0..depth {
        deep.push('}');
    }
    let (_, _, errs) = parse_expr(FileId(0), &deep, &mut interner);
    assert!(!errs.is_empty(), "expected nesting limit diagnostic");

    // Unclosed brace lookahead and malformed record/block recovery paths must not hang or panic.
    for broken in [
        "{ 1, 2",
        "{ a: 1",
        "{ a: (1 + 2",
        "{ (1 + 2",
        "{ a: 1, 2: 3, b: 4 }",
        "{ a: 1, b 2, c: 3 }",
        "if c { 1, 2",
        "if c { (a -> 1",
        "if c 1 else 2",
        "{ f(x: int -> int { x }",
        "{ Point.m(x: int -> int { x }",
        "{ f(x: (int) -> (int { x }",
        "{ f(x: (int) -> int",
        "{ f(x: (int = 1) -> int { x }",
    ] {
        let (_, _, b_errs) = parse_expr(FileId(0), broken, &mut interner);
        assert!(!b_errs.is_empty(), "expected error for `{broken}`");
    }
}

#[test]
fn nested_block_bodied_decls_vs_map_displays_with_brace_values() {
    let mut interner = Interner::new();

    // Block-bodied nested function & method decls without `local` parse as `Expr::Block`
    // in BOTH body position and expression position (0 errors).
    for body_fn in [
        "f() -> int { helper(x: int) -> int { x + 1 } helper(2) }",
        r#"f() -> int { helper(x: int) -> "ok" | "err" { "ok" } 0 }"#,
        "f() -> int { helper(x: int) -> { a: int } | #none { #none } 0 }",
        "f() -> int { helper(x: int) -> -1 | 0 { 0 } 0 }",
        "f() -> int { helper(x: int) -> !#err { 1 } 0 }",
        "f() -> int { helper(x: int) -> m.Pair(int, int)[0..=5] { 1 } 0 }",
    ] {
        let pm = parse_module(FileId(0), body_fn, &mut interner);
        assert!(pm.errors.is_empty(), "`{body_fn}` failed: {:?}", pm.errors);
    }

    for block_expr in [
        "{ helper(x: int) -> int { x + 1 } helper(2) }",
        "{ helper(positional x: int = (1 + 2), y: Map(int, int) = {}) -> int { x } helper(1, {}) }",
        "{ helper(x: int) { x + 1 } helper(2) }",
        "{ helper(x) -> { a: int } { ({ a: x }) } helper(1) }",
        "{ helper(x) -> { a: int } | #none { #none } helper(1) }",
        r#"{ helper(x: int) -> "ok" | "err" { "ok" } helper(1) }"#,
        "{ Point.norm() -> int { this.x } p.norm() }",
        "{ Point.norm() { this.x } p.norm() }",
        "{ Point.norm -> int { this.x } p.norm }",
        "{ Point.norm { this.x } p.norm }",
    ] {
        let (arena, root, errs) = parse_expr(FileId(0), block_expr, &mut interner);
        assert!(errs.is_empty(), "`{block_expr}` failed: {errs:?}");
        assert!(
            matches!(arena.expr(root), Some(Expr::Block { .. })),
            "`{block_expr}` should parse as Expr::Block, got {:?}",
            arena.expr(root)
        );
    }

    // Map displays whose keys look like calls/fields and values contain braces stay `DisplayExpr::Map`.
    for map_ok in [
        "{ f(1) -> { a: 1 } }",
        "{ f(x) -> { a: 1 } }",
        "{ p.m(1) -> { a: 1 } }",
        "{ p.x -> { a: 1 } }",
        "{ f(x) -> rec with { a = 1 } }",
        "{ p.x -> rec with { a = 1 } }",
        "{ f(x) -> a - { 1 }.len }",
        "{ f(x) -> -a + { 1 }.len }",
        "{ f(x) -> a div { 1 }.len }",
        "{ f(x) -> a mod { 1 }.len }",
        "{ f(x) -> !{ 1 }.is_empty }",
        "{ f(x) -> if c { 1 } else { 2 } }",
        "{ f(x) -> a + { 1 }.len }",
        "{ f(x, y) -> 1 }",
    ] {
        let (arena, root, errs) = parse_expr(FileId(0), map_ok, &mut interner);
        assert!(errs.is_empty(), "map `{map_ok}` failed: {errs:?}");
        assert!(
            matches!(arena.expr(root), Some(Expr::Display(DisplayExpr::Map(_)))),
            "`{map_ok}` must stay DisplayExpr::Map, got {:?}",
            arena.expr(root)
        );
    }

    // Even invalid struct-brace / unknown-operator syntax in map value stays classified as `DisplayExpr::Map`.
    for map_invalid in [
        "{ f(1) -> Foo { a: 1 } }",
        "{ f(x) -> not { 1 }.is_empty }",
        "{ f(x) -> a % { 1 }.len }",
    ] {
        let (arena, root, _) = parse_expr(FileId(0), map_invalid, &mut interner);
        assert!(
            matches!(arena.expr(root), Some(Expr::Display(DisplayExpr::Map(_)))),
            "`{map_invalid}` must stay DisplayExpr::Map, got {:?}",
            arena.expr(root)
        );
    }
}

#[test]
fn non_leading_for_in_body_blocks_and_paren_key_map_displays_in_body() {
    let mut interner = Interner::new();

    // Non-leading `for` subexpressions (including multi-gen `,`, `k -> v`, displays, and `if`/`match`/`for`
    // inside `for` heads) inside single-expression body blocks parse cleanly with 0 errors.
    for valid_mod in [
        "f(xs: [int], ys: [int]) -> [int] { xs ++ for x in xs, y in ys { x + y } }",
        "f(m: Map(int, int)) -> [int] { [0] ++ for k -> v in m { k + v } }",
        "f(xs: [int], ys: [int]) -> [int] { xs ++ for x in { 1, 2 }, y in ys { x + y } }",
        "f(xs: [int]) -> [int] { xs ++ for x in xs where x in { 1, 2 } { x } }",
        "f(xs: [int]) -> [int] { xs ++ for x in 0.. { x } }",
        "f(c: bool, xs: [int], ys: [int]) -> [int] { for x in if c { xs } else { ys }, y in ys { x + y } }",
        "f(c: bool, xs: [int], ys: [int]) -> [int] { for x in match c { true -> xs, false -> ys }, y in ys { x + y } }",
        "f(c: bool, xs: [int], ys: [int]) -> [int] { xs ++ for x in if c { xs } else { ys }, y in ys { x + y } }",
        "f(c: bool, xs: [int], ys: [int]) -> [int] { for x in if 1 in { 1, 2 } { xs } else { ys }, y in ys { x + y } }",
        "f(xs: [int], ys: [int]) -> [int] { for x in for z in xs { z }, y in ys { x + y } }",
    ] {
        let pm = parse_module(FileId(0), valid_mod, &mut interner);
        assert!(
            pm.errors.is_empty(),
            "`{valid_mod}` failed: {:?}",
            pm.errors
        );
    }

    // Tuple/parenthesized-key single-entry map displays and `for`-led displays in body position
    // MUST emit `E_SYN_DISPLAY_IN_BODY` with verified repairs that reparse cleanly.
    let repair_cases = [
        (
            r#"x -> { (1, 2) -> "pair" }"#,
            r#"x -> ({ (1, 2) -> "pair" })"#,
        ),
        (
            "if c { (a + 1) -> 2 } else { 0 }",
            "if c { ({ (a + 1) -> 2 }) } else { 0 }",
        ),
        (
            "if c { for x in xs { x }, 1 } else { 0 }",
            "if c { ({ for x in xs { x }, 1 }) } else { 0 }",
        ),
        (
            "if c { for x in if d { xs } else { ys } { x }, 1 } else { 0 }",
            "if c { ({ for x in if d { xs } else { ys } { x }, 1 }) } else { 0 }",
        ),
        (
            "if c { if d { 1 } else { 2 } -> 3 } else { 0 }",
            "if c { ({ if d { 1 } else { 2 } -> 3 }) } else { 0 }",
        ),
        (
            "x -> { a else #e -> 0 -> 1 }",
            "x -> ({ a else #e -> 0 -> 1 })",
        ),
        (
            "x -> { a else #e(v) -> 0 -> 1 }",
            "x -> ({ a else #e(v) -> 0 -> 1 })",
        ),
        (
            "x -> { a else _ -> (b) + 1 -> 2 }",
            "x -> ({ a else _ -> (b) + 1 -> 2 })",
        ),
        (
            "x -> { a else _ -> #default + 1 -> 2 }",
            "x -> ({ a else _ -> #default + 1 -> 2 })",
        ),
        (
            "x -> { a else _ -> 0 -> 1 }",
            "x -> ({ a else _ -> 0 -> 1 })",
        ),
        (
            "x -> { for y in xs where y is #_ { y }, 1 }",
            "x -> ({ for y in xs where y is #_ { y }, 1 })",
        ),
    ];
    for (bad, want) in repair_cases {
        let (_, _, errs) = parse_expr(FileId(0), bad, &mut interner);
        assert!(
            errs.iter()
                .any(|e| matches!(e, SyntaxError::DisplayInBody { .. })),
            "expected DisplayInBody on `{bad}`, got {errs:?}"
        );
        let diags = syntax_errors_to_diags(&errs);
        assert_eq!(diags[0].code, "E_SYN_DISPLAY_IN_BODY", "for `{bad}`");
        let fixed = apply_repair(bad, &diags[0].repairs[0]);
        assert_eq!(fixed, want, "repair mismatch for `{bad}`");
        let (_, _, re_errs) = parse_expr(FileId(0), &fixed, &mut interner);
        assert!(re_errs.is_empty(), "repaired `{fixed}` failed: {re_errs:?}");
    }
    for valid_block in [
        "x -> { a else #e -> 0 }",
        "x -> { a else #e(v) -> 0 }",
        "x -> { a else (#e1 | #e2) -> 0 }",
        "x -> { a else _ -> 0 }",
        "{ for x in xs where x is #_ { x } }",
    ] {
        let (_, _, ok_errs) = parse_expr(FileId(0), valid_block, &mut interner);
        assert!(
            ok_errs.is_empty(),
            "`{valid_block}` must parse as block: {ok_errs:?}"
        );
    }
    let (_, _, wild_errs) = parse_expr(FileId(0), "x -> { a else #_ -> 1 }", &mut interner);
    assert!(
        wild_errs
            .iter()
            .any(|e| matches!(e, SyntaxError::DisplayInBody { .. }))
    );
}
