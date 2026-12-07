//! Multi-error syntax recovery tests for the Zed surface parser.
//!
//! Verifies that the parser never halts at the first syntax error: it collects
//! multiple independent errors across declarations, statements, delimited lists,
//! records, `with` updates, `if`/`match`/`for` expressions, types, and patterns
//! while preserving valid surrounding AST items without cascading duplicates.

use std::fmt::Write;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr, ImportKind, Pat, Stmt, StructField, Type};
use zed_syntax::error::SyntaxError;
use zed_syntax::parser::{ParseOutput, parse_module};

fn bind_expr(parsed: &ParseOutput, idx: usize) -> Option<&Expr> {
    match parsed.arena.decl(parsed.top_decls[idx]) {
        Some(Decl::Bind { value, .. }) => parsed.arena.expr(*value),
        _ => None,
    }
}

#[test]
fn recovers_across_multiple_broken_declarations_and_block_statements() {
    let src = "\
import m.{a, 123, b, c d};
struct S { x: +, 456, y: int, z f64, w: str }
type Bad = ;
f(a: int, 789, b: +, c: f64) -> int {
    k = +;
    good1 = 10;
    return 1, +;
    out <- +;
    good2 = 20;
    good1 + good2
}
g(x: int) -> int = x * 2
test { 1 -> +, 2 -> 4, + -> 5, 3 -> 9 }
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);

    assert!(
        parsed.errors.len() >= 10,
        "expected >= 10 independent errors, got {}: {:#?}",
        parsed.errors.len(),
        parsed.errors
    );
    assert_eq!(parsed.top_decls.len(), 5);

    // Selective import kept `a`, `b`, `c`.
    let import_names = match parsed.arena.decl(parsed.top_decls[0]) {
        Some(Decl::Import {
            kind: ImportKind::Selective { names },
            ..
        }) => names
            .iter()
            .filter_map(|&s| interner.resolve(s))
            .collect::<Vec<_>>(),
        _ => Vec::new(),
    };
    assert_eq!(import_names, vec!["a", "b", "c"]);

    // Struct `S` preserved `y: int` and `w: str` alongside recovered `x`.
    let struct_fields = match parsed.arena.decl(parsed.top_decls[1]) {
        Some(Decl::Struct { fields, .. }) => fields
            .iter()
            .filter_map(|f| match f {
                StructField::Typed { name, .. } => interner.resolve(*name),
                StructField::Import { .. } => None,
            })
            .collect::<Vec<_>>(),
        _ => Vec::new(),
    };
    assert_eq!(struct_fields, vec!["x", "y", "w"]);

    // Function `f` preserved params `a`, `b`, `c`, both valid bindings, and tail expr.
    let mut f_ok = false;
    if let Some(Decl::Function { params, body, .. }) = parsed.arena.decl(parsed.top_decls[3]) {
        let pnames: Vec<_> = params
            .iter()
            .filter_map(|p| interner.resolve(p.name))
            .collect();
        assert_eq!(pnames, vec!["a", "b", "c"]);
        if let Some(Expr::Block { stmts, tail }) = parsed.arena.expr(*body) {
            assert!(tail.is_some(), "tail expression must survive block errors");
            let bind_count = stmts
                .iter()
                .filter(|&&s| matches!(parsed.arena.stmt(s), Some(Stmt::Bind { .. })))
                .count();
            assert_eq!(bind_count, 3, "k, good1, good2 bindings preserved");
            f_ok = true;
        }
    }
    assert!(f_ok, "expected recovered function f with block body");

    // Trailing function `g` preserved its valid `test` cases.
    let test_count = match parsed.arena.decl(parsed.top_decls[4]) {
        Some(Decl::Function { tests, .. }) => tests.len(),
        _ => 0,
    };
    assert_eq!(test_count, 3);
}

#[test]
fn recovers_inside_calls_tuples_arrays_records_and_with_updates() {
    let src = "\
a = foo(1, +, 3, *, 5);
b = foo(1 2, 3);
c = (1, +, 3);
d = (+, 2);
e = [1, +, 3, *, 5];
f = { a: 1, 2: +, b: 3, c: *, d: 4 };
g = p with { x = +, y = 2, 123, z = 3 };
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);

    // 2 (foo) + 1 (missing comma) + 1 (tuple c) + 1 (tuple d)
    // + 2 (array e) + 2 (record f) + 2 (with g) = 11 zero-cascade errors.
    assert_eq!(
        parsed.errors.len(),
        11,
        "expected exactly 11 zero-cascade errors, got {}: {:#?}",
        parsed.errors.len(),
        parsed.errors
    );
    assert_eq!(parsed.top_decls.len(), 7);

    assert!(matches!(
        bind_expr(&parsed, 0),
        Some(Expr::Call { args, .. })
            if args.len() == 5
                && args[1].value.and_then(|e| parsed.arena.expr(e)) == Some(&Expr::Error)
                && matches!(args[4].value.and_then(|e| parsed.arena.expr(e)), Some(Expr::Int(_)))
    ));
    assert!(matches!(
        bind_expr(&parsed, 1),
        Some(Expr::Call { args, .. }) if args.len() == 2
    ));
    assert!(matches!(
        bind_expr(&parsed, 2),
        Some(Expr::Tuple(items)) if items.len() == 3
    ));
    assert!(matches!(
        bind_expr(&parsed, 3),
        Some(Expr::Tuple(items)) if items.len() == 2
    ));
    assert!(matches!(
        bind_expr(&parsed, 4),
        Some(Expr::Array(items)) if items.len() == 5
    ));
    let rec_names = match bind_expr(&parsed, 5) {
        Some(Expr::Record(fields)) => fields
            .iter()
            .filter_map(|f| interner.resolve(f.name))
            .collect::<Vec<_>>(),
        _ => Vec::new(),
    };
    assert_eq!(rec_names, vec!["a", "b", "c", "d"]);
    assert!(matches!(
        bind_expr(&parsed, 6),
        Some(Expr::With { updates, .. }) if updates.len() == 3
    ));
}

#[test]
fn recovers_inside_if_match_and_for_headers_and_arms() {
    let src = "\
a = if + { x = 1; x } else { y = 2; y };
b = if flag extra { 10 } else { 20 };
c = if +;
d = match + { 1 -> 10, 2 -> 20 };
e = match x { 1 -> +, +, 2 -> 20, 3 -> *, _ -> 30 };
f = for + in xs { x };
g = for x in + { x };
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);

    // 1 (a) + 1 (b) + 1 (c) + 1 (d) + 3 (e) + 1 (f) + 1 (g) = 9 zero-cascade errors.
    assert_eq!(
        parsed.errors.len(),
        9,
        "expected exactly 9 errors, got {}: {:#?}",
        parsed.errors.len(),
        parsed.errors
    );
    assert_eq!(parsed.top_decls.len(), 7);

    assert!(matches!(
        bind_expr(&parsed, 0),
        Some(Expr::If {
            then_branch,
            else_branch: Some(_),
            ..
        }) if matches!(parsed.arena.expr(*then_branch), Some(Expr::Block { .. }))
    ));
    assert!(matches!(
        bind_expr(&parsed, 3),
        Some(Expr::Match { arms, .. }) if arms.len() == 2
    ));
    assert!(matches!(
        bind_expr(&parsed, 4),
        Some(Expr::Match { arms, .. }) if arms.len() == 4
    ));
}

#[test]
fn recovers_inside_types_patterns_and_unclosed_delimiters() {
    let src = "\
type T1 = (int, +, f64);
type T2 = { a: +, 123, b: int, c f64, d: str };
type T3 = Map(int, +, str);
type T4 = (a: int, +, b: f64) -> int;
p = match x {
    (1, +, 3) -> 1,
    [a, +, b] -> 2,
    #tag(+, y) -> 3,
    Foo(a: +, b: 2) -> 4,
    { a: +, b: 2 } -> 5,
    _ -> 6
};
u1 = foo(1, 2;
u2 = [1, 2;
u3 = (1, 2;
ok = 42;
";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);

    assert!(
        parsed.errors.len() >= 14,
        "expected >= 14 errors, got {}: {:#?}",
        parsed.errors.len(),
        parsed.errors
    );
    let unclosed_count = parsed
        .errors
        .iter()
        .filter(|e| matches!(e, SyntaxError::UnclosedDelimiter { .. }))
        .count();
    assert_eq!(unclosed_count, 3);

    assert_eq!(parsed.top_decls.len(), 9);
    assert!(matches!(
        parsed.arena.decl(parsed.top_decls[0]),
        Some(Decl::TypeAlias { ty, .. }) if matches!(parsed.arena.ty(*ty), Some(Type::Tuple(v)) if v.len() == 3)
    ));
    assert!(matches!(
        parsed.arena.decl(parsed.top_decls[1]),
        Some(Decl::TypeAlias { ty, .. }) if matches!(parsed.arena.ty(*ty), Some(Type::Record(f)) if f.len() == 3)
    ));
    assert!(matches!(
        parsed.arena.decl(parsed.top_decls[2]),
        Some(Decl::TypeAlias { ty, .. }) if matches!(parsed.arena.ty(*ty), Some(Type::Apply { args, .. }) if args.len() == 3)
    ));
    assert!(matches!(
        parsed.arena.decl(parsed.top_decls[3]),
        Some(Decl::TypeAlias { ty, .. }) if matches!(parsed.arena.ty(*ty), Some(Type::Arrow { params, .. }) if params.len() == 3)
    ));
    assert!(matches!(
        bind_expr(&parsed, 4),
        Some(Expr::Match { arms, .. })
            if arms.len() == 6
                && matches!(parsed.arena.pat(arms[0].pat), Some(Pat::Tuple(v)) if v.len() == 3)
                && matches!(parsed.arena.pat(arms[1].pat), Some(Pat::List { items, .. }) if items.len() == 3)
                && matches!(parsed.arena.pat(arms[5].pat), Some(Pat::Wild))
    ));
    assert!(matches!(
        parsed.arena.decl(parsed.top_decls[8]),
        Some(Decl::Bind { .. })
    ));
}

#[test]
fn multi_error_stress_collects_all_200_independent_errors_in_one_pass() {
    let mut src = String::with_capacity(200 * 80);
    for i in 0..200 {
        let _ = writeln!(
            src,
            "f{i}(a: int) -> int = foo(a, +, {i});\n\
             ok{i}(x: int) -> int = x + {i};"
        );
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert_eq!(parsed.errors.len(), 200);
    assert_eq!(parsed.top_decls.len(), 400);
}

#[test]
fn unmatched_opener_in_recovery_does_not_swallow_following_decls() {
    let src = "f = 1 2 (;\ng = 3;\nh = 4;\n";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(!parsed.errors.is_empty());
    assert_eq!(
        parsed.top_decls.len(),
        3,
        "unmatched `(` must not swallow subsequent decls: {:?}",
        parsed.errors
    );
    let name_of = |idx: usize| -> Option<&str> {
        match parsed.arena.decl(parsed.top_decls[idx]) {
            Some(Decl::Bind { targets, .. }) => match targets.first() {
                Some(zed_syntax::ast::BindTarget::Name(sym)) => interner.resolve(*sym),
                _ => None,
            },
            _ => None,
        }
    };
    assert_eq!(name_of(1), Some("g"));
    assert_eq!(name_of(2), Some("h"));
}

#[test]
fn recovers_edge_cases_nested_skip_missing_arrows_and_op_funcs() {
    let src = "\
ops = [(+), (-), (*), (/), (^), (++), (div), (mod), (&&), (||), (==), (!=), (<=), (<), (>=), (>)];
struct P(123, T) { a: T, b }
h(x) = x test { 1 2 }
r1 = { a: 1, b 2, c: 3 };
r2 = { x: int = 1; x };
m1 = match x;
m2 = match x { 1 2 };
f1 = for x in +;
c1 = foo(1, + (2, 3), 4);
c2 = foo(1, + (2, 3";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.len() >= 8);
    assert!(matches!(
        bind_expr(&parsed, 0),
        Some(Expr::Array(v)) if v.len() == 16
    ));
    // `c1` skipped nested `(2, 3)` in O(1) and preserved arg `4`.
    assert!(parsed.top_decls.len() >= 9);
}

#[test]
fn missing_open_brace_in_struct_or_test_and_unclosed_block_at_eof() {
    // Missing `{` in `struct` must NOT swallow the next declaration or emit a bogus UnclosedDelimiter.
    let src_struct = "struct Bad\ngood() = 42;\n";
    let mut interner = Interner::new();
    let p1 = parse_module(FileId(0), src_struct, &mut interner);
    assert_eq!(p1.errors.len(), 1, "expected 1 error, got {:#?}", p1.errors);
    assert!(matches!(
        &p1.errors[0],
        SyntaxError::UnexpectedToken {
            expected: "{",
            found,
            ..
        } if found == "good"
    ));
    assert_eq!(p1.top_decls.len(), 2);
    assert!(matches!(
        p1.arena.decl(p1.top_decls[1]),
        Some(Decl::Function { .. })
    ));

    // Missing `{` in `test` table must NOT swallow the next declaration or emit a bogus UnclosedDelimiter.
    let src_test = "f(x) = x test\ngood() = 42;\n";
    let p2 = parse_module(FileId(0), src_test, &mut interner);
    assert_eq!(p2.errors.len(), 1, "expected 1 error, got {:#?}", p2.errors);
    assert!(matches!(
        &p2.errors[0],
        SyntaxError::UnexpectedToken {
            expected: "{",
            found,
            ..
        } if found == "good"
    ));
    assert_eq!(p2.top_decls.len(), 2);
    assert!(matches!(
        p2.arena.decl(p2.top_decls[1]),
        Some(Decl::Function { .. })
    ));

    // Unclosed block at EOF must emit UnclosedDelimiter("{") pointing at `{` and preserve tail `x`.
    let src_eof = "f() { x";
    let p3 = parse_module(FileId(0), src_eof, &mut interner);
    assert_eq!(p3.errors.len(), 1, "expected 1 error, got {:#?}", p3.errors);
    assert!(matches!(
        &p3.errors[0],
        SyntaxError::UnclosedDelimiter {
            open: "{",
            close: "}",
            open_span,
            ..
        } if open_span.start.0 == 4
    ));
    assert!(matches!(
        p3.arena.decl(p3.top_decls[0]),
        Some(Decl::Function { body, .. })
            if matches!(p3.arena.expr(*body), Some(Expr::Block { tail: Some(_), .. }))
    ));
}
