//! Comprehensive formatter & AST-recognition coverage tests for
//! `crates/zed-syntax/src/format/where_match_fmt.rs` (`for ... where match`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, Expr, MatchArm, Pat};
use zed_syntax::format::{WHERE_MATCH_SKIP_ATOM, split_where_match_body};
use zed_syntax::{format_module, format_source_canonical, parse_module};

type TestRes = Result<(), Box<dyn Error>>;

fn check_both_formatters(src: &str, expect_substr: &str) -> TestRes {
    let mut it = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut it);
    assert!(
        parsed.errors.is_empty(),
        "parse failed for:\n{src}\nerrors: {:?}",
        parsed.errors
    );
    let compact = format_module(&parsed.arena, &it, &parsed.top_decls);
    assert!(
        compact.contains(expect_substr),
        "compact formatter missing `{expect_substr}` in:\n{compact}"
    );
    let canon = format_source_canonical(FileId(0), src)?.formatted;
    assert!(
        canon.contains(expect_substr),
        "canonical formatter missing `{expect_substr}` in:\n{canon}"
    );
    let canon2 = format_source_canonical(FileId(1), &canon)?.formatted;
    assert_eq!(canon, canon2, "canonical formatter not idempotent");
    Ok(())
}

#[test]
fn where_match_fmt_covers_empty_multi_guard_explicit_and_non_where_match() -> TestRes {
    // 1. Normal `for` (non-Match body -> split_where_match_body returns None at Expr::Match)
    check_both_formatters("f(xs: [int]) -> [int] { for x in xs { x + 1 } }\n", "x + 1")?;

    // 2. Empty `for ... where match {}` (implicit scrutinee, user_arms.is_empty() == true)
    check_both_formatters(
        "f(xs: [int]) -> [int] { for x in xs where match {} }\n",
        "where match {}",
    )?;

    // 3. Empty `for ... where match x {}` (explicit scrutinee, user_arms.is_empty() == true)
    check_both_formatters(
        "f(xs: [int]) -> [int] { for x in xs where match x {} }\n",
        "where match x {}",
    )?;

    // 4. Multi-arm implicit `for ... where match { a -> b, c where g -> d }` (hits i > 0 `, ` separator)
    check_both_formatters(
        "f(xs: [int]) -> [int] { for x in xs where match { 1 -> 10, n where n > 2 -> n * 2 } }\n",
        "where match { 1 -> 10, n where n > 2 -> n * 2 }",
    )?;

    // 5. Multi-arm explicit `for ... where match (x, y) { ... }`
    check_both_formatters(
        "f(xs: [int], ys: [int]) -> [int] { for x in xs, y in ys where match (x, y) { (1, v) where v > 0 -> v, (2, v) -> v + 1 } }\n",
        "where match (x, y) {",
    )?;

    Ok(())
}

#[test]
fn split_where_match_body_direct_negative_and_positive_cases() {
    let mut it = Interner::new();
    let mut arena = AstArena::default();
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let zero_sp = Span::new(FileId(0), BytePos(0), BytePos(0));

    let x_sym = it.intern("x");
    let other_sym = it.intern("other");
    let skip_sym = it.intern(WHERE_MATCH_SKIP_ATOM);
    let one_sym = it.intern("1");

    let scrut_explicit = arena.alloc_expr(Expr::Name(x_sym), sp);
    let scrut_implicit = arena.alloc_expr(Expr::Name(x_sym), zero_sp);
    let int_expr = arena.alloc_expr(Expr::Int(one_sym), sp);
    let other_atom = arena.alloc_expr(Expr::Atom(other_sym), sp);
    let skip_atom = arena.alloc_expr(Expr::Atom(skip_sym), sp);
    let wild_pat = arena.alloc_pat(Pat::Wild, sp);
    let name_pat = arena.alloc_pat(Pat::Name(x_sym), sp);

    // Non-Match expression -> None
    assert!(split_where_match_body(&arena, &it, int_expr).is_none());

    // Match with empty arms -> None
    let m_empty = arena.alloc_expr(
        Expr::Match {
            scrutinee: scrut_explicit,
            arms: vec![],
        },
        sp,
    );
    assert!(split_where_match_body(&arena, &it, m_empty).is_none());

    // Match whose last arm is not Pat::Wild -> None
    let m_non_wild = arena.alloc_expr(
        Expr::Match {
            scrutinee: scrut_explicit,
            arms: vec![MatchArm {
                pat: name_pat,
                guard: None,
                body: skip_atom,
                span: sp,
            }],
        },
        sp,
    );
    assert!(split_where_match_body(&arena, &it, m_non_wild).is_none());

    // Match whose last Wild arm has a guard -> None
    let m_guarded = arena.alloc_expr(
        Expr::Match {
            scrutinee: scrut_explicit,
            arms: vec![MatchArm {
                pat: wild_pat,
                guard: Some(int_expr),
                body: skip_atom,
                span: sp,
            }],
        },
        sp,
    );
    assert!(split_where_match_body(&arena, &it, m_guarded).is_none());

    // Match whose last Wild arm body is not Expr::Atom -> None
    let m_non_atom = arena.alloc_expr(
        Expr::Match {
            scrutinee: scrut_explicit,
            arms: vec![MatchArm {
                pat: wild_pat,
                guard: None,
                body: int_expr,
                span: sp,
            }],
        },
        sp,
    );
    assert!(split_where_match_body(&arena, &it, m_non_atom).is_none());

    // Match whose last Wild arm body is a different Atom -> None
    let m_wrong_atom = arena.alloc_expr(
        Expr::Match {
            scrutinee: scrut_explicit,
            arms: vec![MatchArm {
                pat: wild_pat,
                guard: None,
                body: other_atom,
                span: sp,
            }],
        },
        sp,
    );
    assert!(split_where_match_body(&arena, &it, m_wrong_atom).is_none());

    // Valid implicit where-match -> Some((scrut_implicit, true, &[]))
    let m_ok = arena.alloc_expr(
        Expr::Match {
            scrutinee: scrut_implicit,
            arms: vec![MatchArm {
                pat: wild_pat,
                guard: None,
                body: skip_atom,
                span: sp,
            }],
        },
        sp,
    );
    let (s, imp, arms) = split_where_match_body(&arena, &it, m_ok).expect("valid where match");
    assert_eq!(s, scrut_implicit);
    assert!(imp);
    assert!(arms.is_empty());
}
