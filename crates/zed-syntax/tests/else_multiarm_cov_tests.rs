//! Exhaustive parser branch, head-position `else {` stop, braced-`else` error
//! recovery, block-body arm, and `else_pattern_arrow_end_at` lookahead tests
//! for `crates/zed-syntax/src/parser/else_expr.rs`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{Expr, Pat};
use zed_syntax::parser::parse_expr_with_mode;
use zed_syntax::{SyntaxError, SyntaxMode};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn head_else_brace_and_chained_head_else_brace_stop_cleanly() -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        // `in_head && peek_at(1) == LBrace` on entry: `else {` is NOT consumed by `parse_else_tails`.
        let mut i1 = Interner::new();
        let (a1, r1, errs1) = parse_expr_with_mode(FileId(0), "if x else { 1 }", &mut i1, mode);
        assert!(!errs1.is_empty(), "missing then-block must report error");
        let Some(Expr::If { cond: c1, .. }) = a1.expr(r1) else {
            return Err("expected Expr::If on `if x else { 1 }`".into());
        };
        assert!(
            matches!(a1.expr(*c1), Some(Expr::Name(_))),
            "head `x` before `else {{` must stay Expr::Name, got {:?}",
            a1.expr(*c1)
        );

        // `in_head && peek_at(1) == LBrace` inside chained-`else` loop (`break;`).
        let mut i2 = Interner::new();
        let (a2, r2, errs2) =
            parse_expr_with_mode(FileId(1), "if x else #a -> true else { 2 }", &mut i2, mode);
        assert!(!errs2.is_empty());
        assert!(
            errs2
                .iter()
                .all(|e| !matches!(e, SyntaxError::ChainedElse { .. })),
            "trailing `else {{` in head must break before ChainedElse: {errs2:?}"
        );
        let Some(Expr::If { cond: c2, .. }) = a2.expr(r2) else {
            return Err("expected Expr::If".into());
        };
        let Some(Expr::Else { arms, .. }) = a2.expr(*c2) else {
            return Err("expected 1-arm Expr::Else in if head".into());
        };
        assert_eq!(arms.len(), 1);

        // Valid unparenthesized single-arm `else` in `if` head followed by `{ then } else { else }`.
        let mut i3 = Interner::new();
        let (a3, r3, errs3) = parse_expr_with_mode(
            FileId(2),
            "if f() else #a -> true { 1 } else { 2 }",
            &mut i3,
            mode,
        );
        assert!(errs3.is_empty(), "valid head else failed: {errs3:?}");
        let Some(Expr::If { cond: c3, .. }) = a3.expr(r3) else {
            return Err("expected Expr::If".into());
        };
        let Some(Expr::Else { arms: arms3, .. }) = a3.expr(*c3) else {
            return Err("expected Expr::Else in if condition".into());
        };
        assert_eq!(arms3.len(), 1);
    }
    Ok(())
}

#[test]
fn empty_and_delimited_missing_pattern_after_else_returns_base() -> TestRes {
    let cases = [
        "f() else",
        "{ f() else; 0 }",
        "(f() else, 1)",
        "(f() else)",
        "[f() else]",
        "{ f() else }",
    ];
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        for src in cases {
            let mut interner = Interner::new();
            let (arena, root, errs) = parse_expr_with_mode(FileId(0), src, &mut interner, mode);
            assert!(
                errs.iter().any(|e| matches!(
                    e,
                    SyntaxError::UnexpectedToken { expected, .. }
                        if *expected == "failure pattern (`#atom ->` or `_ ->`)"
                )),
                "mode={mode:?} expected missing failure-pattern error on `{src}`, got {errs:?}"
            );
            assert!(
                errs.iter()
                    .all(|e| !matches!(e, SyntaxError::BareElse { .. })),
                "must not emit BareElse on empty `{src}`: {errs:?}"
            );
            if src == "f() else" {
                assert!(
                    matches!(arena.expr(root), Some(Expr::Call { .. })),
                    "`f() else` with zero arms must return base Call, got {:?}",
                    arena.expr(root)
                );
            }
        }
    }
    Ok(())
}

#[test]
fn braced_else_non_lookahead_patterns_and_recovery_branches() -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        // Binder pattern `err -> 2` inside `else { #a -> 1, err -> 2 }` takes the general
        // `parse_pat() + expect(Arrow)` branch (both trailing-`}` break and `,` continue).
        for (src, want_arms) in [
            ("f() else { #a -> 1, err -> 2 }", 2usize),
            ("f() else { #a -> 1, err -> 2, #b -> 3 }", 3usize),
        ] {
            let mut interner = Interner::new();
            let (arena, root, errs) = parse_expr_with_mode(FileId(0), src, &mut interner, mode);
            assert!(errs.is_empty(), "mode={mode:?} `{src}` errors: {errs:?}");
            let Some(Expr::Else { arms, .. }) = arena.expr(root) else {
                return Err(format!("expected Expr::Else on `{src}`").into());
            };
            assert_eq!(arms.len(), want_arms);
            let p1 = arms[1].pat.ok_or("missing binder pat on arm 1")?;
            assert!(matches!(arena.pat(p1), Some(Pat::Name(_))));
        }

        // Missing `->` inside `else { ... }`: comma recovery (`continue;`), `}` stop (`break;`),
        // and EOF stop (`break;` + `UnclosedDelimiter`).
        for (bad, want_arms, want_unclosed) in [
            ("f() else { #a -> 1, #bad, #b -> 2 }", 2usize, false),
            ("f() else { #a -> 1, #bad }", 1usize, false),
            ("f() else { #a -> 1, #bad", 1usize, false),
            ("f() else { #a -> 1 #b -> 2 }", 1usize, false),
            ("f() else { #a -> 1", 1usize, true),
        ] {
            let mut interner = Interner::new();
            let (arena, root, errs) = parse_expr_with_mode(FileId(1), bad, &mut interner, mode);
            assert!(!errs.is_empty(), "expected error on `{bad}`");
            if want_unclosed {
                assert!(
                    errs.iter()
                        .any(|e| matches!(e, SyntaxError::UnclosedDelimiter { .. })),
                    "expected UnclosedDelimiter on `{bad}`, got {errs:?}"
                );
            }
            let Some(Expr::Else { arms, .. }) = arena.expr(root) else {
                return Err(format!("expected recovered Expr::Else on `{bad}`").into());
            };
            assert_eq!(arms.len(), want_arms, "recovered arm count on `{bad}`");
        }
    }
    Ok(())
}

#[test]
fn else_arm_block_bodies_and_lookahead_fallthroughs() -> TestRes {
    let block_cases = [
        (
            SyntaxMode::Legacy,
            "f() else #a -> { local x = 1; x }, #b -> { local y = 2; y }",
        ),
        (
            SyntaxMode::DotAssign,
            "f() else #a -> { x = 1; x }, #b -> { y = 2; y }",
        ),
        (
            SyntaxMode::DotAssign,
            "f() else { #a -> { x = 1; x }, #b -> { y = 2; y } }",
        ),
    ];
    for (mode, src) in block_cases {
        let mut interner = Interner::new();
        let (arena, root, errs) = parse_expr_with_mode(FileId(0), src, &mut interner, mode);
        assert!(errs.is_empty(), "mode={mode:?} `{src}`: {errs:?}");
        let Some(Expr::Else { arms, .. }) = arena.expr(root) else {
            return Err("expected Expr::Else with block bodies".into());
        };
        assert_eq!(arms.len(), 2);
        assert!(matches!(arena.expr(arms[0].body), Some(Expr::Block { .. })));
        assert!(matches!(arena.expr(arms[1].body), Some(Expr::Block { .. })));
    }

    // Exercise every `None` fallthrough of `else_pattern_arrow_end_at`:
    // `_`, `#_`, `#tag`, `#tag(1)`, `#tag(1`, `(1 + 2)`, `(1 + 2`, and `{}` without `->`.
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        for bad in [
            "f() else _",
            "f() else #_",
            "f() else #tag",
            "f() else #tag(1)",
            "f() else #tag(1",
            "f() else (1 + 2)",
            "f() else (1 + 2",
            "f() else {}",
        ] {
            let mut interner = Interner::new();
            let (_, _, errs) = parse_expr_with_mode(FileId(1), bad, &mut interner, mode);
            assert!(
                !errs.is_empty(),
                "mode={mode:?} `{bad}` must report a syntax error"
            );
        }
    }
    Ok(())
}
