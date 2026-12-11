//! Surface parsing, canonical formatting idempotence, structural AST equality,
//! precedence, and negative syntax tests for calculus-register `as`/`into`
//! remapping in BOTH `Legacy` and `DotAssign` syntax modes (`R3-02a`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::SyntaxMode;
use zed_syntax::ast::Expr;
use zed_syntax::ast_eq::{
    check_modules_structurally_equal, check_modules_structurally_equal_with_mode,
};
use zed_syntax::format::{format_module_with_mode, format_source_canonical_with_mode};
use zed_syntax::parser::{parse_expr_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

const VALID_PROGRAMS: &[&str] = &[
    "f(m: Map(int, int)) -> Map(int, int) = m as k -> v into (k + 1) -> (v * 2);\n",
    "f(m: Map(int, int)) -> Map(int, int) = m as (k -> v) into ((k + 1) -> (v * 2));\n",
    "f(m: Map(int, Map(int, int))) -> Map(int, Map(int, int)) = m as k1 -> k2 -> v into k2 -> k1 -> v;\n",
    "f(m: Map(int, Map(int, int))) -> Map(int, Map(int, int)) = m as k1 -> k2 -> v into outer: k2 -> inner: k1 -> val: v;\n",
    "f(m: Map((int, int), int)) -> Map((int, int), int) = m as (a, b) -> v into (b, a) -> v;\n",
    "f(m: Map((int, int), int)) -> Map((int, int), int) = m as (a, _) -> v into (a, 0) -> v;\n",
    "f(m: Map(int, int)) -> Map((int, int), int) = m as k -> v into (k, v) -> v;\n",
    "f(m: Map(int, Map(int, int))) -> Map(int, int) = m as k1 -> k2 -> v into k1 -> v >< +;\n",
    "f(m: Map(int, Map(int, int))) -> Map(int, int) = m as k1 -> k2 -> v into k1 -> v >< (*);\n",
    "f(m: Map(int, Map(int, Utf8String))) -> Map(int, Utf8String) = m as k1 -> k2 -> v into k1 -> v >< ++;\n",
    "f(m: Map(int, Map(int, bool))) -> Map(int, bool) = m as k1 -> k2 -> v into k1 -> v >< &&;\n",
    "f(m: Map(int, Map(int, bool))) -> Map(int, bool) = m as k1 -> k2 -> v into k1 -> v >< ||;\n",
    "f(m: Map(int, Map(int, int))) -> Map(int, int) = m as k1 -> k2 -> v into k1 -> v >< add_fn;\n",
    "f(m: Map(int, int)) -> Map(int, int) = m as k -> v into v -> k else #collision -> Map();\n",
    "f(m: Map(int, int)) -> Map(int, int) = m as (k -> v) into (k -> v) else #collision -> Map();\n",
    "f(m: Map(int, int)) -> int = (m as k -> v into k -> (v + 1))[1] else #notFound -> 0;\n",
    "f(m: Map(int, int)) -> Map(int, int) = m as _ -> v into 0 -> v >< (+);\n",
    "f(m: Map(int, int)) -> (Utf8String, Utf8String) = (m as k -> v into id: k -> score: v)::names;\n",
];

#[test]
fn remap_surface_roundtrips_idempotently_in_legacy_and_dot_assign_modes() -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        for &src in VALID_PROGRAMS {
            let mut interner = Interner::new();
            let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
            assert!(
                parsed.errors.is_empty(),
                "parse errors in {mode:?} for `{src}`: {:?}",
                parsed.errors
            );
            let fmt1 = format_source_canonical_with_mode(FileId(0), src, mode)
                .map_err(|e| format!("format1 failed in {mode:?} for `{src}`: {e:?}"))?
                .formatted;
            let fmt2 = format_source_canonical_with_mode(FileId(0), &fmt1, mode)
                .map_err(|e| format!("format2 failed in {mode:?} for `{fmt1}`: {e:?}"))?
                .formatted;
            assert_eq!(
                fmt1, fmt2,
                "formatter not idempotent in {mode:?} for `{src}`"
            );

            let mut i1 = Interner::new();
            let p1 = parse_module_with_mode(FileId(1), src, &mut i1, mode);
            let mut i2 = Interner::new();
            let p2 = parse_module_with_mode(FileId(2), &fmt1, &mut i2, mode);
            assert!(p2.errors.is_empty(), "reparse failed: {:?}", p2.errors);
            let eq = check_modules_structurally_equal_with_mode(
                &p1.arena,
                &i1,
                &p1.top_decls,
                &p2.arena,
                &i2,
                &p2.top_decls,
                mode,
            );
            assert!(
                eq.is_ok(),
                "AST drift after formatting in {mode:?} for `{src}` -> `{fmt1}`: {eq:?}"
            );

            // Also verify minimal-parens `format_module_with_mode` round-trips cleanly.
            let direct = format_module_with_mode(&p1.arena, &i1, &p1.top_decls, mode);
            let mut i3 = Interner::new();
            let p3 = parse_module_with_mode(FileId(3), &direct, &mut i3, mode);
            assert!(
                p3.errors.is_empty(),
                "minimal reparse failed for `{direct}`: {:?}",
                p3.errors
            );
        }
    }
    Ok(())
}

#[test]
fn remap_precedence_ast_eq_and_negative_syntax_cases() -> TestRes {
    let mut interner = Interner::new();
    let (arena, eid, errs) = parse_expr_with_mode(
        FileId(0),
        "m as k -> v into k + 1 -> v * 2 else #collision -> Map()",
        &mut interner,
        SyntaxMode::DotAssign,
    );
    assert!(errs.is_empty(), "unexpected errors: {errs:?}");
    let Some(Expr::Else { expr: inner, .. }) = arena.expr(eid) else {
        return Err("expected outer Expr::Else".into());
    };
    let Some(Expr::Remap(r)) = arena.expr(*inner) else {
        return Err("expected inner Expr::Remap".into());
    };
    assert_eq!(r.key_binders.len(), 1);
    assert_eq!(r.out_keys.len(), 1);
    assert!(!r.input_tupled && !r.output_tupled);
    assert!(r.reducer.is_none());

    // Parenthesized `into` followed by postfix `.len` parses cleanly:
    let (_, _, errs2) = parse_expr_with_mode(
        FileId(1),
        "m as (k -> v) into (k -> v).len",
        &mut interner,
        SyntaxMode::Legacy,
    );
    assert!(
        errs2.is_empty(),
        "parenthesized remap postfix errors: {errs2:?}"
    );

    // Verify AST inequality detects differences in labels, val_label, tuple flags, and reducers:
    let diff_pairs = [
        (
            "f(m: Map(int, int)) = m as k -> v into a: k -> v;\n",
            "f(m: Map(int, int)) = m as k -> v into b: k -> v;\n",
        ),
        (
            "f(m: Map(int, int)) = m as k -> v into k -> x: v;\n",
            "f(m: Map(int, int)) = m as k -> v into k -> y: v;\n",
        ),
        (
            "f(m: Map(int, int)) = m as k -> v into k -> v >< +;\n",
            "f(m: Map(int, int)) = m as k -> v into k -> v >< *;\n",
        ),
        (
            "f(m: Map(int, int)) = m as k -> v into k -> v;\n",
            "f(m: Map(int, int)) = m as k -> v into k -> v >< +;\n",
        ),
        (
            "f(m: Map((int, int), int)) = m as (a, b) -> v into (a, b) -> v;\n",
            "f(m: Map((int, int), int)) = m as a -> b -> v into a -> b -> v;\n",
        ),
    ];
    for (lhs, rhs) in diff_pairs {
        let mut i1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(2), lhs, &mut i1, SyntaxMode::Legacy);
        let mut i2 = Interner::new();
        let p2 = parse_module_with_mode(FileId(3), rhs, &mut i2, SyntaxMode::Legacy);
        assert!(p1.errors.is_empty() && p2.errors.is_empty());
        assert!(
            check_modules_structurally_equal(
                &p1.arena,
                &i1,
                &p1.top_decls,
                &p2.arena,
                &i2,
                &p2.top_decls,
            )
            .is_err(),
            "expected structural AST mismatch between `{lhs}` and `{rhs}`"
        );
    }

    // Negative syntax cases MUST emit parse errors in both modes:
    let bad_exprs = [
        "m as k into k -> v",
        "m as k -> v",
        "m as -> v into k -> v",
        "m as () -> v into k -> v",
        "m as k -> v into a: -> v",
        "m as k -> v into k",
        "m as k -> v into k -> v ><",
        "xs >< -f",
    ];
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        for &bad in &bad_exprs {
            let mut bi = Interner::new();
            let (_, _, berrs) = parse_expr_with_mode(FileId(4), bad, &mut bi, mode);
            assert!(
                !berrs.is_empty(),
                "expected parse error in {mode:?} for malformed `{bad}`"
            );
        }
    }
    Ok(())
}
