//! Surface syntax, formatter round-trip, and fail-closed `E_SYN_BARE_ELSE`
//! repair tests for `R9-04c` Bucket `A5` (`e else _ -> x`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast_eq::check_modules_structurally_equal_with_mode;
use zed_syntax::diag::{SyntaxRepairSafety, syntax_errors_to_diags};
use zed_syntax::error::SyntaxError;
use zed_syntax::{
    SyntaxMode, format_module, format_module_canonical_with_mode, parse_expr, parse_expr_with_mode,
    parse_module_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_roundtrip_both_modes(src: &str) -> TestRes {
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        let mut i1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(0), src, &mut i1, mode);
        assert!(
            p1.errors.is_empty(),
            "mode={mode:?} rejected valid `{src}`: {:?}",
            p1.errors
        );
        let fmt_plain = format_module(&p1.arena, &i1, &p1.top_decls);
        let fmt_canon = format_module_canonical_with_mode(&p1.arena, &i1, &p1.top_decls, mode);
        for (label, rendered) in [("Fmt", fmt_plain), ("CanonFmt", fmt_canon)] {
            assert!(
                rendered.contains("else _ ->") || rendered.contains(", _ ->"),
                "{label} ({mode:?}) lost wildcard `else` arm in `{rendered}`"
            );
            let mut i2 = Interner::new();
            let p2 = parse_module_with_mode(FileId(1), &rendered, &mut i2, mode);
            assert!(
                p2.errors.is_empty(),
                "{label} ({mode:?}) failed reparse `{rendered}`: {:?}",
                p2.errors
            );
            check_modules_structurally_equal_with_mode(
                &p1.arena,
                &i1,
                &p1.top_decls,
                &p2.arena,
                &i2,
                &p2.top_decls,
                mode,
            )
            .map_err(|e| format!("{label} ({mode:?}) AST drift on `{src}` -> `{rendered}`: {e}"))?;
            let twice = format_module_canonical_with_mode(&p2.arena, &i2, &p2.top_decls, mode);
            if label == "CanonFmt" {
                assert_eq!(twice, rendered, "CanonFmt not idempotent ({mode:?})");
            }
        }
    }
    Ok(())
}

#[test]
fn wildcard_else_parses_formats_and_roundtrips_in_both_modes() -> TestRes {
    for src in [
        "f(x: int) -> int = (10 div x) else _ -> 0;\n",
        "f(x: int) -> int = (10 div x) else _ -> { x + 1 };\n",
        "f(x: int | #a | #b) -> int = x else #a -> 1, _ -> 2;\n",
        "f(c: bool) -> int = if c { g() } else _ -> 0;\n",
        "f(c: bool) -> int = if c then g() else h() else _ -> 0;\n",
        "f(xs: [int]) -> [int] = xs.map(x -> { x div 0 else _ -> 0 });\n",
        "f(y: int | #e) -> int = y else _ -> ({ a: 1 }.a);\n",
        "f(x: int) -> int { (10 div x) else _ -> 0 }\n",
    ] {
        assert_roundtrip_both_modes(src)?;
    }
    Ok(())
}

#[test]
fn bare_else_rejected_with_closed_two_option_repairs() -> TestRes {
    let cases = [
        ("x else 0", "x else _ -> 0", "x else #atom -> 0"),
        ("x else { 0 }", "x else _ -> { 0 }", "x else #atom -> { 0 }"),
        (
            "x else fallback",
            "x else _ -> fallback",
            "x else #atom -> fallback",
        ),
        ("x else #err", "x else _ -> #err", "x else #atom -> #err"),
        (
            "x else #err(1)",
            "x else _ -> #err(1)",
            "x else #atom -> #err(1)",
        ),
        ("x else (1)", "x else _ -> (1)", "x else #atom -> (1)"),
        ("x else(0)", "x else _ -> (0)", "x else #atom -> (0)"),
        ("x else{ 0 }", "x else _ -> { 0 }", "x else #atom -> { 0 }"),
    ];
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        for (bad, want_wild, want_atom) in cases {
            let mut interner = Interner::new();
            let (_, _, errs) = parse_expr_with_mode(FileId(0), bad, &mut interner, mode);
            assert!(
                errs.iter()
                    .any(|e| matches!(e, SyntaxError::BareElse { .. })),
                "mode={mode:?} expected BareElse on `{bad}`, got {errs:?}"
            );
            let diags = syntax_errors_to_diags(&errs);
            let bare_diag = diags
                .iter()
                .find(|d| d.code == "E_SYN_BARE_ELSE")
                .ok_or_else(|| format!("missing E_SYN_BARE_ELSE for `{bad}`"))?;
            assert_eq!(
                bare_diag.repairs.len(),
                2,
                "closed 2-option menu for `{bad}`"
            );
            assert_eq!(
                bare_diag.repairs[0].safety,
                SyntaxRepairSafety::BehaviorPreserving
            );
            assert_eq!(
                bare_diag.repairs[1].safety,
                SyntaxRepairSafety::LocalControlOrFallback
            );

            let fixed_wild = bare_diag.repairs[0].apply(bad)?;
            let fixed_atom = bare_diag.repairs[1].apply(bad)?;
            assert_eq!(fixed_wild, want_wild, "wildcard repair mismatch on `{bad}`");
            assert_eq!(fixed_atom, want_atom, "atom repair mismatch on `{bad}`");

            for repaired in [fixed_wild, fixed_atom] {
                let mut i2 = Interner::new();
                let (_, _, re_errs) = parse_expr_with_mode(FileId(1), &repaired, &mut i2, mode);
                assert!(
                    re_errs.is_empty(),
                    "repaired `{repaired}` failed parse ({mode:?}): {re_errs:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn truncated_else_bare_underscore_and_if_mixed_branch_boundaries() -> TestRes {
    let mut interner = Interner::new();

    // Bare `_` without `->` fails closed with `UnexpectedToken` (never emits a
    // broken `else _ -> _` repair).
    let (_, _, wild_no_arrow) = parse_expr(FileId(0), "x else _", &mut interner);
    assert!(
        wild_no_arrow
            .iter()
            .any(|e| matches!(e, SyntaxError::UnexpectedToken { .. })),
        "expected UnexpectedToken on `x else _`, got {wild_no_arrow:?}"
    );
    assert!(
        wild_no_arrow
            .iter()
            .all(|e| !matches!(e, SyntaxError::BareElse { .. })),
        "must not emit broken BareElse repair on `x else _`, got {wild_no_arrow:?}"
    );

    // Truncated `x else;` emits unexpected token (no broken repair).
    let trunc = parse_module_with_mode(
        FileId(1),
        "f(x: int) -> int = x else;\n",
        &mut interner,
        SyntaxMode::DotAssign,
    );
    assert!(!trunc.errors.is_empty());
    assert!(
        trunc
            .errors
            .iter()
            .any(|e| matches!(e, SyntaxError::UnexpectedToken { .. })),
        "expected UnexpectedToken on truncated `x else;`, got {:?}",
        trunc.errors
    );

    // `if c { 1 } else 2` in DotAssign MUST still emit `E_MIXED_IF_BRANCH_FORM`.
    let mixed = parse_module_with_mode(
        FileId(2),
        "f(c: bool) -> int = if c { 1 } else 2;\n",
        &mut interner,
        SyntaxMode::DotAssign,
    );
    let mixed_codes: Vec<&str> = syntax_errors_to_diags(&mixed.errors)
        .into_iter()
        .map(|d| d.code)
        .collect();
    assert!(
        mixed_codes.contains(&"E_MIXED_IF_BRANCH_FORM"),
        "expected E_MIXED_IF_BRANCH_FORM, got {mixed_codes:?}"
    );

    // `if c { g() } else _ -> 0` in DotAssign parses cleanly as failure arm on `if`.
    let ok_if = parse_module_with_mode(
        FileId(3),
        "f(c: bool) -> int = if c { g() } else _ -> 0;\n",
        &mut interner,
        SyntaxMode::DotAssign,
    );
    assert!(
        ok_if.errors.is_empty(),
        "unexpected errors: {:?}",
        ok_if.errors
    );
    Ok(())
}
