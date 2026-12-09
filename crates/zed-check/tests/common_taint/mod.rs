//! Exact typed-diagnostic check shared by the `r6_r*_w1_taint` regressions.
//!
//! Every checked unit runs the standard taint pass (`design/04-04 §6.1`), so a
//! program written for these tests may carry taint diagnostics in `typed`.
//! These tests accept exactly those diagnostics and nothing else: the typed
//! list must equal, code and primary span, the diagnostics a fresh standard
//! taint run reports, and each must also appear in the table the test itself
//! asserts on.

#![forbid(unsafe_code)]

use zed_check::TypedUnit;
use zed_check::taint::{TaintTable, check_typed_unit_taint};
use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId};

type Key = (String, Option<Span>);

fn keys<'a>(diags: impl Iterator<Item = &'a DiagDoc>) -> Vec<Key> {
    diags
        .map(|d| (d.code.as_str().to_owned(), d.primary_span()))
        .collect()
}

/// Asserts `typed` holds exactly the standard taint diagnostics, each of which
/// `table` (the test's own analysis) also reports.
pub fn assert_typed_diags_exact(
    label: &str,
    (ast, top_decls): (&AstArena, &[DeclId]),
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    table: &TaintTable,
) {
    let got = keys(typed.diags.as_slice().iter());
    let standard = check_typed_unit_taint(ast, top_decls, resolved, typed, interner);
    let want = keys(standard.diags.as_slice().iter());
    assert_eq!(
        got, want,
        "`{label}` typed diagnostics differ from the standard taint pass"
    );
    let own = keys(table.diags.as_slice().iter());
    for k in &got {
        assert!(
            own.contains(k),
            "`{label}` typed diagnostic {k:?} is missing from the test's table {own:?}"
        );
    }
}
