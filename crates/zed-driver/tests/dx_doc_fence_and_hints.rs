//! Regression tests for P1-4 (`zedc doc --test` enclosing module scope) and P1-5
//! (foreign-syntax keyword hints on `fn`, `def`, `let`, `mut` without comical typo repairs).

#![forbid(unsafe_code)]

use std::error::Error;
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, verify_doc_workspace,
};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn doc_fence_resolves_enclosing_module_public_functions() -> TestRes {
    let src = "\
/// Doubles `x`.
double_val(x: int) -> int = x + x;

/// Computes `double_val(x) + 1` using [x].
///
/// ```zed
/// compute(3) == 7
/// ```
compute(x: int) -> int = double_val(x) + 1;

/// Entry point calling [compute].
main() -> int = compute(20);
";
    let module = extract_doc_module_source(
        "auditpkg",
        "demo",
        "demo.zed",
        src,
        DocSiteConfig::default(),
    )?;
    let ws = DocWorkspace::from_modules(vec![module]);
    let report = verify_doc_workspace(&ws, SyntaxMode::Legacy)?;
    assert!(report.errors.is_empty(), "got {:?}", report.errors);
    assert_eq!(report.fences_ok, 1);
    Ok(())
}

#[test]
fn doc_fence_preserves_standalone_main_and_negative_fences() -> TestRes {
    let src = "\
/// Helper function.
///
/// ```zed
/// main() -> int = 1 + 2;
/// ```
///
/// ```zed
/// f(x: int) -> int = x + \"bad\"; // ✗
/// ```
helper(x: int) -> int = x;
";
    let module = extract_doc_module_source(
        "auditpkg",
        "demo",
        "demo.zed",
        src,
        DocSiteConfig::default(),
    )?;
    let ws = DocWorkspace::from_modules(vec![module]);
    let report = verify_doc_workspace(&ws, SyntaxMode::Legacy)?;
    assert!(report.errors.is_empty(), "got {:?}", report.errors);
    assert_eq!(report.fences_ok, 2);
    Ok(())
}

#[test]
fn foreign_keywords_emit_migration_hints_without_comical_typo_repairs() -> TestRes {
    for (src, kw, expected_substr) in [
        (
            "fn add(a: int, b: int) -> int { a + b }\n",
            "fn",
            "without a keyword",
        ),
        (
            "def add(a, b):\n    return a + b\n",
            "def",
            "without a keyword",
        ),
        (
            "f() -> int = { let mut x = 1; x };\n",
            "let",
            "binds locals directly",
        ),
    ] {
        let unit = compile_source_with_mode(
            "foreign.zed",
            src,
            CompileConfig::default(),
            SyntaxMode::Legacy,
        )?;
        let diag = unit
            .diagnostics
            .as_slice()
            .iter()
            .find(|d| d.code.as_str() == "E_RES_UNRESOLVED" && d.headline.contains(kw))
            .ok_or_else(|| format!("expected E_RES_UNRESOLVED for `{kw}`"))?;
        assert!(
            diag.notes.iter().any(|n| n.contains(expected_substr)),
            "expected `{expected_substr}` in {:?}",
            diag.notes
        );
        assert!(
            diag.repairs.is_empty(),
            "unexpected repairs: {:?}",
            diag.repairs
        );
    }

    let typo_src = "double_val(x: int) -> int = x + x;\nf(x: int) -> int = doubl_val(x);\n";
    let unit = compile_source_with_mode(
        "typo.zed",
        typo_src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    let diag = unit
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == "E_RES_UNRESOLVED")
        .ok_or("expected E_RES_UNRESOLVED")?;
    assert!(
        diag.repairs
            .iter()
            .any(|r| r.description.contains("double_val"))
    );
    Ok(())
}

#[test]
fn doc_test_strips_multiline_enclosing_main_and_reports_failing_fence() -> TestRes {
    let src = "\
/// Multi-line main strip test:
/// ```zed
/// compute(4) == 9
/// ```
compute(x: int) -> int = x * 2 + 1;

main() -> int {
    compute(1)
}
";
    let module = extract_doc_module_source(
        "auditpkg",
        "multi",
        "multi.zed",
        src,
        DocSiteConfig::default(),
    )?;
    let ws = DocWorkspace::from_modules(vec![module]);
    let report = verify_doc_workspace(&ws, SyntaxMode::Legacy)?;
    assert_eq!(report.fences_ok, 1);
    assert!(
        report.errors.is_empty(),
        "unexpected errors: {:?}",
        report.errors
    );

    let bad_src = "\
/// Failing fence:
/// ```zed
/// 1 + \"bad\"
/// ```
ok() -> int = 1;
";
    let bad_mod = extract_doc_module_source(
        "auditpkg",
        "bad",
        "bad.zed",
        bad_src,
        DocSiteConfig::default(),
    )?;
    let bad_ws = DocWorkspace::from_modules(vec![bad_mod]);
    let bad_report = verify_doc_workspace(&bad_ws, SyntaxMode::Legacy)?;
    assert!(!bad_report.errors.is_empty(), "expected failing doc fence");
    Ok(())
}

#[test]
fn diag_bridge_resolve_other_and_syntax_error_edges() {
    use zed_driver::diag_bridge::syntax_errors_to_docs;
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_syntax::parse_module;

    let mut interner = Interner::new();
    let parsed = parse_module(
        FileId(0),
        "f(x: int) -> int = (10 div x) else 0;\n",
        &mut interner,
    );
    let sdocs = syntax_errors_to_docs(&parsed.errors);
    assert!(!sdocs.is_empty());
    let parsed2 = parse_module(FileId(0), "f() -> int { local x = 1; x }\n", &mut interner);
    let _ = syntax_errors_to_docs(&parsed2.errors);
    let parsed3 = parse_module(FileId(0), "a = 1 $ 2;\nb = 3 $ 4;\n", &mut interner);
    let _ = syntax_errors_to_docs(&parsed3.errors);
    let _ = compile_source_with_mode(
        "warn.zed",
        "f(x: int) -> int = 1 else #divByZero -> 0;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    );
    let _ = compile_source_with_mode(
        "syn_err.zed",
        "f(x: int) -> int = 1 + ;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    );
    let _ = compile_source_with_mode(
        "cycle.zed",
        "a = b + 1;\nb = a + 1;\n",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    );
}

#[test]
fn lsp_session_live_ops_transitive_rev_deps_and_unknown_unit_diagnostics() -> TestRes {
    use zed_driver::lsp_session::{LspSessionConfig, LspWorkspaceSession};

    let mut sess = LspWorkspaceSession::new(LspSessionConfig::default());
    assert!(
        sess.unit_diagnostics("file:///does_not_exist.zed")
            .is_none()
    );

    let _ = sess.open_unit(
        "file:///a.zed",
        "f1(x: int) -> int = x + 1;\nf2(x: int) -> int = x + 2;\n",
        &[],
    )?;
    let _ = sess.open_unit(
        "file:///b.zed",
        "mid(x: int) -> int = x + 1;\n",
        &["file:///a.zed"],
    )?;
    let _ = sess.open_unit(
        "file:///d.zed",
        "closed_dep(x: int) -> int = x + 1;\n",
        &["file:///a.zed"],
    )?;
    assert!(sess.close_unit("file:///d.zed"));
    assert!(sess.unit_diagnostics("file:///d.zed").is_none());

    let pcap = zed_driver::live_patch::LivePatchCap::new(zed_driver::PortCaps::deny_all(), true);
    let ecap = zed_driver::live_eval::LivePatchCap::new(1, "dx-test");
    sess.enable_live_patch(pcap, ecap);
    // Edit two functions simultaneously (hits ReplaceImage on 2nd changed atom)
    // and add a new exported function (changes interface_fingerprint -> hits closed rev_dep d.zed).
    let _ = sess.apply_unit_edit(
        "file:///a.zed",
        "f1(x: int) -> int = (x * 2) + 10;\nf2(x: int) -> int = (x * 3) + 20;\n",
    )?;
    let _ = sess.apply_unit_edit(
        "file:///a.zed",
        "f1(x: int) -> int = x + 10;\nf2(x: int) -> int = x + 20;\nf3(x: int) -> int = x + 30;\n",
    )?;
    assert!(sess.unit_diagnostics("file:///b.zed").is_some());
    Ok(())
}
