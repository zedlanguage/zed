//! Pre-v0.0.1 L0-L1 foundation audit regression tests for `zed-diag`.

use zed_diag::{
    DiagCode, DiagDoc, DiagnosticFixPlan, RepairOption, RepairSafety, render_ansi, render_plain,
};
use zed_span::{BytePos, SourceMap, Span};

#[test]
fn diag_code_is_sanitized_in_render_text_and_fix_plan_plain() {
    let mut sources = SourceMap::new();
    let file = sources.add_file_raw("code.zed", "let x = 1\n").unwrap();
    let span = Span::new(file, BytePos(0), BytePos(3));
    let injected_code = DiagCode::from("E_FAKE\x1b[31m\n\u{202E}INJECT");
    let doc = DiagDoc::error(injected_code, span, "headline")
        .with_repair(RepairOption::single(span, "var", "fix it"));

    let plain = render_plain(&doc, &sources);
    assert!(!plain.contains('\x1b'), "plain must escape ESC in DiagCode");
    assert!(
        !plain.contains('\u{202E}'),
        "plain must escape bidi RLO in DiagCode"
    );
    assert!(
        plain.contains("\\u{1B}[31m\\u{A}\\u{202E}INJECT"),
        "expected sanitized DiagCode in plain output:\n{plain}"
    );

    let ansi = render_ansi(&doc, &sources);
    assert!(
        ansi.contains("\\u{1B}[31m\\u{A}\\u{202E}INJECT"),
        "expected sanitized DiagCode in ANSI output:\n{ansi}"
    );

    let plan = DiagnosticFixPlan::from_diagnostics(&[doc], RepairSafety::BehaviorPreserving);
    let plan_plain = plan.render_plain(&sources);
    assert!(
        !plan_plain.contains('\x1b'),
        "fix plan must escape ESC in DiagCode"
    );
    assert!(
        !plan_plain.contains('\u{202E}'),
        "fix plan must escape bidi RLO in DiagCode"
    );
    assert!(
        plan_plain.contains("\\u{1B}[31m\\u{A}\\u{202E}INJECT"),
        "expected sanitized DiagCode in fix plan output:\n{plan_plain}"
    );
}
