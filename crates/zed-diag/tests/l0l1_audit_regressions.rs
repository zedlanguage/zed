//! Pre-v0.0.1 L0-L1 foundation audit regression tests for `zed-diag`.

use zed_diag::{
    DiagCode, DiagDoc, DiagError, DiagnosticFixPlan, RepairOption, RepairSafety, TargetBlocker,
    TargetBlockerStage, TextEdit, render_ansi, render_json, render_json_batch, render_plain,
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

#[test]
fn json_escaping_covers_rfc8259_controls_and_full_diagnostic_fields() {
    let mut sources = SourceMap::new();
    let file = sources
        .add_file_raw("esc\"\\file.zed", "let s = \"hi\"\n")
        .unwrap();
    let span = Span::new(file, BytePos(0), BytePos(3));
    let raw_msg = "quote\" slash\\ bs\x08 ff\x0c lf\n cr\r tab\t nul\x00 esc\x1b";

    let doc = DiagDoc::warning(DiagCode::from("W9001"), span, raw_msg)
        .with_label(span, "secondary\x01label", false)
        .with_note("note with \x02 control")
        .with_derivation_step(Some(span), "step\x03one")
        .with_active_constraint("x: Int\t!= 0")
        .with_target_blocker(
            TargetBlocker::new("wasm32", "wasm", TargetBlockerStage::Lower, "threads\x04")
                .with_required_mode("aot"),
        )
        .with_repair(RepairOption::single(span, "var\n", "replace \"let\""));

    let json = render_json(&doc, &sources);
    assert!(json.contains("\\\""));
    assert!(json.contains("\\\\"));
    assert!(json.contains("\\b"));
    assert!(json.contains("\\f"));
    assert!(json.contains("\\n"));
    assert!(json.contains("\\r"));
    assert!(json.contains("\\t"));
    assert!(json.contains("\\u0000"));
    assert!(json.contains("\\u001b"));
    assert!(json.contains("\"target_blocker\""));
    assert!(json.contains("\"active_constraints\""));
    // No raw unescaped control bytes < 0x20 in JSON output.
    assert!(json.bytes().all(|b| b >= 0x20));

    let batch = render_json_batch(&[doc.clone(), doc], &sources);
    assert!(batch.starts_with('[') && batch.ends_with(']'));
    assert!(batch.bytes().all(|b| b >= 0x20));
}

#[test]
fn repair_apply_rejects_mid_utf8_overlapping_inverted_and_oob_edits() {
    let mut sources = SourceMap::new();
    let text = "let café = 1\n";
    let file = sources.add_file_raw("rep.zed", text).unwrap();
    let other = sources.add_file_raw("other.zed", "x").unwrap();

    // File mismatch.
    let bad_file = RepairOption::single(Span::new(other, BytePos(0), BytePos(1)), "y", "wrong");
    assert!(matches!(
        bad_file.apply(text, file),
        Err(DiagError::FileMismatch { .. })
    ));

    // Inverted span.
    let inv = RepairOption::single(
        Span {
            file,
            start: BytePos(5),
            end: BytePos(2),
        },
        "y",
        "inv",
    );
    assert!(matches!(
        inv.apply(text, file),
        Err(DiagError::InvertedSpan { .. })
    ));

    // Out-of-bounds span.
    let oob = RepairOption::single(Span::new(file, BytePos(0), BytePos(999)), "y", "oob");
    assert!(matches!(
        oob.apply(text, file),
        Err(DiagError::OutOfBounds { .. })
    ));

    // Mid-UTF-8 char boundary ('é' occupies bytes 7..9).
    let mid_utf8 = RepairOption::single(Span::new(file, BytePos(8), BytePos(9)), "e", "mid");
    assert!(matches!(
        mid_utf8.apply(text, file),
        Err(DiagError::InvalidCharBoundary { .. })
    ));

    // Overlapping multi-edits rejected cleanly.
    let overlap = RepairOption::multi(
        "overlap",
        vec![
            TextEdit {
                span: Span::new(file, BytePos(0), BytePos(5)),
                replacement: "a".to_owned(),
            },
            TextEdit {
                span: Span::new(file, BytePos(4), BytePos(7)),
                replacement: "b".to_owned(),
            },
        ],
    );
    assert!(matches!(
        overlap.apply(text, file),
        Err(DiagError::OverlappingEdits { .. })
    ));

    // Valid disjoint multi-edit applies deterministically regardless of edit order.
    let valid = RepairOption::multi(
        "valid",
        vec![
            TextEdit {
                span: Span::new(file, BytePos(12), BytePos(13)),
                replacement: "2".to_owned(),
            },
            TextEdit {
                span: Span::new(file, BytePos(0), BytePos(3)),
                replacement: "var".to_owned(),
            },
        ],
    );
    let applied = valid.apply(text, file).expect("valid multi edit");
    assert_eq!(applied, "var café = 2\n");
}
