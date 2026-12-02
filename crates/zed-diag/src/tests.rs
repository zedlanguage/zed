//! Comprehensive unit tests for `zed-diag`.

use zed_span::{BytePos, FileId, SourceMap, Span};

use crate::{
    DerivationStep, DiagBag, DiagCode, DiagDoc, DiagError, Diagnostic, DiagnosticBag, Label,
    LabelStyle, Repair, RepairOption, Severity, TextEdit, render, render_ansi, render_ansi_batch,
    render_json, render_json_batch, render_plain, render_plain_batch,
};

fn strip_ansi(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        if c == '\x1b' && chars.next() == Some('[') {
            for esc in chars.by_ref() {
                if esc == 'm' {
                    break;
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

#[test]
fn renders_headline_snippet_note_derivation_and_repair() {
    let src = "x = 1 / 0;\n";
    let span = Span::new(FileId(0), BytePos(4), BytePos(9));
    let mut diag = Diagnostic::error("E0001", span, "division by zero")
        .with_label(span, "zero divisor here", false)
        .with_derivation_step(Some(span), "literal `0` evaluates to zero")
        .with_note("divisor is proved equal to 0")
        .with_repair(Repair {
            span,
            replacement: "if d != 0 { 1 / d } else { 0 }".to_owned(),
            description: "guard the divisor".to_owned(),
        });
    diag.derivation
        .push(DerivationStep::new(None, "denominator domain includes 0"));

    let rendered = render(&diag, "main.zed", src);
    assert!(rendered.contains("error[E0001]: division by zero"));
    assert!(rendered.contains("main.zed:1:5"));
    assert!(rendered.contains("^^^^^"));
    assert!(rendered.contains("----- zero divisor here"));
    assert!(rendered.contains("because:"));
    assert!(rendered.contains("1. [main.zed:1:5] literal `0` evaluates to zero"));
    assert!(rendered.contains("2. denominator domain includes 0"));
    assert!(rendered.contains("note: divisor is proved equal to 0"));
    assert!(rendered.contains("try: guard the divisor (`if d != 0 { 1 / d } else { 0 }`)"));

    // Warning and note constructors & display formatting.
    let warn = DiagDoc::warning(DiagCode("W0001"), span, "unused binding");
    assert_eq!(warn.severity.to_string(), "warning");
    assert_eq!(warn.code.to_string(), "W0001");
    assert_eq!(warn.code.as_ref(), "W0001");
    assert!(warn.code == "W0001");
    assert!(render(&warn, "main.zed", src).starts_with("warning[W0001]"));

    let note = DiagDoc::note("N0001", span, "extra context");
    assert_eq!(note.severity.to_string(), "note");
    assert!(render(&note, "main.zed", src).starts_with("note[N0001]"));
}

#[test]
fn utf8_column_aligned_carets_and_empty_eof_spans() {
    let mut sources = SourceMap::new();
    // `let αβ = 😀;` -> `let ` (4 bytes, cols 1..5), `αβ` (4 bytes: 4..8, cols 5..7),
    // ` = ` (3 bytes: 8..11, cols 7..10), `😀` (4 bytes: 11..15, col 10), `;` (byte 15, col 11).
    let f0 = sources.add_file("utf8.zed", "let αβ = 😀;\n").unwrap();
    let f_empty = sources.add_file("empty.zed", "").unwrap();

    let alpha_beta = Span::new(f0, BytePos(4), BytePos(8));
    let emoji = Span::new(f0, BytePos(11), BytePos(15));
    let eof_span = Span::new(f_empty, BytePos(0), BytePos(0));

    let doc = DiagDoc::error("E_UTF8", alpha_beta, "bad identifier `αβ`")
        .with_secondary_label(emoji, "assigned emoji here");
    let plain = render_plain(&doc, &sources);
    // `αβ` is 4 bytes but 2 scalar columns -> exactly `^^`, padded by 4 spaces!
    assert!(plain.contains("1 | let αβ = 😀;"));
    assert!(plain.contains("  |     ^^\n"));
    // `😀` is 4 bytes at display col 9 with 2-cell terminal width -> `--` padded by 9 spaces!
    assert!(plain.contains("  |          -- assigned emoji here"));

    // ANSI renderer stripped equals plain renderer byte-for-byte!
    let ansi = render_ansi(&doc, &sources);
    assert!(ansi.contains("\x1b["));
    assert_eq!(strip_ansi(&ansi), plain);

    // Empty file EOF span renders cleanly with a single caret and never panics.
    let eof_doc = DiagDoc::error("E_EOF", eof_span, "unexpected end of file")
        .with_primary_label(eof_span, "expected expression");
    let eof_rendered = render_plain(&eof_doc, &sources);
    assert!(eof_rendered.contains("empty.zed:1:1"));
    assert!(eof_rendered.contains("^ expected expression"));
}

#[test]
fn multiline_underlines_short_and_elided_and_overlapping_labels() {
    let mut sources = SourceMap::new();
    let src = "line1\nline2\nline3\nline4\nline5\nline6\nline7\nline8\nline9\nline10\n";
    let f = sources.add_file("multi.zed", src).unwrap();

    // Short 3-line span covering `line2\nline3\nli` (bytes 6..20).
    let short_span = Span::new(f, BytePos(6), BytePos(20));
    let overlap = Span::new(f, BytePos(6), BytePos(11));
    let short_doc = DiagDoc::error("E_MULTI_SHORT", short_span, "mismatched block")
        .with_secondary_label(overlap, "starts here");
    let short_out = render_plain(&short_doc, &sources);
    assert!(short_out.contains("2 | line2"));
    assert!(short_out.contains("3 | line3"));
    assert!(short_out.contains("4 | line4"));
    assert!(short_out.contains("----- starts here"));
    assert!(!short_out.contains("omitted"));

    // Half-open span ending right at `\n` (col 1 of line 2) stays on line 1.
    let exact_line1 = Span::new(f, BytePos(0), BytePos(6));
    let exact_doc = DiagDoc::error("E_LINE1", exact_line1, "bad line 1");
    let exact_out = render_plain(&exact_doc, &sources);
    assert!(exact_out.contains("1 | line1"));
    assert!(!exact_out.contains("2 | line2"));

    // Long 10-line span elides interior lines for bounded output.
    let long_span = Span::new(f, BytePos(0), BytePos(src.len() as u32 - 2));
    let long_doc = DiagDoc::error("E_MULTI_LONG", long_span, "huge block");
    let long_out = render_plain(&long_doc, &sources);
    assert!(long_out.contains("1 | line1"));
    assert!(long_out.contains("2 | line2"));
    assert!(long_out.contains("omitted"));
    assert!(long_out.contains("10 | line10"));
}

#[test]
fn repair_option_apply_and_error_cases() {
    let f0 = FileId(0);
    let f1 = FileId(1);
    let src = "let α = 1 + 2;";

    // Multi-edit coordinated repair (passed out of order; sorted internally).
    let repair = RepairOption::multi(
        "rename α and bump 2",
        vec![
            TextEdit {
                span: Span::new(f0, BytePos(13), BytePos(14)),
                replacement: "3".to_owned(),
            },
            TextEdit {
                span: Span::new(f0, BytePos(4), BytePos(6)),
                replacement: "beta".to_owned(),
            },
        ],
    );
    let patched = repair.apply(src, f0).unwrap();
    assert_eq!(patched, "let beta = 1 + 3;");

    // File mismatch.
    let bad_file = RepairOption::single(Span::new(f1, BytePos(0), BytePos(1)), "x", "wrong file");
    assert!(matches!(
        bad_file.apply(src, f0),
        Err(DiagError::FileMismatch { expected, found }) if expected == f0 && found == f1
    ));

    // Inverted span (constructed directly without Span::new) must fail, never corrupt bytes.
    let inverted = RepairOption::single(
        Span {
            file: f0,
            start: BytePos(10),
            end: BytePos(2),
        },
        "x",
        "inverted",
    );
    assert!(matches!(
        inverted.apply(src, f0),
        Err(DiagError::InvertedSpan { .. })
    ));

    // Out of bounds.
    let oob = RepairOption::single(Span::new(f0, BytePos(0), BytePos(999)), "x", "oob");
    assert!(matches!(
        oob.apply(src, f0),
        Err(DiagError::OutOfBounds { .. })
    ));

    // Invalid UTF-8 char boundary inside `α` (bytes 4..6).
    let mid_utf8 = RepairOption::single(Span::new(f0, BytePos(5), BytePos(6)), "x", "mid");
    assert!(matches!(
        mid_utf8.apply(src, f0),
        Err(DiagError::InvalidCharBoundary { .. })
    ));

    // Overlapping edits.
    let overlap = RepairOption::multi(
        "bad overlap",
        vec![
            TextEdit {
                span: Span::new(f0, BytePos(0), BytePos(4)),
                replacement: "a".to_owned(),
            },
            TextEdit {
                span: Span::new(f0, BytePos(2), BytePos(6)),
                replacement: "b".to_owned(),
            },
        ],
    );
    assert!(matches!(
        overlap.apply(src, f0),
        Err(DiagError::OverlappingEdits { .. })
    ));
}

#[test]
fn multi_repair_menu_json_escaping_and_synthetic_spans() {
    let mut sources = SourceMap::new();
    let f0 = sources.add_file("app.zed", "a + b\n").unwrap();
    let s1 = Span::new(f0, BytePos(0), BytePos(1));
    let s2 = Span::new(f0, BytePos(4), BytePos(5));

    let doc = DiagDoc::error(
        "E_JSON",
        s1,
        "quote \" slash \\ tab \t nl \n ctrl \x07 \x08 \x0c \r",
    )
    .with_secondary_label(s2, "rhs")
    .with_derivation_step(Some(s1), "lhs step")
    .with_derivation_step(Some(Span::synthetic()), "synthetic step")
    .with_note("plain note")
    .with_repair(RepairOption::multi("empty repair", vec![]))
    .with_repair(RepairOption::multi(
        "swap operands",
        vec![
            TextEdit {
                span: s1,
                replacement: "b".to_owned(),
            },
            TextEdit {
                span: s2,
                replacement: "a".to_owned(),
            },
            TextEdit {
                span: Span::synthetic(),
                replacement: "syn".to_owned(),
            },
        ],
    ));

    let plain = render_plain(&doc, &sources);
    assert!(plain.contains("try [1]: empty repair"));
    assert!(plain.contains("try [2]: swap operands (3 edits)"));
    assert!(plain.contains("at app.zed:1:1: `b`"));
    assert!(plain.contains("replace: `syn`"));

    let json = render_json(&doc, &sources);
    assert!(json.contains(r#""code":"E_JSON""#));
    assert!(json.contains(r#""severity":"error""#));
    assert!(json.contains(r#"quote \" slash \\ tab \t nl \n ctrl \u0007 \b \f \r"#));
    assert!(json.contains(r#""file":"app.zed""#));
    assert!(json.contains(r#""start_line":1,"start_col":1"#));
    assert!(json.contains(r#""span":null"#));
    assert!(json.contains(r#""notes":["plain note"]"#));

    let batch_json = render_json_batch(&[doc.clone(), doc.clone()], &sources);
    assert!(batch_json.starts_with('['));
    assert!(batch_json.ends_with(']'));
    assert!(batch_json.contains("},{"));

    let batch_plain = render_plain_batch(&[doc.clone(), doc.clone()], &sources);
    let batch_ansi = render_ansi_batch(&[doc.clone(), doc], &sources);
    assert_eq!(strip_ansi(&batch_ansi), batch_plain);

    // Single-file `render` remaps non-zero file IDs across labels, derivations, AND multi-edit repairs,
    // even when labels are synthetic.
    let f7 = FileId(7);
    let other_file_doc = DiagDoc::error("E_REMAP", Span::synthetic(), "x")
        .with_derivation_step(Some(Span::new(f7, BytePos(0), BytePos(1))), "step")
        .with_repair(RepairOption::multi(
            "two edits in f7",
            vec![
                TextEdit {
                    span: Span::new(f7, BytePos(0), BytePos(1)),
                    replacement: "a".to_owned(),
                },
                TextEdit {
                    span: Span::new(f7, BytePos(2), BytePos(3)),
                    replacement: "b".to_owned(),
                },
            ],
        ));
    let remapped = render(&other_file_doc, "remapped.zed", "z y\n");
    assert!(remapped.contains("1. [remapped.zed:1:1] step"));
    assert!(remapped.contains("at remapped.zed:1:1: `a`"));
    assert!(remapped.contains("at remapped.zed:1:3: `b`"));

    // Synthetic-only diagnostic renders cleanly in both plain and JSON without panicking.
    let syn_doc = DiagDoc::error("E_SYN", Span::synthetic(), "global failure");
    assert!(render_plain(&syn_doc, &sources).contains("error[E_SYN]: global failure"));
    assert!(render_json(&syn_doc, &sources).contains(r#""file":null"#));
    assert_eq!(Label::primary(s1, "p").style(), LabelStyle::Primary);
    assert_eq!(Label::secondary(s2, "s").style(), LabelStyle::Secondary);
}

#[test]
fn bag_sorts_deterministically_and_deduplicates() {
    let s1 = Span::new(FileId(0), BytePos(2), BytePos(4));
    let s2 = Span::new(FileId(0), BytePos(10), BytePos(12));
    let d1 = DiagDoc::error("E1", s1, "earlier");
    let d2 = DiagDoc::warning("W1", s1, "warning at same span");
    let d3 = DiagDoc::error("E2", s2, "later");

    let mut bag_a = DiagnosticBag::new();
    assert!(bag_a.is_empty());
    bag_a.push(d3.clone());
    bag_a.push(d1.clone());
    bag_a.push(d2.clone());
    bag_a.push(d1.clone()); // exact duplicate
    assert_eq!(bag_a.len(), 4);
    assert!(bag_a.has_errors());
    assert_eq!(bag_a.error_count(), 3);
    assert_eq!(bag_a.warning_count(), 1);
    assert_eq!(bag_a.as_slice().len(), 4);

    let mut bag_b = DiagBag::new();
    bag_b.extend_docs([d2, d1, d3]);

    let sorted_a = bag_a.into_sorted();
    let sorted_b = bag_b.into_sorted();
    assert_eq!(sorted_a, sorted_b);
    assert_eq!(sorted_a.len(), 3);
    assert_eq!(sorted_a[0].code, "E1");
    assert_eq!(sorted_a[1].code, "W1");
    assert_eq!(sorted_a[2].code, "E2");
    assert_eq!(
        DiagDoc {
            code: DiagCode("E0"),
            severity: Severity::Error,
            headline: String::new(),
            labels: Vec::new(),
            derivation: Vec::new(),
            notes: Vec::new(),
            repairs: Vec::new(),
            active_constraints: Vec::new(),
            target_blocker: None,
        }
        .primary_span(),
        None
    );
}

#[test]
fn terminal_safe_escaping_tab_alignment_and_all_12_bidi_controls() {
    let mut sources = SourceMap::new();
    // Tab expansion (4 spaces) + ANSI ESC + RLO bidi override + ZWSP + NBSP on one source line.
    let src = "\tlet\t\x1b[31m\u{202E}\u{200B}\u{A0}bad = 1;\n";
    let bad_start = src.find("bad").unwrap() as u32;
    let bad_span = Span::new(FileId(0), BytePos(bad_start), BytePos(bad_start + 3));
    let f0 = sources.add_file("dep\x1b[2K.zed", src).unwrap();
    let bad_span = Span::new(f0, bad_span.start, bad_span.end);

    let all_bidi = "\u{061C}\u{200E}\u{200F}\u{202A}\u{202B}\u{202C}\u{202D}\u{202E}\u{2066}\u{2067}\u{2068}\u{2069}\u{FEFF}";
    let doc = DiagDoc::error("E_SAFE", bad_span, format!("bad \x1b[31m{all_bidi}"))
        .with_primary_label(bad_span, "label \u{202E}ok")
        .with_note("note \x07\u{3000}end")
        .with_repair(RepairOption::single(bad_span, "x\x1b", "fix \t\u{200B}id"));
    let plain = render_plain(&doc, &sources);

    // Zero raw ESC, BEL, tab, or any Bidi_Control / ZWSP byte may escape into plain output!
    assert!(!plain.contains('\x1b'));
    assert!(!plain.contains('\t'));
    assert!(!plain.contains('\x07'));
    for ch in all_bidi.chars() {
        assert!(
            !plain.contains(ch),
            "raw bidi/zw char U+{:X} leaked",
            u32::from(ch)
        );
        assert!(plain.contains(&format!("\\u{{{:X}}}", u32::from(ch))));
    }
    assert!(plain.contains("dep\\u{1B}[2K.zed:1:"));
    assert!(plain.contains("note \\u{7}\\u{3000}end"));
    assert!(plain.contains("try: fix     \\u{200B}id (`x\\u{1B}`)"));

    // Verify exact display-column caret alignment under `bad` after tabs + escaped chars!
    let lines: Vec<&str> = plain.lines().collect();
    let src_line = lines.iter().find(|l| l.contains("1 |")).unwrap();
    let caret_line = lines.iter().find(|l| l.contains("^^^")).unwrap();
    let src_col = src_line.find("bad").unwrap();
    let caret_col = caret_line.find("^^^").unwrap();
    assert_eq!(src_col, caret_col);
}

#[test]
fn derivation_truncates_at_five_lines_except_for_cycles_and_long_lines_elide() {
    let mut sources = SourceMap::new();
    // 20 KB single line with multi-byte UTF-8 `α` straddling window boundaries.
    let mut long_line = "α".repeat(4_000);
    let target_start = long_line.len() as u32;
    long_line.push_str("TARGET_IDENT");
    let target_end = long_line.len() as u32;
    long_line.push_str(&"β".repeat(4_000));
    long_line.push('\n');
    let f0 = sources.add_file("min.zed", long_line).unwrap();
    let span = Span::new(f0, BytePos(target_start), BytePos(target_end));

    // 9-step non-cycle derivation truncates to last 5 steps + normative remainder line.
    let mut doc = DiagDoc::error("E_CHAIN", span, "type mismatch along binding chain");
    for i in 1..=9 {
        doc = doc.with_derivation_step(Some(span), format!("step {i}"));
    }
    let out = render_plain(&doc, &sources);
    assert!(
        out.len() < 1_000,
        "long line must be windowed, got {} bytes",
        out.len()
    );
    assert!(out.contains("..."));
    assert!(out.contains("TARGET_IDENT"));
    assert!(!out.contains("    4. "));
    assert!(out.contains("    5. "));
    assert!(out.contains("    9. "));
    assert!(out.contains("... (additional lines not shown: 4)"));

    // Exact caret alignment inside windowed multi-byte UTF-8 line!
    let src_line = out.lines().find(|l| l.contains("1 |")).unwrap();
    let caret_line = out.lines().find(|l| l.contains("^^^^^^^^^^^^")).unwrap();
    let src_chars = src_line[..src_line.find("TARGET_IDENT").unwrap()]
        .chars()
        .count();
    let caret_chars = caret_line[..caret_line.find("^^^^^^^^^^^^").unwrap()]
        .chars()
        .count();
    assert_eq!(src_chars, caret_chars);

    // Cycle exception: all 9 steps of a cycle diagnostic print in full!
    let mut cyc = DiagDoc::error("E_RES_CYCLE", span, "cyclic unit imports");
    for i in 1..=9 {
        cyc = cyc.with_derivation_step(None, format!("edge {i}"));
    }
    let cyc_out = render_plain(&cyc, &sources);
    assert!(cyc_out.contains("    1. edge 1"));
    assert!(cyc_out.contains("    9. edge 9"));
    assert!(!cyc_out.contains("additional lines not shown"));
}

#[test]
fn severity_remark_rendering_and_bag_isolation() {
    let mut sources = SourceMap::new();
    let f0 = sources
        .add_file("opt.zed", "sum(n: int, acc: int) -> int = acc;\n")
        .unwrap();
    let sp = Span::new(f0, BytePos(0), BytePos(3));

    assert_eq!(Severity::Remark.as_str(), "remark");
    assert_eq!(Severity::Remark.to_string(), "remark");

    let rem = DiagDoc::remark("R_OPT_TAILCALL", sp, "lowered 1 self-tail-call")
        .with_note("category: opt.tailcall");
    assert_eq!(rem.severity, Severity::Remark);

    let plain = render_plain(&rem, &sources);
    assert!(plain.starts_with("remark[R_OPT_TAILCALL]: lowered 1 self-tail-call"));
    assert!(plain.contains("note: category: opt.tailcall"));

    let ansi = render_ansi(&rem, &sources);
    assert!(ansi.contains("\x1b[36mremark[R_OPT_TAILCALL]"));
    assert_eq!(strip_ansi(&ansi), plain);

    let json = render_json(&rem, &sources);
    assert!(json.contains(r#""code":"R_OPT_TAILCALL""#));
    assert!(json.contains(r#""severity":"remark""#));

    // Remark-only DiagBag never triggers has_errors() or warning_count().
    let mut bag = DiagBag::new();
    bag.push(rem.clone());
    bag.push(rem.clone());
    assert!(!bag.has_errors());
    assert_eq!(bag.error_count(), 0);
    assert_eq!(bag.warning_count(), 0);
    assert_eq!(bag.remark_count(), 2);

    // Mixed bag counts errors, warnings, and remarks independently.
    bag.push(DiagDoc::warning("W_TEST", sp, "real warning"));
    bag.push(DiagDoc::note("N_TEST", sp, "plain note"));
    assert!(!bag.has_errors());
    assert_eq!(bag.error_count(), 0);
    assert_eq!(bag.warning_count(), 1);
    assert_eq!(bag.remark_count(), 2);

    let sorted = bag.into_sorted();
    assert_eq!(sorted.len(), 3);
    assert_eq!(sorted[0].severity, Severity::Warning);
    assert_eq!(sorted[1].severity, Severity::Note);
    assert_eq!(sorted[2].severity, Severity::Remark);
}
