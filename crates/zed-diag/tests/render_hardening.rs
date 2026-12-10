//! Multi-vendor audit hardening regressions for `zed-diag` (`A1-05`, `C1-09`,
//! `C1-01`, `A1-17`, `C1-02`, `A1-18`, `C1-05`, `A1-16`, `A1-19`, `A1-20`, `A1-27`).

use zed_diag::{
    CYCLE_CODES, DiagCode, DiagDoc, DiagnosticFixPlan, RepairOption, RepairSafety, lookup_rule,
    render_ansi, render_plain,
};
use zed_span::{BytePos, SourceMap, Span};

#[test]
fn c1_01_and_a1_17_long_line_secondary_windows_and_multiline_closing_focus() {
    // A1-17 / C1-01(1): 400-byte line with primary at [0, 1) and secondary `Z` at [350, 351)
    // must show BOTH tokens directly above their respective markers, never clamping onto `...`.
    let mut line = String::with_capacity(410);
    line.push('A');
    line.push_str(&"a".repeat(349));
    line.push('Z');
    line.push_str(&"b".repeat(49));
    line.push('\n');

    let mut sources = SourceMap::new();
    let f0 = sources.add_file_raw("wide.zed", line).unwrap();
    let p_span = Span::new(f0, BytePos(0), BytePos(1));
    let s_span = Span::new(f0, BytePos(350), BytePos(351));
    let doc = DiagDoc::error("E_WIDE", p_span, "wide line")
        .with_secondary_label(s_span, "far secondary Z");
    let rendered = render_plain(&doc, &sources);
    assert!(
        rendered.contains('Z'),
        "far token `Z` must be visible:\n{rendered}"
    );
    let rows: Vec<&str> = rendered.lines().collect();
    let z_src_idx = rows
        .iter()
        .position(|l| l.contains("1 |") && l.contains('Z'))
        .unwrap();
    let z_src = rows[z_src_idx];
    let z_mark = rows[z_src_idx + 1];
    assert!(z_mark.contains("- far secondary Z"));
    assert_eq!(z_src.find('Z'), z_mark.find('-'));

    // Labels sharing a single 160-byte window still render together under one source line.
    let near_span = Span::new(f0, BytePos(10), BytePos(15));
    let shared_doc = DiagDoc::error("E_NEAR", p_span, "near labels")
        .with_secondary_label(near_span, "near secondary");
    let shared_out = render_plain(&shared_doc, &sources);
    assert_eq!(
        shared_out.lines().filter(|l| l.contains("1 |")).count(),
        1,
        "nearby labels must share one window"
    );

    // Empty point span inside a long line (at offset 250 and at EOF).
    let pt_span = Span::new(f0, BytePos(250), BytePos(250));
    let eof_span = Span::new(f0, BytePos(400), BytePos(400));
    let pt_doc =
        DiagDoc::error("E_PT", pt_span, "point").with_secondary_label(eof_span, "eof point");
    let pt_out = render_plain(&pt_doc, &sources);
    assert!(pt_out.contains("^"));
    assert!(pt_out.contains("- eof point"));

    // C1-01(2): Closing line of a multi-line label ending at byte 250 on a 300-byte line
    // focuses on byte 250 (showing `END_TOK`) instead of byte 0.
    let mut multi_src = String::from("fn f() {\n");
    let line2_start = multi_src.len();
    multi_src.push_str(&"x".repeat(243));
    multi_src.push_str("END_TOK");
    let end_byte = multi_src.len();
    multi_src.push_str(&"y".repeat(50));
    multi_src.push('\n');
    let f1 = sources.add_file_raw("close.zed", multi_src).unwrap();
    let ml_span = Span::new(f1, BytePos(0), BytePos(end_byte as u32));
    let ml_doc = DiagDoc::error("E_ML", ml_span, "unclosed block").with_secondary_label(
        Span::new(
            f1,
            BytePos((line2_start + 5) as u32),
            BytePos((line2_start + 10) as u32),
        ),
        "early on line 2",
    );
    let ml_out = render_plain(&ml_doc, &sources);
    assert!(
        ml_out.contains("END_TOK"),
        "closing token END_TOK must be visible:\n{ml_out}"
    );
    assert!(ml_out.contains("early on line 2"));
}

#[test]
fn c1_02_a1_18_cycle_exception_uses_closed_codes_not_headline_substrings() {
    let mut sources = SourceMap::new();
    let f0 = sources.add_file_raw("cyc.zed", "recycle = 1;\n").unwrap();
    let sp = Span::new(f0, BytePos(0), BytePos(7));

    // Ordinary diagnostic whose headline contains `recycle` MUST still truncate at 5 steps!
    let mut ordinary = DiagDoc::error("E_UNRESOLVED_NAME", sp, "unknown name `recycle`");
    for i in 1..=6 {
        ordinary = ordinary.with_derivation_step(None, format!("step {i}"));
    }
    let ord_out = render_plain(&ordinary, &sources);
    assert!(!ord_out.contains("    1. step 1"));
    assert!(ord_out.contains("    2. step 2"));
    assert!(ord_out.contains("... (additional lines not shown: 1)"));

    // Cycle code with the exact same headline prints all 6 steps in full!
    for &code in &CYCLE_CODES {
        assert!(DiagCode(code).is_cycle_code());
    }
    assert!(!DiagCode("E_UNRESOLVED_NAME").is_cycle_code());
    let mut cycle_doc = DiagDoc::error("E_STAGE_CYCLE", sp, "unknown name `recycle`");
    for i in 1..=6 {
        cycle_doc = cycle_doc.with_derivation_step(None, format!("step {i}"));
    }
    let cyc_out = render_plain(&cycle_doc, &sources);
    assert!(cyc_out.contains("    1. step 1"));
    assert!(cyc_out.contains("    6. step 6"));
    assert!(!cyc_out.contains("additional lines not shown"));
}

#[test]
fn c1_05_a1_16_noncharacters_tags_variation_selectors_and_cjk_display_width() {
    let mut sources = SourceMap::new();
    // Noncharacters U+FDD0, U+FFFE, U+10FFFF + Tag U+E0061 + Cf U+206A + VS U+FE0F + CJK `界x` + combining mark.
    let src = "s = \"\u{FDD0}\u{FFFE}\u{10FFFF}\u{E0061}\u{206A}\u{FE0F}e\u{0301}\"; 界x = 1;\n";
    let x_pos = src.find("界x").unwrap() + '界'.len_utf8();
    let f0 = sources.add_file_raw("uni.zed", src).unwrap();
    let x_span = Span::new(f0, BytePos(x_pos as u32), BytePos((x_pos + 1) as u32));
    let doc = DiagDoc::error("E_UNI", x_span, "bad `x`");

    let plain = render_plain(&doc, &sources);
    let ansi = render_ansi(&doc, &sources);
    for (ch, esc) in [
        ('\u{FDD0}', "\\u{FDD0}"),
        ('\u{FFFE}', "\\u{FFFE}"),
        ('\u{10FFFF}', "\\u{10FFFF}"),
        ('\u{E0061}', "\\u{E0061}"),
        ('\u{206A}', "\\u{206A}"),
        ('\u{FE0F}', "\\u{FE0F}"),
    ] {
        assert!(
            !plain.contains(ch),
            "raw U+{:X} leaked in plain",
            u32::from(ch)
        );
        assert!(
            !ansi.contains(ch),
            "raw U+{:X} leaked in ansi",
            u32::from(ch)
        );
        assert!(plain.contains(esc), "missing {esc} in plain");
    }

    // Separate CJK alignment test: `界x` has header scalar col 2, but visual caret pad is 2 cells!
    let f1 = sources.add_file_raw("cjk.zed", "界x = 1;\n").unwrap();
    let cjk_x = Span::new(f1, BytePos(3), BytePos(4));
    let cjk_doc = DiagDoc::error("E_CJK", cjk_x, "after CJK");
    let cjk_plain = render_plain(&cjk_doc, &sources);
    assert!(cjk_plain.contains("cjk.zed:1:2"));
    assert!(cjk_plain.contains(" 1 | 界x = 1;\n"));
    assert!(
        cjk_plain.contains("   |   ^\n"),
        "caret must align at 2 cells:\n{cjk_plain}"
    );
}

#[test]
fn a1_05_c1_09_overlapping_multiline_labels_stay_linear() {
    let m = 40usize;
    let mut src = String::new();
    let mut line_starts = Vec::with_capacity(m);
    for i in 0..m {
        line_starts.push(src.len() as u32);
        src.push_str(&format!("v{i:02} = {i};\n"));
    }
    let mut sources = SourceMap::new();
    let f0 = sources.add_file_raw("overlap.zed", src.clone()).unwrap();
    let full = Span::new(f0, BytePos(0), BytePos((src.len() - 1) as u32));
    let mut doc = DiagDoc::error("E_OV", full, "overlapping spans");
    // Attach m file-spanning labels + m single-line labels (A1-05) + nested multi-line (C1-09).
    for &s in &line_starts {
        doc = doc.with_secondary_label(full, "spanning");
        doc = doc.with_secondary_label(Span::new(f0, BytePos(s), BytePos(s + 3)), "point");
        doc = doc.with_secondary_label(
            Span::new(f0, BytePos(s), BytePos((src.len() - 1) as u32)),
            "nested",
        );
    }
    let rendered = render_plain(&doc, &sources);
    let line_count = rendered.lines().count();
    // Bounded O(m) output: <= ~10 * m lines instead of Θ(m^2) (~3200+ lines at m=40).
    assert!(
        line_count < m * 12,
        "expected O(m) lines, got {line_count} for m={m}"
    );

    // Multi-byte line numbers (> 256 lines) exercise multi-pass radix event sorting.
    let mut big_src = String::new();
    for i in 0..300usize {
        big_src.push_str(&format!("l{i} = {i};\n"));
    }
    let f1 = sources.add_file_raw("big.zed", big_src.clone()).unwrap();
    let end_off = (big_src.len() - 4) as u32;
    let big_doc = DiagDoc::error(
        "E_BIG",
        Span::new(f1, BytePos(0), BytePos(end_off)),
        "spans 300 lines",
    )
    .with_secondary_label(
        Span::new(f1, BytePos(end_off), BytePos(end_off + 2)),
        "near end",
    );
    let big_out = render_plain(&big_doc, &sources);
    assert!(big_out.contains("300 |"));
    assert!(big_out.contains("near end"));
}

#[test]
fn a1_19_a1_20_a1_27_fix_plan_empty_repairs_dedup_headlines_and_nfc_catalog() {
    let mut sources = SourceMap::new();
    let f0 = sources.add_file_raw("p.zed", "x = 1;\n").unwrap();
    let sp = Span::new(f0, BytePos(0), BytePos(1));

    // A1-19: Empty-edit guidance option is NOT machine-applicable.
    let empty_opt = RepairOption::multi("guidance only", vec![]);
    assert!(!empty_opt.is_machine_applicable());
    let real_opt = RepairOption::single(sp, "y", "rename");
    assert!(real_opt.is_machine_applicable());

    let guidance_doc = DiagDoc::error("E_GUIDE", sp, "guidance").with_repair(empty_opt);
    let plan_empty =
        DiagnosticFixPlan::from_diagnostics(&[guidance_doc], RepairSafety::ProofWaiver);
    assert!(plan_empty.is_empty());
    assert_eq!(plan_empty.skipped_repairs, 0);
    assert_eq!(plan_empty.diagnostics_without_repairs, 1);

    // A1-20: Many repairs on one diagnostic share one deduplicated headline entry.
    let mut big_doc = DiagDoc::error("E_MANY_FIX", sp, "h".repeat(1024));
    for i in 0..16 {
        big_doc = big_doc.with_repair(RepairOption::single(
            sp,
            format!("v{i}"),
            format!("fix {i}"),
        ));
    }
    let plan = DiagnosticFixPlan::from_diagnostics(&[big_doc], RepairSafety::BehaviorPreserving);
    assert_eq!(plan.entries.len(), 16);
    for entry in &plan.entries {
        assert_eq!(entry.headline_index, 0);
        assert_eq!(plan.entry_headline(entry).len(), 1024);
    }
    let json = plan.render_json(&sources);
    assert!(json.contains("\"headline\":"));

    // A1-27: E_LEX_NON_NFC uses a valid ASCII binding + real NFD vs NFC string literal.
    let nfc_rule = lookup_rule("E_LEX_NON_NFC").unwrap();
    assert!(nfc_rule.bad_example.contains('\u{0301}'));
    assert!(nfc_rule.good_example.contains('\u{00e9}'));
    assert!(nfc_rule.bad_example.starts_with("label = \""));
    assert!(nfc_rule.good_example.starts_with("label = \""));
    let plain_rule = nfc_rule.render_plain();
    assert!(plain_rule.contains("bad:  label = \""));
    assert!(plain_rule.contains("good: label = \""));
}

#[test]
fn unicode_combining_width_caret_alignment() {
    let mut sources = SourceMap::new();

    // Hebrew point sheva (U+05B0, Mn): scalar col of `missing` is 12 (1-based),
    // while its visual display cell offset is 10 (`_s = "a"; ` = 10 cells).
    let hebrew_src = "_s = \"a\u{05B0}\"; missing\n";
    let miss_start = hebrew_src.find("missing").unwrap();
    let miss_end = miss_start + "missing".len();
    let f0 = sources.add_file_raw("sheva.zed", hebrew_src).unwrap();
    let sp0 = Span::new(f0, BytePos(miss_start as u32), BytePos(miss_end as u32));
    let doc0 = DiagDoc::error("E_RES_UNRESOLVED", sp0, "unresolved `missing`");
    let plain0 = render_plain(&doc0, &sources);
    assert!(
        plain0.contains("sheva.zed:1:12"),
        "header must keep 1-based UTF-8 scalar column 12:\n{plain0}"
    );
    assert!(
        plain0.contains(" 1 | _s = \"a\u{05B0}\"; missing\n"),
        "source line must preserve combining mark:\n{plain0}"
    );
    assert!(
        plain0.contains("   |           ^^^^^^^\n"),
        "caret must align at 10 visual cells (not shifted right by combining mark):\n{plain0}"
    );

    // Arabic, Devanagari, Thai, Enclosing mark, and printable Cf combining marks all have 0 cell width.
    let multi_src = "s = \"\u{05B0}\u{064B}\u{0600}\u{093C}\u{0941}\u{0E31}\u{20DD}\"; x\n";
    let x_pos = multi_src.find("; x").unwrap() + 2;
    let f1 = sources.add_file_raw("marks.zed", multi_src).unwrap();
    let sp1 = Span::new(f1, BytePos(x_pos as u32), BytePos((x_pos + 1) as u32));
    let doc1 = DiagDoc::error("E_MARKS", sp1, "after multi-script marks");
    let plain1 = render_plain(&doc1, &sources);
    // Visual cells before `x`: `s = ""; ` = 8 cells.
    assert!(
        plain1.contains("   |         ^\n"),
        "caret must align at 8 visual cells:\n{plain1}"
    );

    // Negative control: escaped terminal-unsafe zero-width Cf (U+200B -> `\u{200B}`, 8 ASCII cells)
    // MUST still advance visual column by its emitted escaped width (8), not 0!
    let esc_src = "\"\u{200B}\"x\n";
    let ex_pos = esc_src.find('x').unwrap();
    let f2 = sources.add_file_raw("esc.zed", esc_src).unwrap();
    let sp2 = Span::new(f2, BytePos(ex_pos as u32), BytePos((ex_pos + 1) as u32));
    let doc2 = DiagDoc::error("E_ESC", sp2, "after escaped control");
    let plain2 = render_plain(&doc2, &sources);
    assert!(plain2.contains(" 1 | \"\\u{200B}\"x\n"));
    // Visual cells before `x`: `"` (1) + `\u{200B}` (8) + `"` (1) = 10 cells.
    assert!(
        plain2.contains("   |           ^\n"),
        "escaped control must advance caret by emitted ASCII length (10):\n{plain2}"
    );
}

#[test]
fn inverted_multiline_span_renders_at_start_instead_of_dropping_label() {
    let mut sources = SourceMap::new();
    let src = "alpha\nbeta\ngamma\n";
    let file = sources.add_file_raw("inv.zed", src).unwrap();
    // Bypass `Span::new` with a manually constructed cross-line inverted span.
    let inverted = Span {
        file,
        start: BytePos(11), // line 3 ("gamma")
        end: BytePos(2),    // line 1 ("alpha")
    };
    let doc = DiagDoc::error("E_INV", inverted, "inverted span")
        .with_primary_label(inverted, "kept label");
    let plain = render_plain(&doc, &sources);
    assert!(
        plain.contains(" 3 | gamma\n"),
        "inverted span must still render its start line:\n{plain}"
    );
    assert!(
        plain.contains("^ kept label"),
        "inverted span must not silently drop its label message:\n{plain}"
    );
    assert!(zed_diag::lookup_rule("E_DOES_NOT_EXIST").is_none());
}
