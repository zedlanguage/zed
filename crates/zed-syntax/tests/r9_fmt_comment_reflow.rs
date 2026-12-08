//! Comprehensive unit & integration tests for Markdown-aware comment
//! auto-wrap + auto-unwrap in `CanonFmt` and the cursor-preserving
//! `reflow_comment_at_cursor` LSP API (`design/02-03 §5`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_span::FileId;
use zed_syntax::{
    CANON_LINE_WIDTH, CanonicalFormatError, SyntaxMode, format_source_canonical,
    format_source_canonical_with_mode, reflow_comment_at_cursor, reflow_comment_block,
    verify_formatted_ast_equality,
};

type TestRes = Result<(), Box<dyn Error>>;

fn canon_dot(src: &str) -> Result<String, Box<dyn Error>> {
    let first = format_source_canonical_with_mode(FileId(0), src, SyntaxMode::DotAssign)?;
    let second =
        format_source_canonical_with_mode(FileId(0), &first.formatted, SyntaxMode::DotAssign)?;
    assert!(!second.changed, "not idempotent:\n{}", first.formatted);
    assert_eq!(second.formatted, first.formatted);
    for (idx, line) in first.formatted.lines().enumerate() {
        assert!(
            !line.ends_with(' ') && !line.ends_with('\t'),
            "trailing whitespace on line {}: `{line}`",
            idx + 1
        );
    }
    Ok(first.formatted)
}

fn apply_edit(source: &str, start_line: usize, end_line: usize, replacement: &str) -> String {
    let lines: Vec<&str> = source.split('\n').collect();
    let mut out: Vec<&str> = Vec::new();
    out.extend_from_slice(&lines[..start_line]);
    out.push(replacement);
    out.extend_from_slice(&lines[end_line..]);
    out.join("\n")
}

#[test]
fn auto_wrap_and_auto_unwrap_prose_comments_at_110_cols() -> TestRes {
    let long_src = "\
/// This is a deliberately overlong documentation comment line that clearly exceeds one hundred and ten columns and must wrap cleanly across multiple lines while collapsing   extra   spaces.
// Short ragged
// comment lines
// that unwrap together.
//! Module doc line one
//! and module doc line two.
f(x: int) -> int = x + 1;
";
    let out = canon_dot(long_src)?;
    for line in out.lines() {
        assert!(
            line.chars().count() <= CANON_LINE_WIDTH,
            "over 110: `{line}`"
        );
    }
    assert!(
        out.contains("/// This is a deliberately overlong documentation comment line"),
        "{out}"
    );
    assert!(out.contains("collapsing extra spaces."), "{out}");
    assert!(
        out.contains("// Short ragged comment lines that unwrap together.\n"),
        "{out}"
    );
    assert!(
        out.contains("//! Module doc line one and module doc line two.\n"),
        "{out}"
    );
    // Never merged `///`, `//`, or `//!` together:
    assert_eq!(out.lines().filter(|l| l.starts_with("///")).count(), 2);
    assert_eq!(out.lines().filter(|l| l.starts_with("// ")).count(), 1);
    assert_eq!(out.lines().filter(|l| l.starts_with("//!")).count(), 1);
    Ok(())
}

#[test]
fn preserves_blank_comment_lines_source_blanks_trailing_and_banners() -> TestRes {
    let src = concat!(
        "// Paragraph one line A\n",
        "// line B\n",
        "//   \n",
        "// Paragraph two line A\n",
        "// line B\n",
        "\n",
        "// Separate after blank source line\n",
        "// continues here.\n",
        "//// ======== SECTION BANNER ========\n",
        "/// Doc line\n",
        "// Regular line directly after doc\n",
        "f(x: int) -> int {\n",
        "  a = x + 1;  // trailing comment never merges\n",
        "  // leading comment below trailing\n",
        "  // unwraps only with itself\n",
        "  /* block comment stays\n",
        "     completely   verbatim */\n",
        "  a\n",
        "}\n",
    );
    let out = canon_dot(src)?;
    assert!(
        out.contains("// Paragraph one line A line B\n//\n// Paragraph two line A line B\n\n// Separate after blank source line continues here.\n"),
        "{out}"
    );
    assert!(
        out.contains("//// ======== SECTION BANNER ========\n"),
        "{out}"
    );
    assert!(
        out.contains("/// Doc line\n// Regular line directly after doc\n"),
        "{out}"
    );
    assert!(
        out.contains("  a = x + 1;  // trailing comment never merges\n  // leading comment below trailing unwraps only with itself\n"),
        "{out}"
    );
    assert!(
        out.contains("/* block comment stays\n     completely   verbatim */"),
        "{out}"
    );
    Ok(())
}

#[test]
fn preserves_fenced_code_display_math_headings_tables_and_indented_code() -> TestRes {
    let src = "\
/// # Overview Heading
///
/// Prose line one
/// and prose line two with #notFound atom.
///
/// ```zed
///   let_raw = 1   +   2;
///
///     deep_indent(  a,  b  )
/// ```
///
/// ~~~text
///   tilde   fence   preserved
/// ~~~
///
/// $$ E = m c^2 $$
///
/// $$
///   \\sum_{i=1}^{n}   i  =  \\frac{n(n+1)}{2}
/// $$
///
/// ---
///
/// | Col A |   Col B |
/// |-------|---------|
/// | 1     |     2   |
///
///     indented_code_line_1(  x  )
///
///     indented_code_line_2(  y  )
///
/// Closing prose line one
/// and line two.
f(x: int) -> int = x;
";
    let out = canon_dot(src)?;
    assert!(out.contains("/// # Overview Heading\n///\n"), "{out}");
    assert!(
        out.contains("/// Prose line one and prose line two with #notFound atom.\n"),
        "{out}"
    );
    assert!(
        out.contains(
            "/// ```zed\n///   let_raw = 1   +   2;\n///\n///     deep_indent(  a,  b  )\n/// ```\n"
        ),
        "{out}"
    );
    assert!(
        out.contains("/// ~~~text\n///   tilde   fence   preserved\n/// ~~~\n"),
        "{out}"
    );
    assert!(out.contains("/// $$ E = m c^2 $$\n"), "{out}");
    assert!(
        out.contains("/// $$\n///   \\sum_{i=1}^{n}   i  =  \\frac{n(n+1)}{2}\n/// $$\n"),
        "{out}"
    );
    assert!(out.contains("/// ---\n"), "{out}");
    assert!(
        out.contains("/// | Col A |   Col B |\n/// |-------|---------|\n/// | 1     |     2   |\n"),
        "{out}"
    );
    assert!(
        out.contains(
            "///     indented_code_line_1(  x  )\n///\n///     indented_code_line_2(  y  )\n"
        ),
        "{out}"
    );
    assert!(
        out.contains("/// Closing prose line one and line two.\n"),
        "{out}"
    );
    Ok(())
}

#[test]
fn list_items_and_blockquotes_reflow_with_hanging_indent_and_boundaries() -> TestRes {
    let src = "\
/// ## Params
/// - [xs]: input sequence containing many elements that should wrap cleanly across lines with an exact two-space hanging indent for every continuation row of this bullet item.
/// - [#outOfBounds]: returned when
///   index exceeds bounds.
/// 1. First numbered step that also exceeds one hundred and ten columns so its wrapped continuation aligns cleanly under the three-column marker width.
/// 10. Tenth numbered step
///     unwraps cleanly.
///
/// > Quoted paragraph line one that is intentionally long enough to wrap inside the blockquote while keeping every wrapped line strictly inside the single-level quote marker.
/// > continuation line.
/// >
/// > Second quoted paragraph.
/// > > Nested quote line one
/// > > and line two.
f(xs: [int]) -> int = xs.len();
";
    let out = canon_dot(src)?;
    for line in out.lines() {
        assert!(
            line.chars().count() <= CANON_LINE_WIDTH,
            "over 110: `{line}`"
        );
    }
    assert!(out.contains("/// - [xs]: input sequence"), "{out}");
    assert!(
        out.contains("\n///   "),
        "missing 2-space hanging indent:\n{out}"
    );
    assert!(
        out.contains("/// - [#outOfBounds]: returned when index exceeds bounds.\n"),
        "{out}"
    );
    assert!(out.contains("/// 1. First numbered step"), "{out}");
    assert!(
        out.contains("\n///    "),
        "missing 3-space ordered hanging indent:\n{out}"
    );
    assert!(
        out.contains("/// 10. Tenth numbered step unwraps cleanly.\n"),
        "{out}"
    );
    assert!(out.contains("/// > Quoted paragraph"), "{out}");
    assert!(
        out.contains("/// >\n/// > Second quoted paragraph.\n"),
        "{out}"
    );
    assert!(
        out.contains("/// > > Nested quote line one and line two.\n"),
        "{out}"
    );
    Ok(())
}

#[test]
fn inline_atomic_spans_overlong_urls_and_markdown_triggers_stay_idempotent() -> TestRes {
    let src = "\
/// Inline spans like `foo(a, b)` and ``a `b` c`` and $x + y$ and [Point.dist] and [guide](https://example.com/a/b/c) and [ref][target] stay intact with `x  y` spaces preserved.
/// Single overlong token https://example.com/very/long/unbreakable/url/path/that/exceeds/one/hundred/and/ten/columns/by/itself/completely follows prefix.
/// Avoid starting wrapped continuation lines with markdown triggers such as forty fifty sixty seventy eighty - 1 or alpha beta gamma delta epsilon 1. item or foo bar baz qux # heading or a b c d > quote or x y z w --- rule.
/// Currency $5 and $10 or unclosed `backtick or unclosed $math or [long plain bracketed note with many words exceeding forty characters in length] wrap normally without stalling.
f(x: int) -> int = x;
";
    let out = canon_dot(src)?;
    assert!(out.contains("`foo(a, b)`"), "{out}");
    assert!(out.contains("``a `b` c``"), "{out}");
    assert!(out.contains("$x + y$"), "{out}");
    assert!(out.contains("[guide](https://example.com/a/b/c)"), "{out}");
    assert!(out.contains("[ref][target]"), "{out}");
    assert!(out.contains("`x  y`"), "{out}");
    assert!(
        out.contains("\n/// https://example.com/very/long/unbreakable/url/path/that/exceeds/one/hundred/and/ten/columns/by/itself/completely\n"),
        "{out}"
    );
    // Verify no wrapped continuation line starts with a bare trigger `- `, `1. `, `# `, `> `, `---`
    for line in out.lines().skip(1) {
        let body = line.strip_prefix("/// ").unwrap_or("");
        assert!(!body.starts_with("- "), "trigger leaked: `{line}`");
        assert!(!body.starts_with("1. "), "trigger leaked: `{line}`");
        assert!(!body.starts_with("# "), "trigger leaked: `{line}`");
        assert!(!body.starts_with("> "), "trigger leaked: `{line}`");
        assert!(!body.starts_with("---"), "trigger leaked: `{line}`");
    }
    Ok(())
}

#[test]
fn deeply_indented_comments_respect_110_col_budget_and_floor() -> TestRes {
    let src = "\
f(a: bool, b: bool, c: bool) -> int {
  if a {
    if b {
      if c {
        // Deeply nested comment line that must wrap accounting for the eight spaces of block indentation so total rendered width stays at most one hundred and ten columns.
        1
      } else {
        2
      }
    } else {
      3
    }
  } else {
    4
  }
}
";
    let out = canon_dot(src)?;
    for line in out.lines() {
        assert!(
            line.chars().count() <= CANON_LINE_WIDTH,
            "over 110: `{line}`"
        );
    }
    assert!(
        out.contains("        // Deeply nested comment line"),
        "{out}"
    );
    assert_eq!(
        out.lines()
            .filter(|l| l.trim_start().starts_with("//"))
            .count(),
        2
    );

    // Direct 20-column minimum floor check on extreme indentation (`indent = 100`).
    let floor_lines = reflow_comment_block(
        "///",
        &["alpha beta gamma delta epsilon zeta"],
        100,
        CANON_LINE_WIDTH,
    );
    assert!(floor_lines.len() >= 2, "{floor_lines:?}");
    for line in &floor_lines {
        assert!(line.chars().count() <= 4 + 20, "floor violated: `{line}`");
    }
    Ok(())
}

#[test]
fn verify_anchor_check_allows_reflow_and_rejects_corruption_or_relocation() -> TestRes {
    let orig = "/// line one\n/// line two\nf(x: int) = x;\n";
    let reflowed = "/// line one line two\nf(x: int) = x;\n";
    verify_formatted_ast_equality(FileId(0), orig, reflowed)?;

    // Word mutation rejected:
    let mutated = "/// line one line three\nf(x: int) = x;\n";
    assert!(matches!(
        verify_formatted_ast_equality(FileId(0), orig, mutated),
        Err(CanonicalFormatError::CommentRelocated { .. })
    ));
    // Prefix kind change (`///` -> `//`) rejected:
    let wrong_kind = "// line one line two\nf(x: int) = x;\n";
    assert!(matches!(
        verify_formatted_ast_equality(FileId(0), orig, wrong_kind),
        Err(CanonicalFormatError::CommentRelocated { .. })
    ));
    // Comment moved across token rejected:
    let moved = "f(x: int) = x;\n/// line one line two\n";
    assert!(matches!(
        verify_formatted_ast_equality(FileId(0), orig, moved),
        Err(CanonicalFormatError::CommentRelocated { .. })
    ));
    // Blank-only comment moved across token rejected:
    let blank_orig = "//\nf(x: int) = x;\n";
    let blank_moved = "f(x: int) = x;\n//\n";
    assert!(matches!(
        verify_formatted_ast_equality(FileId(0), blank_orig, blank_moved),
        Err(CanonicalFormatError::CommentRelocated { .. })
    ));
    // Blockquote depth change rejected, while blockquote unwrap is accepted:
    let bq_orig = "/// > quote a\n/// > quote b\nf(x: int) = x;\n";
    let bq_unwrap = "/// > quote a quote b\nf(x: int) = x;\n";
    verify_formatted_ast_equality(FileId(0), bq_orig, bq_unwrap)?;
    let bq_flat = "/// quote a quote b\nf(x: int) = x;\n";
    assert!(matches!(
        verify_formatted_ast_equality(FileId(0), bq_orig, bq_flat),
        Err(CanonicalFormatError::CommentRelocated { .. })
    ));
    let bq_deeper = "/// > > quote a quote b\nf(x: int) = x;\n";
    assert!(matches!(
        verify_formatted_ast_equality(FileId(0), bq_orig, bq_deeper),
        Err(CanonicalFormatError::CommentRelocated { .. })
    ));
    // Legacy mode also works cleanly:
    let leg = format_source_canonical(FileId(0), "/// a\n/// b\nf(x) = x;\n")?;
    assert_eq!(leg.formatted, "/// a b\nf(x) = x;\n");
    Ok(())
}

#[test]
fn cursor_reflow_handles_typing_wrapping_unwrapping_and_deletion() -> TestRes {
    // 1. Typing causes wrap -> cursor follows mid-word onto line 2.
    let src_wrap = "// alpha beta gamma delta\nx = 1;\n";
    // cursor at `del|ta` (col 23 on line 0); max_width = 20 forces `delta` onto line 1.
    let ed = reflow_comment_at_cursor(src_wrap, 0, 23, 20).ok_or("expected wrap edit")?;
    assert_eq!((ed.start_line, ed.end_line_exclusive), (0, 1));
    assert_eq!(ed.replacement, "// alpha beta gamma\n// delta");
    assert_eq!((ed.new_cursor_line, ed.new_cursor_col), (1, 6)); // `// del|ta`

    // 2. Deleting words on line 2 causes unwrap onto line 1 -> cursor follows onto line 0.
    let src_unwrap = "  /// first part\n  /// shor\n  x = 1;\n";
    // cursor at `  /// sh|or` -> line 1, col 8
    let ed2 = reflow_comment_at_cursor(src_unwrap, 1, 8, 110).ok_or("expected unwrap edit")?;
    assert_eq!((ed2.start_line, ed2.end_line_exclusive), (0, 2));
    assert_eq!(ed2.replacement, "  /// first part shor");
    assert_eq!((ed2.new_cursor_line, ed2.new_cursor_col), (0, 19)); // `  /// first part sh|or`

    // 3. Backspace/Delete leaving double space around cursor (`// alpha | gamma`).
    let src_del = "// alpha  gamma\n";
    let ed3 = reflow_comment_at_cursor(src_del, 0, 9, 110).ok_or("expected space collapse edit")?;
    assert_eq!(ed3.replacement, "// alpha gamma");
    assert_eq!((ed3.new_cursor_line, ed3.new_cursor_col), (0, 9)); // `// alpha |gamma`

    // 4. Backspace deleting first word leaving leading space (`//  |world`).
    let src_lead = "//  world\n";
    let ed4 = reflow_comment_at_cursor(src_lead, 0, 4, 110).ok_or("expected leading collapse")?;
    assert_eq!(ed4.replacement, "// world");
    assert_eq!((ed4.new_cursor_line, ed4.new_cursor_col), (0, 3)); // `// |world`

    // 5. Typing space right at wrap boundary (`// alpha beta gamma |delta`) -> lands before `delta` on line 2.
    let src_sp = "// alpha beta gamma delta\n";
    let ed5 = reflow_comment_at_cursor(src_sp, 0, 20, 24).ok_or("expected space wrap edit")?;
    assert_eq!(ed5.replacement, "// alpha beta gamma\n// delta");
    assert_eq!((ed5.new_cursor_line, ed5.new_cursor_col), (1, 3)); // `// |delta`

    // 6. Unicode scalar columns preserved accurately.
    let src_uni = "// naïve résumé\n// αβγδ\n";
    let ed6 = reflow_comment_at_cursor(src_uni, 1, 5, 110).ok_or("expected unicode edit")?;
    let patched = apply_edit(
        src_uni,
        ed6.start_line,
        ed6.end_line_exclusive,
        &ed6.replacement,
    );
    assert_eq!(patched, "// naïve résumé αβγδ\n");
    assert_eq!((ed6.new_cursor_line, ed6.new_cursor_col), (0, 18)); // `// naïve résumé αβ|γδ`
    Ok(())
}

#[test]
fn cursor_reflow_handles_lists_blockquotes_and_non_editable_returns_none() -> TestRes {
    // List item cursor inside text and inside marker:
    let src_list = "/// - [xs]: first part\n///   second part\n";
    let ed_txt = reflow_comment_at_cursor(src_list, 1, 9, 110).ok_or("expected list unwrap")?;
    assert_eq!(ed_txt.replacement, "/// - [xs]: first part second part");
    assert_eq!((ed_txt.new_cursor_line, ed_txt.new_cursor_col), (0, 26)); // `... sec|ond part`

    let ed_m =
        reflow_comment_at_cursor(src_list, 0, 5, 110).ok_or("expected list unwrap marker")?;
    assert_eq!((ed_m.new_cursor_line, ed_m.new_cursor_col), (0, 5));

    // Blockquote cursor:
    let src_q = "/// > quoted alpha\n/// > beta\n";
    let ed_q = reflow_comment_at_cursor(src_q, 1, 8, 110).ok_or("expected quote unwrap")?;
    assert_eq!(ed_q.replacement, "/// > quoted alpha beta");
    assert_eq!((ed_q.new_cursor_line, ed_q.new_cursor_col), (0, 21)); // `/// > quoted alpha be|ta`

    // Non-reflowable / already-canonical positions MUST return None:
    let mixed = "\
f(x: int) = x;  // trailing comment
/// # Heading
///
/// ```zed
///   code_in_fence(1)
/// ```
/// $$
///   x + y
/// $$
/// | a | b |
/// ---
///
///     indented_code
///
/// Already canonical single line.
//// banner
";
    for line in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 99] {
        assert!(
            reflow_comment_at_cursor(mixed, line, 6, 110).is_none(),
            "expected None on line {line}"
        );
    }
    Ok(())
}

#[test]
fn inline_span_edge_cases_and_exact_boundary_triggers_are_idempotent() -> TestRes {
    // Exercise math escapes, invalid math delimiters, link escapes, nested
    // brackets/parens, backticks inside link labels, and internal ws collapse.
    let tricky = concat!(
        "See $x   +   y$ and $a \\$ b$ and $$not_inline$$ and $ spaced$ ",
        "and $end $ and $5$6 plus [two  words](https://e.co/p(q)\\)) ",
        "and [a \\[ b][ref] and [`fn`](https://e.co) and [a [b]][r] ",
        "and [] and [unclosed and [x](unclosed tail."
    );
    let wrapped = reflow_comment_block("///", &[tricky], 0, 52);
    let joined_bodies: Vec<&str> = wrapped
        .iter()
        .map(|l| l.strip_prefix("/// ").unwrap_or(""))
        .collect();
    let wrapped2 = reflow_comment_block("///", &joined_bodies, 0, 52);
    assert_eq!(wrapped, wrapped2, "tricky inline spans not idempotent");
    let joined = wrapped.join("\n");
    assert!(joined.contains("$x + y$"), "{joined}");
    assert!(joined.contains("$a \\$ b$"), "{joined}");
    assert!(
        joined.contains("[two words](https://e.co/p(q)\\))"),
        "{joined}"
    );
    assert!(joined.contains("[`fn`](https://e.co)"), "{joined}");

    // Every Markdown block-trigger landing right at the wrap boundary stays
    // idempotent with both `cur.len() >= 2` carry-down and `cur.len() == 1`.
    for trig in [
        "-", "*", "+", ">", "|col", "```x", "~~~x", "$$x", "##", "---", "1.", "2)",
    ] {
        let multi = format!("alpha beta gammasxy {trig} tail");
        let r1 = reflow_comment_block("///", &[&multi], 0, 24);
        assert!(r1.len() >= 2, "expected wrap for trig={trig}: {r1:?}");
        assert!(
            !r1[1].strip_prefix("/// ").unwrap_or("").starts_with(trig),
            "trigger leaked to line 2 for trig={trig}: {r1:?}"
        );
        let b1: Vec<&str> = r1
            .iter()
            .map(|l| l.strip_prefix("/// ").unwrap_or(""))
            .collect();
        assert_eq!(r1, reflow_comment_block("///", &b1, 0, 24), "trig={trig}");

        let single = format!("superlongsinglewordtoken {trig} tail");
        let s1 = reflow_comment_block("///", &[&single], 0, 24);
        let sb1: Vec<&str> = s1
            .iter()
            .map(|l| l.strip_prefix("/// ").unwrap_or(""))
            .collect();
        assert_eq!(
            s1,
            reflow_comment_block("///", &sb1, 0, 24),
            "single={trig}"
        );
    }
    // Empty list item text hits empty-token path cleanly:
    assert_eq!(reflow_comment_block("///", &["- "], 0, 40), vec!["/// -"]);
    Ok(())
}

#[test]
fn mixed_prefix_dangling_anchor_len_mismatch_and_cursor_boundaries() -> TestRes {
    // Mixed-prefix dangling and EOF comments exercise non-blank adjacency.
    let src = "f() -> int {\n  1\n  // d1\n  /// d2\n}\n// eof1\n/// eof2\n";
    let out = canon_dot(src)?;
    assert!(out.contains("  // d1\n  /// d2\n}"), "{out}");
    assert!(out.contains("// eof1\n/// eof2\n"), "{out}");

    // Word-count mismatch negative controls (both extra word and missing word):
    let base = "/// alpha beta\nf(x: int) = x;\n";
    let extra = "/// alpha beta gamma\nf(x: int) = x;\n";
    let short = "/// alpha\nf(x: int) = x;\n";
    assert!(matches!(
        verify_formatted_ast_equality(FileId(0), base, extra),
        Err(CanonicalFormatError::CommentRelocated { .. })
    ));
    assert!(matches!(
        verify_formatted_ast_equality(FileId(0), base, short),
        Err(CanonicalFormatError::CommentRelocated { .. })
    ));

    // Cursor at col 0 (non_ws_before == 0), past EOL, and on line 0 of unwrap:
    let ed_zero =
        reflow_comment_at_cursor("//  alpha  beta\n", 0, 0, 110).ok_or("expected col-0 edit")?;
    assert_eq!(ed_zero.replacement, "// alpha beta");
    assert_eq!((ed_zero.new_cursor_line, ed_zero.new_cursor_col), (0, 3));

    let ed_past =
        reflow_comment_at_cursor("// alpha  beta\n", 0, 99, 110).ok_or("expected past-eol edit")?;
    assert_eq!(ed_past.replacement, "// alpha beta");
    assert_eq!((ed_past.new_cursor_line, ed_past.new_cursor_col), (0, 13));

    let ed_line0 = reflow_comment_at_cursor("// alpha\n// beta\n", 0, 6, 110)
        .ok_or("expected line0 unwrap edit")?;
    assert_eq!(ed_line0.replacement, "// alpha beta");
    assert_eq!((ed_line0.new_cursor_line, ed_line0.new_cursor_col), (0, 6));
    Ok(())
}

#[test]
fn round2_p0_1_operators_starting_with_gt_do_not_corrupt_or_fail_anchor() -> TestRes {
    // 110-col wrap landing directly on `>= 0` must succeed and remain verbatim.
    let wrap_ge = concat!(
        "/// Note that x is valid whenever the invariant holds for every single index in their buffer and we check xx >= 0 before indexing.\n",
        "f(x: int) -> int = x;\n",
    );
    let out_ge = canon_dot(wrap_ge)?;
    assert!(out_ge.contains(">= 0"), "{out_ge}");
    assert!(!out_ge.contains("> = 0"), "{out_ge}");

    // Standalone `>=`, `>>`, `>0`, `>foo` stay prose; `> ` / `>\t` stay blockquotes.
    let ops = concat!(
        "// >= 0 is required\n",
        "// >> shift by 1\n",
        "// >0 positive\n",
        "// >foo label\n",
        "/// >\tquoted after tab\n",
        "/// >\tsecond line\n",
        "f(x: int) -> int = x;\n",
    );
    let out_ops = canon_dot(ops)?;
    assert!(
        out_ops.contains("// >= 0 is required >> shift by 1 >0 positive >foo label\n"),
        "{out_ops}"
    );
    assert!(
        out_ops.contains("/// > quoted after tab second line\n"),
        "{out_ops}"
    );
    Ok(())
}

#[test]
fn round2_p0_2_p0_3_adjacent_triggers_unclosed_spans_and_list_marker_cursor() -> TestRes {
    // P0-2: adjacent Markdown triggers at wrap boundaries stay strictly idempotent.
    for body in [
        "alpha beta gammas + - tail word",
        "alpha beta gammas 1. - tail word",
        "alpha beta gammas # * tail word",
        "alpha beta gammas = = = tail word",
        "alpha beta gammas layer L0 tail",
    ] {
        let r1 = reflow_comment_block("///", &[body], 0, 24);
        let b1: Vec<&str> = r1
            .iter()
            .map(|l| l.strip_prefix("/// ").unwrap_or(""))
            .collect();
        assert_eq!(r1, reflow_comment_block("///", &b1, 0, 24), "body={body}");
    }
    let adj_src = concat!(
        "/// This sentence intentionally fills ninety six columns before placing two adjacent triggers right here + - continuing with extra words that force wrapping past one hundred ten columns.\n",
        "/// Another sentence intentionally fills ninety six columns before placing numbered and bullet triggers here 1. - continuing with extra words that force wrapping past one hundred ten columns.\n",
        "f(x: int) -> int = x;\n",
    );
    let adj_out = canon_dot(adj_src)?;
    assert!(adj_out.contains("+ -"), "{adj_out}");
    assert!(adj_out.contains("1. -"), "{adj_out}");

    // P0-3: unmatched multi-backtick runs, backtick-protected `]`, and nested long `[...]`.
    let edge = "```unclosed `code` [a `]` b](https://e.co) [[[aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa b]]] [[[[ [x](";
    let e1 = reflow_comment_block("///", &[edge], 0, 50);
    let eb1: Vec<&str> = e1
        .iter()
        .map(|l| l.strip_prefix("/// ").unwrap_or(""))
        .collect();
    assert_eq!(e1, reflow_comment_block("///", &eb1, 0, 50));
    assert!(e1.join("\n").contains("[a `]` b](https://e.co)"));

    // Minor edge fix: marker-only trailing space clamped to EOL & missing-space shift.
    let ed_only =
        reflow_comment_at_cursor("/// - \n", 0, 6, 110).ok_or("expected marker-only trim")?;
    assert_eq!(ed_only.replacement, "/// -");
    assert_eq!((ed_only.new_cursor_line, ed_only.new_cursor_col), (0, 5));

    let ed_nosp = reflow_comment_at_cursor("///- [xs]: a\n///  b\n", 0, 5, 110)
        .ok_or("expected missing-space list edit")?;
    assert_eq!(ed_nosp.replacement, "/// - [xs]: a b");
    assert_eq!((ed_nosp.new_cursor_line, ed_nosp.new_cursor_col), (0, 6));

    let ed_pfx = reflow_comment_at_cursor("///- [xs]: a\n///  b\n", 0, 2, 110)
        .ok_or("expected prefix-pinned list edit")?;
    assert_eq!((ed_pfx.new_cursor_line, ed_pfx.new_cursor_col), (0, 2));
    Ok(())
}
