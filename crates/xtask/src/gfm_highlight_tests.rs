//! Unit tests for the GFM-safe Zed syntax highlighter (`crate::gfm_highlight`).

#![forbid(unsafe_code)]

use crate::gfm_highlight::{
    convert_markdown_zed_blocks, format_zed_gfm_block, highlight_zed_gfm_inner, run_highlight_gfm,
};
use crate::gfm_width::{
    MAX_GFM_ZED_LINE_WIDTH, validate_markdown_zed_line_widths, visible_gfm_html_width,
};
use crate::mathjax::{check_repo_mathjax, validate_markdown_mathjax};

#[test]
fn highlights_keywords_types_atoms_annotations_comments_and_escapes() {
    let src = "\
// Line comment with if int #atom
//> watch probe x < y
/* nested /* block */ comment */
@memoized
fib(n: int) -> int | #err = {
  s = \"if int // not a comment \\\"quoted\\\"\";
  t = \"\"\"triple if \\\" quote\"\"\";
  v = acc.type;
  acc' = n < 2 && n > 0;
  if acc' { 1 } else { #err }
};
";
    let html = highlight_zed_gfm_inner(src);
    assert!(html.contains("<i>// Line comment with if int #atom</i>"));
    assert!(html.contains("<i><b>//&gt; watch probe x &lt; y</b></i>"));
    assert!(html.contains("<i>/* nested /* block */ comment */</i>"));
    assert!(html.contains("<b><i>@memoized</i></b>"));
    assert!(html.contains("<b>int</b>"));
    assert!(html.contains("<b>#err</b>"));
    assert!(html.contains("\"if int // not a comment \\\"quoted\\\"\""));
    assert!(html.contains("\"\"\"triple if \\\" quote\"\"\""));
    assert!(html.contains("acc.type"));
    assert!(!html.contains("acc.<b>type</b>"));
    assert!(html.contains("n &lt; 2 &amp;&amp; n &gt; 0"));
    assert!(html.contains("<b>if</b> acc' { 1 } <b>else</b> { <b>#err</b> }"));
}

#[test]
fn handles_unterminated_literals_and_block_comments_safely() {
    assert_eq!(highlight_zed_gfm_inner("/* unclosed"), "<i>/* unclosed</i>");
    assert_eq!(highlight_zed_gfm_inner("\"unclosed"), "\"unclosed");
    assert_eq!(highlight_zed_gfm_inner("\"\"\"unclosed"), "\"\"\"unclosed");
    let blk = format_zed_gfm_block("pub x: f64 = 1.0;\n");
    assert_eq!(
        blk,
        "<pre><code><b>pub</b> x: <b>f64</b> = 1.0;</code></pre>\n"
    );
}

#[test]
fn converts_zed_fences_idempotently_and_passes_mathjax_and_table_checks() {
    let md = "\
# Demo

```zed
// Cost: $O(n)$ with | union type
main() -> int | #err = { x = 1; x };
```

```rust
fn main() {}
```

```zed,no-run
f(a: int) -> bool = a < 10 && a > 0;
```
";
    let (out, count) = convert_markdown_zed_blocks(md);
    assert_eq!(count, 2);
    assert!(out.contains("<pre><code><i>// Cost: $O(n)$ with | union type</i>"));
    assert!(out.contains("```rust\nfn main() {}\n```"));
    assert!(!out.contains("```zed"));

    // Idempotent on second pass.
    let (out2, count2) = convert_markdown_zed_blocks(&out);
    assert_eq!(count2, 0);
    assert_eq!(out2, out);

    // Highlighted `<pre><code>` blocks with `$` and `|` must pass `check-mathjax`.
    assert_eq!(validate_markdown_mathjax("demo.md", &out).unwrap(), 0);

    // Unclosed zed fence is preserved verbatim rather than dropped.
    let unclosed = "```zed\nmain() = 1;\n";
    let (preserved, c) = convert_markdown_zed_blocks(unclosed);
    assert_eq!(c, 0);
    assert_eq!(preserved, unclosed);

    // Indented list-item fences preserve list indentation on `<pre>` and dedent inner code.
    let indented = "1. Item:\n\n   ```zed\n   if true {\n     1\n   }\n   ```\n";
    let (ind_out, ind_c) = convert_markdown_zed_blocks(indented);
    assert_eq!(ind_c, 1);
    assert_eq!(
        ind_out,
        "1. Item:\n\n   <pre><code><b>if</b> <b>true</b> {\n  1\n}</code></pre>\n"
    );
}

#[test]
fn run_highlight_gfm_writes_checks_and_skips_prompt_and_skill_files() {
    let tmp = std::env::temp_dir().join("zed_gfm_highlight_unit_test");
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("docs")).unwrap();
    std::fs::create_dir_all(tmp.join("design")).unwrap();
    std::fs::create_dir_all(tmp.join("crates/zed-driver/src/skills")).unwrap();
    std::fs::create_dir_all(tmp.join("build")).unwrap();

    std::fs::write(tmp.join("README.md"), "```zed\nmain() -> int = 1;\n```\n").unwrap();
    std::fs::write(
        tmp.join("docs/guide.md"),
        "```zed\nif true { 1 } else { 0 }\n```\n",
    )
    .unwrap();
    std::fs::write(
        tmp.join("design/ZED_AUTHORING_PROMPT.md"),
        "```zed\nmain() = 1;\n```\n",
    )
    .unwrap();
    std::fs::write(
        tmp.join("crates/zed-driver/src/skills/core.md"),
        "```zed\nmain() = 1;\n```\n",
    )
    .unwrap();
    std::fs::write(tmp.join("build/ignored.md"), "```zed\nmain() = 1;\n```\n").unwrap();

    // Check mode fails closed before conversion.
    let err = run_highlight_gfm(&tmp, &[], true).unwrap_err();
    assert!(err.contains("unconverted"));

    // Write mode converts README.md & docs/guide.md while leaving prompt/skills/build untouched.
    let summary = run_highlight_gfm(&tmp, &[], false).unwrap();
    assert_eq!(summary.files_scanned, 2);
    assert_eq!(summary.files_changed, 2);
    assert_eq!(summary.blocks_converted, 2);
    assert!(
        std::fs::read_to_string(tmp.join("README.md"))
            .unwrap()
            .contains("<pre><code>main() -&gt; <b>int</b> = 1;</code></pre>")
    );
    assert!(
        std::fs::read_to_string(tmp.join("design/ZED_AUTHORING_PROMPT.md"))
            .unwrap()
            .contains("```zed")
    );
    assert!(
        std::fs::read_to_string(tmp.join("crates/zed-driver/src/skills/core.md"))
            .unwrap()
            .contains("```zed")
    );

    // Check mode passes cleanly after conversion, and explicit relative/absolute paths work.
    let ok = run_highlight_gfm(&tmp, &[], true).unwrap();
    assert_eq!(ok.files_changed, 0);
    let explicit =
        run_highlight_gfm(&tmp, &[std::path::PathBuf::from("docs/guide.md")], true).unwrap();
    assert_eq!(explicit.files_scanned, 1);
    let abs_doc = tmp.join("docs/guide.md");
    let abs_ok = run_highlight_gfm(&tmp, std::slice::from_ref(&abs_doc), true).unwrap();
    assert_eq!(abs_ok.files_scanned, 1);

    // Walking a directory containing `build/` skips `build/`; symlinks and missing paths are handled cleanly.
    std::fs::create_dir_all(tmp.join("docs/build")).unwrap();
    std::fs::write(tmp.join("docs/build/skip.md"), "```zed\n1\n```\n").unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink(tmp.join("README.md"), tmp.join("docs/link.md")).unwrap();
    let walked = run_highlight_gfm(&tmp, &[std::path::PathBuf::from("docs")], true).unwrap();
    assert_eq!(walked.files_scanned, 1);

    // Root without `design/` exercises missing default dir skip; missing explicit path fails closed; invalid UTF-8 fails closed.
    let minimal = tmp.join("minimal");
    std::fs::create_dir_all(&minimal).unwrap();
    let empty_ok = run_highlight_gfm(&minimal, &[], true).unwrap();
    assert_eq!(empty_ok.files_scanned, 0);
    assert!(
        run_highlight_gfm(&tmp, &[std::path::PathBuf::from("does_not_exist.md")], true).is_err()
    );
    let bad_utf8 = tmp.join("bad_utf8.md");
    std::fs::write(&bad_utf8, [0xffu8, 0xfe, 0xfd]).unwrap();
    assert!(run_highlight_gfm(&tmp, &[bad_utf8], true).is_err());

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn gfm_width_92_col_passes_with_utf8_html_tags_and_entities_and_93_col_fails_closed() {
    assert_eq!(MAX_GFM_ZED_LINE_WIDTH, 92);

    // Exact 92-col `<pre><code>` line combining `<b>`/`<i>`, `&lt;`/`&gt;`/`&quot;`/`&amp;`,
    // `&amp;lt;` (must count as 4 visible chars: `&lt;`), and multi-byte UTF-8 (`→`, `α`).
    let html_92 = format!(
        "<b>if</b> x &lt; y &amp;&amp; z &gt; &quot;α→&quot; &amp;lt; <i>// {}</i>",
        "a".repeat(63)
    );
    assert_eq!(visible_gfm_html_width(&html_92), 92);

    // Single-line and multi-line `<pre><code>` + raw ` ```zed ` + `~~~zed` + indented fence at 92 cols.
    let raw_92 = format!("x = \"{}\";", "β".repeat(85));
    assert_eq!(raw_92.chars().count(), 92);
    let non_zed_120 = "x".repeat(120);
    let md_ok = format!(
        "# OK\n\n<pre><code>{html_92}</code></pre>\n\n         <pre><code>{html_92}\n{html_92}\n{html_92}</code></pre>\n\n         ```zed\n{raw_92}\n```\n\n         1. Indented:\n\n   ~~~zed,no-run\n   {raw_92}\n   ~~~\n\n         ```rust\n{non_zed_120}\n```\n"
    );
    assert_eq!(
        validate_markdown_zed_line_widths("ok.md", &md_ok).unwrap(),
        6
    );

    // Negative controls: 93-col line must fail closed with exact `file:line` and width.
    let html_93 = format!("{html_92}x");
    assert_eq!(visible_gfm_html_width(&html_93), 93);

    let err_single = validate_markdown_zed_line_widths(
        "single.md",
        &format!("# H\n<pre><code>{html_93}</code></pre>\n"),
    )
    .unwrap_err();
    assert!(
        err_single.contains("single.md:2:") && err_single.contains("93 visible columns (max 92)")
    );

    let err_multi_open = validate_markdown_zed_line_widths(
        "multi1.md",
        &format!("# H\n<pre><code>{html_93}\nok</code></pre>\n"),
    )
    .unwrap_err();
    assert!(err_multi_open.contains("multi1.md:2:") && err_multi_open.contains("93"));

    let err_multi_mid = validate_markdown_zed_line_widths(
        "multi2.md",
        &format!("# H\n<pre><code>ok\n{html_93}\nok</code></pre>\n"),
    )
    .unwrap_err();
    assert!(err_multi_mid.contains("multi2.md:3:") && err_multi_mid.contains("93"));

    let err_multi_end = validate_markdown_zed_line_widths(
        "multi3.md",
        &format!("# H\n<pre><code>ok\n{html_93}</code></pre>\n"),
    )
    .unwrap_err();
    assert!(err_multi_end.contains("multi3.md:3:") && err_multi_end.contains("93"));

    let raw_93 = format!("{raw_92}!");
    let err_fenced =
        validate_markdown_zed_line_widths("fenced.md", &format!("# H\n```zed\n{raw_93}\n```\n"))
            .unwrap_err();
    assert!(
        err_fenced.contains("fenced.md:3:") && err_fenced.contains("93 visible columns (max 92)")
    );
}

#[test]
fn highlight_gfm_check_and_check_mathjax_enforce_92_col_including_authoring_prompt() {
    let tmp = std::env::temp_dir().join("zed_gfm_width_gate_unit_test");
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("design")).unwrap();

    let line_92 = "a".repeat(92);
    let line_93 = "a".repeat(93);

    // 92-col README `<pre><code>` and 92-col `design/ZED_AUTHORING_PROMPT.md` ```zed both pass.
    std::fs::write(
        tmp.join("README.md"),
        format!("<pre><code>{line_92}</code></pre>\n"),
    )
    .unwrap();
    std::fs::write(
        tmp.join("design/ZED_AUTHORING_PROMPT.md"),
        format!("```zed\n{line_92}\n```\n"),
    )
    .unwrap();
    assert!(run_highlight_gfm(&tmp, &[], true).is_ok());
    assert!(check_repo_mathjax(&tmp).is_ok());

    // 93-col raw ```zed inside `design/ZED_AUTHORING_PROMPT.md` must fail BOTH gates!
    std::fs::write(
        tmp.join("design/ZED_AUTHORING_PROMPT.md"),
        format!("```zed\n{line_93}\n```\n"),
    )
    .unwrap();
    let hl_err = run_highlight_gfm(&tmp, &[], true).unwrap_err();
    assert!(hl_err.contains("design/ZED_AUTHORING_PROMPT.md:2:") && hl_err.contains("93"));
    let mj_err = check_repo_mathjax(&tmp).unwrap_err();
    assert!(mj_err.contains("design/ZED_AUTHORING_PROMPT.md:2:") && mj_err.contains("93"));

    // 93-col `<pre><code>` inside `README.md` must fail BOTH gates!
    std::fs::write(
        tmp.join("design/ZED_AUTHORING_PROMPT.md"),
        format!("```zed\n{line_92}\n```\n"),
    )
    .unwrap();
    std::fs::write(
        tmp.join("README.md"),
        format!("<pre><code><b>{line_93}</b></code></pre>\n"),
    )
    .unwrap();
    let hl_err2 = run_highlight_gfm(&tmp, &[], true).unwrap_err();
    assert!(hl_err2.contains("README.md:1:") && hl_err2.contains("93"));
    let mj_err2 = check_repo_mathjax(&tmp).unwrap_err();
    assert!(mj_err2.contains("README.md:1:") && mj_err2.contains("93"));

    // Invalid UTF-8 in width-only file fails closed in `run_highlight_gfm(..., true)`.
    std::fs::write(
        tmp.join("README.md"),
        format!("<pre><code>{line_92}</code></pre>\n"),
    )
    .unwrap();
    std::fs::write(tmp.join("design/ZED_AUTHORING_PROMPT.md"), [0xffu8, 0xfe]).unwrap();
    assert!(run_highlight_gfm(&tmp, &[], true).is_err());

    let _ = std::fs::remove_dir_all(&tmp);
}
