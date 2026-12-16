//! Unit tests for the GFM-safe Zed syntax highlighter (`crate::gfm_highlight`).

#![forbid(unsafe_code)]

use crate::gfm_highlight::{
    convert_markdown_zed_blocks, format_zed_gfm_block, highlight_zed_gfm_inner, run_highlight_gfm,
};
use crate::mathjax::validate_markdown_mathjax;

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
