//! Failing-first adversarial regression tests for `crates/xtask/` audit findings.

use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::cov::discover_expected_prod_files;
use crate::cov_json::parse_llvm_cov_export;
use crate::hygiene::check_interior_mutability;
use crate::hygiene_docs::check_docs_model_names;
use crate::hygiene_prose::check_banned_prose;
use crate::lean_gate::compute_lean_baseline;
use crate::mathjax::{check_repo_mathjax, validate_markdown_mathjax};
use crate::plan_dag::parse_sub_plan_dag;

static AUDIT_SEQ: AtomicU64 = AtomicU64::new(0);

fn audit_tmp(tag: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "zed_xtask_audit_{tag}_{}_{}",
        std::process::id(),
        AUDIT_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn bug1_mathjax_handles_tilde_fences_and_commonmark_fence_length_rules() {
    // 1a: tilde code fence must ignore unclosed `$` inside code.
    let tilde_code = "~~~rust\nlet cost = \"$unclosed\";\n~~~\n";
    assert_eq!(
        validate_markdown_mathjax("tilde.md", tilde_code).unwrap(),
        0
    );

    // 1b: tilde `~~~math` fence must actually validate its TeX body (not skip it).
    let bad_tilde_math = "~~~math\n\\begin{aligned}\nx + y\n~~~\n";
    assert!(
        validate_markdown_mathjax("tilde_math.md", bad_tilde_math)
            .unwrap_err()
            .contains("unclosed `\\begin{aligned}`")
    );

    // 1c: 4-backtick outer fence must NOT be closed by a 3-backtick inner line.
    let nested_code = "````markdown\n```\n$unclosed\n```\n````\n";
    assert_eq!(
        validate_markdown_mathjax("nested.md", nested_code).unwrap(),
        0
    );

    // 1d: closing fence with trailing info string must NOT close a math fence.
    let bad_close = "```math\nx + y\n```not_a_close\n";
    assert!(
        validate_markdown_mathjax("bad_close.md", bad_close)
            .unwrap_err()
            .contains("unclosed fenced")
    );
}

#[test]
fn bug2_mathjax_handles_trailing_ws_display_and_outer_pipeless_table_math() {
    // 2a: display math closing `$$   ` with trailing spaces closes cleanly.
    let trailing_ws = "\n$$\nx + y = z\n$$   \n";
    assert_eq!(
        validate_markdown_mathjax("ws_disp.md", trailing_ws).unwrap(),
        1
    );

    // 2b: outer-pipe-less GFM table row must still reject raw `|` inside inline math.
    let pipeless_tbl = "Col A | Col B | Col C\n--- | --- | ---\n$O(|x|)$\n";
    assert!(
        validate_markdown_mathjax("pipeless.md", pipeless_tbl)
            .unwrap_err()
            .contains("splits GFM cell")
    );
    let pipeless_bt = "Col A | Col B | Col C\n--- | --- | ---\n$`O(|x|)`$\n";
    assert!(
        validate_markdown_mathjax("pipeless_bt.md", pipeless_bt)
            .unwrap_err()
            .contains("unescaped `|` inside inline code span")
    );
}

#[cfg(unix)]
#[test]
fn bug3_directory_walkers_do_not_follow_cyclic_dir_symlinks() {
    let dir = audit_tmp("symlink_loop");
    fs::create_dir_all(dir.join("docs")).unwrap();
    fs::write(dir.join("docs/ok.md"), "Clean $x + y = z$\n").unwrap();
    std::os::unix::fs::symlink(&dir, dir.join("docs/loop")).unwrap();

    // mathjax walker
    let mj = check_repo_mathjax(&dir).unwrap();
    assert_eq!(mj.files_checked, 1);

    // hygiene_docs walker
    check_docs_model_names(&dir).unwrap();

    // hygiene & hygiene_prose & cov walkers
    let crate_dir = dir.join("crates/demo");
    fs::create_dir_all(crate_dir.join("src")).unwrap();
    fs::write(crate_dir.join("src/lib.rs"), "pub fn ok() -> i32 { 1 }\n").unwrap();
    std::os::unix::fs::symlink(&crate_dir, crate_dir.join("src/loop")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/demo\"]\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("Cargo.toml"),
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    let members = vec![("demo".to_owned(), crate_dir)];
    check_interior_mutability(&members).unwrap();
    check_banned_prose(&members).unwrap();
    let expected = discover_expected_prod_files(&dir).unwrap();
    assert_eq!(expected.len(), 1);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn bug4_lean_verifier_rejects_interpolated_string_and_multiline_guard_msgs() {
    // 4a: Lean 4 `s!"... {sorry} ..."` evaluates `{sorry}` as code, NOT a literal string.
    let interp_bypass = "\
theorem ok : True := trivial
def leak : String := s!\"prefix {sorry} suffix\"
#print axioms ok
";
    let err = compute_lean_baseline(interp_bypass).unwrap_err();
    assert!(
        err.contains("sorry"),
        "expected `sorry` inside s!\"...\" interpolation to be caught, got: {err}"
    );

    // 4b: Multiline `#guard_msgs` axiom list wrapping `[propext, sorryAx]` onto next line.
    let multiline_guard = "\
/--
info: 'ok' depends on axioms:
[propext, sorryAx]
-/
#guard_msgs in
theorem ok : True := trivial
#print axioms ok
";
    let err2 = compute_lean_baseline(multiline_guard).unwrap_err();
    assert!(
        err2.contains("sorryAx"),
        "expected multiline `#guard_msgs` sorryAx to be caught, got: {err2}"
    );

    // 4c: Benign interpolated string without forbidden tokens still passes.
    let benign_interp = "\
def greet (n : Nat) : String := s!\"sorry literal { { n + 1 } }\"
theorem ok : True := trivial
#print axioms ok
";
    assert!(compute_lean_baseline(benign_interp).is_ok());

    // 4d: `attribute\n[extern ...]` reports exact line of `extern`.
    let attr_nl = "\
theorem ok : True := trivial
attribute
[extern \"c_fn\"] def bad : Nat := 0
";
    let err3 = compute_lean_baseline(attr_nl).unwrap_err();
    assert!(
        err3.contains("line 3"),
        "expected line 3 for newline-separated attribute [extern], got: {err3}"
    );
}

#[test]
fn bug6_plan_dag_split_unescaped_pipes_handles_escaped_backslash_before_pipe() {
    let md = "\
## Module sub-DAGs
| Parent | Id | Title | Needs | Files |
|---|---|---|---|---|
| R0-01 | a | Done: trailing \\\\| none | `a.rs` |
";
    let subs = parse_sub_plan_dag(md).unwrap();
    assert_eq!(subs.len(), 1);
    assert_eq!(subs[0].title, "Done: trailing \\\\");
    assert!(subs[0].needs.is_empty());
}

#[test]
fn bug7_cov_json_rejects_trailing_garbage_and_accepts_bf_escapes() {
    // 7a: Trailing garbage after valid root JSON must fail closed.
    let trailing = r#"{"data":[]} GARBAGE"#;
    assert!(
        parse_llvm_cov_export(trailing).is_err(),
        "trailing garbage after root JSON object must be rejected"
    );

    // 7b: RFC 8259 `\b` and `\f` string escapes must parse cleanly.
    let with_bf = r#"{"data":[{"files":[{"filename":"a\b\f.rs","summary":{"regions":{"count":1,"covered":1},"functions":{"count":1,"covered":1},"lines":{"count":1,"covered":1}}}]}]}"#;
    let parsed = parse_llvm_cov_export(with_bf).unwrap();
    assert_eq!(parsed.len(), 1);
    assert_eq!(parsed[0].filename, "a\u{0008}\u{000C}.rs");
}

#[test]
fn check_dag_catches_renamed_build_and_target_workspace_deps() {
    use std::collections::{BTreeMap, BTreeSet};
    let mut internal = BTreeSet::new();
    internal.insert("zed-span".to_owned());
    internal.insert("zed-opt".to_owned());

    for (label, manifest) in [
        (
            "renamed",
            "[package]\nname = \"zed-span\"\n[dependencies]\nopt_alias = { package = \"zed-opt\", path = \"../zed-opt\" }\n",
        ),
        (
            "build-dep",
            "[package]\nname = \"zed-span\"\n[build-dependencies]\nzed-opt = { path = \"../zed-opt\" }\n",
        ),
        (
            "target-dep",
            "[package]\nname = \"zed-span\"\n[target.'cfg(unix)'.dependencies]\nzed-opt = { path = \"../zed-opt\" }\n",
        ),
    ] {
        let parsed: crate::CrateManifest = toml::from_str(manifest).unwrap();
        let mut manifests = BTreeMap::new();
        manifests.insert("zed-span".to_owned(), parsed);
        assert!(
            crate::build_validated_crate_edges(&internal, &manifests).is_err(),
            "{label} workspace dependency must trigger layer violation"
        );
    }
}

#[test]
fn bug8_lean_verifier_rejects_unicode_ws_m_interp_and_raw_strings() {
    // 8a: Unicode whitespace between `@`/`attribute`/`partial` and target must not bypass.
    let nbsp_attr = "theorem ok : True := trivial\n@\u{00A0}[implemented_by foo] def x : Nat := 0\n#print axioms ok\n";
    assert!(
        compute_lean_baseline(nbsp_attr)
            .unwrap_err()
            .contains("@[implemented_by")
    );

    let em_attr = "theorem ok : True := trivial\nattribute\u{2003}[extern \"c_fn\"] def x : Nat := 0\n#print axioms ok\n";
    assert!(
        compute_lean_baseline(em_attr)
            .unwrap_err()
            .contains("@[extern")
    );

    let nbsp_partial =
        "theorem ok : True := trivial\npartial\u{00A0}def loop : Nat := loop\n#print axioms ok\n";
    assert!(
        compute_lean_baseline(nbsp_partial)
            .unwrap_err()
            .contains("partial def")
    );

    // 8b: Lean 4 `m!"... {sorry} ..."` MessageData interpolation evaluates `{sorry}` as code.
    let m_interp =
        "theorem ok : True := trivial\ndef msg : String := m!\"bad {sorry}\"\n#print axioms ok\n";
    assert!(
        compute_lean_baseline(m_interp)
            .unwrap_err()
            .contains("sorry")
    );

    // 8c: Lean 4 raw string `r#"..."#` with inner quotes must not desync string state.
    let raw_benign = "def s : String := r#\"inner \"sorry\"\nline2\"#\ntheorem ok : True := trivial\n#print axioms ok\n";
    assert!(compute_lean_baseline(raw_benign).is_ok());

    let raw_then_sorry =
        "def s : String := r#\"inner \"\"#\ntheorem bad : True := by sorry\n#print axioms bad\n";
    assert!(
        compute_lean_baseline(raw_then_sorry)
            .unwrap_err()
            .contains("sorry")
    );

    let raw_unterminated = "def s : String := r#\"unterminated\ntheorem ok : True := trivial\n";
    assert!(
        compute_lean_baseline(raw_unterminated)
            .unwrap_err()
            .contains("unterminated Lean raw string")
    );
}

#[test]
fn bug9_gfm_width_handles_trailing_ws_close_and_unclosed_pre() {
    use crate::gfm_width::validate_markdown_zed_line_widths;

    // 9a: Trailing spaces after `</code></pre>` must close the block so later prose > 92 cols passes.
    let long_prose = "a".repeat(110);
    let md = format!(
        "<pre><code><b>let</b> x = 1;\n<b>let</b> y = 2;</code></pre>   \n\n{long_prose}\n"
    );
    assert_eq!(
        validate_markdown_zed_line_widths("ws_close.md", &md).unwrap(),
        2
    );

    // 9b: Single-line `<pre><code>...</code></pre>   ` with trailing spaces closes cleanly.
    let single = format!("<pre><code><b>let</b> x = 1;</code></pre>  \n{long_prose}\n");
    assert_eq!(
        validate_markdown_zed_line_widths("single_ws.md", &single).unwrap(),
        1
    );

    // 9c: Unclosed `<pre><code>` fails closed with opening line number.
    let unclosed = "intro\n<pre><code><b>let</b> x = 1;\n<b>let</b> y = 2;\n";
    let err = validate_markdown_zed_line_widths("unclosed.md", unclosed).unwrap_err();
    assert!(
        err.contains("unclosed.md:2: unclosed `<pre><code>`"),
        "got: {err}"
    );
}

#[test]
fn bug10_hygiene_malformed_char_lit_preserves_line_numbers() {
    use crate::hygiene::find_forbidden_interior_mutability;

    let src = "let _ = '\\bad\nlet x: RefCell<i32>;\n";
    assert_eq!(
        find_forbidden_interior_mutability(src),
        Some((2, "RefCell"))
    );
}

#[test]
fn coverage_closes_remaining_xtask_edge_paths() {
    use crate::{Task, run_task_with};

    // 1. mathjax_gfm::is_heading_or_rule: table immediately followed by `# Heading`
    let tbl_heading = "| A | B |\n| --- | --- |\n| 1 | 2 |\n# Next Section\n";
    assert_eq!(
        validate_markdown_mathjax("tbl_h.md", tbl_heading).unwrap(),
        0
    );

    // 2. main::run_task_with HighlightGfm error path (missing target path)
    let tmp = audit_tmp("edge_paths");
    let res = run_task_with(
        &tmp,
        Task::HighlightGfm {
            check: true,
            paths: vec![tmp.join("does_not_exist.md")],
        },
        &crate::SystemExecutor,
        &mut |_| Ok(()),
    );
    assert!(res.is_err());

    // 3. lean_gate::update_lean_baseline_files write-error path (lock path is a directory)
    let lean_dir = tmp.join("verify/lean");
    fs::create_dir_all(lean_dir.join("baseline.lock")).unwrap();
    fs::write(
        lean_dir.join("ZedVerify.lean"),
        "theorem ok : True := trivial\n#print axioms ok\n",
    )
    .unwrap();
    assert!(crate::lean_gate::update_lean_baseline_files(&tmp).is_err());

    let _ = fs::remove_dir_all(&tmp);
}

#[cfg(unix)]
#[test]
fn bug11_walkers_ignore_file_symlinks_pointing_outside_tree() {
    let dir = audit_tmp("file_symlink_escape");
    let outside = audit_tmp("file_symlink_outside");
    let bad_md = outside.join("outside.md");
    let bad_rs = outside.join("outside.rs");
    fs::write(&bad_md, "$unclosed math\n").unwrap();
    fs::write(&bad_rs, "pub fn bad() { let _: RefCell<i32>; }\n").unwrap();

    fs::create_dir_all(dir.join("docs")).unwrap();
    fs::write(dir.join("docs/ok.md"), "Clean $x + y = z$\n").unwrap();
    std::os::unix::fs::symlink(&bad_md, dir.join("docs/escape.md")).unwrap();

    let mj = check_repo_mathjax(&dir).unwrap();
    assert_eq!(mj.files_checked, 1);

    let crate_dir = dir.join("crates/demo");
    fs::create_dir_all(crate_dir.join("src")).unwrap();
    fs::write(crate_dir.join("src/lib.rs"), "pub fn ok() -> i32 { 1 }\n").unwrap();
    std::os::unix::fs::symlink(&bad_rs, crate_dir.join("src/escape.rs")).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crates/demo\"]\n",
    )
    .unwrap();
    fs::write(
        crate_dir.join("Cargo.toml"),
        "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n",
    )
    .unwrap();

    let members = vec![("demo".to_owned(), crate_dir)];
    check_interior_mutability(&members).unwrap();
    check_banned_prose(&members).unwrap();
    let expected = discover_expected_prod_files(&dir).unwrap();
    assert_eq!(expected.len(), 1);

    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_dir_all(&outside);
}

#[test]
fn bug12_cov_json_rejects_malformed_numbers_covered_gt_count_and_duplicates() {
    use std::path::PathBuf;

    use crate::cov::{enforce_coverage_report, meets_min_coverage};
    use crate::cov_json::{FileCoverage, MetricCounts};

    for bad_json in [
        "{\"percent\": ---}",
        "{\"percent\": 1.2.3}",
        "{\"percent\": 1e+++}",
        "{\"percent\": NaN}",
        "{\"percent\": Infinity}",
        "{\"data\":[{\"files\":[{\"filename\":\"crates/a/src/lib.rs\",\"summary\":{\"regions\":{\"count\":10,\"covered\":11},\"functions\":{\"count\":1,\"covered\":1},\"lines\":{\"count\":10,\"covered\":10}}}]}]}",
    ] {
        assert!(
            parse_llvm_cov_export(bad_json).is_err(),
            "must reject malformed coverage JSON: {bad_json}"
        );
    }

    // Strict unrounded 95.0% check: 94.999% must fail, 95.000% must pass.
    assert!(!meets_min_coverage(94_999, 100_000));
    assert!(meets_min_coverage(95_000, 100_000));

    // Duplicate observed file entries must fail closed rather than silently overwriting.
    let root = PathBuf::from("/repo");
    let expected = vec![PathBuf::from("crates/a/src/lib.rs")];
    let ok_m = MetricCounts {
        count: 20,
        covered: 20,
    };
    let bad_m = MetricCounts {
        count: 20,
        covered: 18,
    };
    let dup_obs = vec![
        FileCoverage {
            filename: "/repo/crates/a/src/lib.rs".to_owned(),
            regions: bad_m,
            functions: ok_m,
            lines: ok_m,
        },
        FileCoverage {
            filename: "/repo/crates/a/src/lib.rs".to_owned(),
            regions: ok_m,
            functions: ok_m,
            lines: ok_m,
        },
    ];
    let err = enforce_coverage_report(&root, &expected, &dup_obs, 1).unwrap_err();
    assert!(err.to_string().contains("duplicate"));
}

#[test]
fn bug13_mathjax_nested_text_utf8_backslash_and_gfm_xss_width_edges() {
    use crate::gfm_highlight::highlight_zed_gfm_inner;
    use crate::gfm_width::{
        MAX_GFM_ZED_LINE_WIDTH, validate_markdown_zed_line_widths, visible_gfm_html_width,
    };

    // Nested \text{...} with escaped underscore passes; unescaped underscore fails.
    let ok_nested = "$`\\text{\\text{a\\_b}} + x_1`$\n";
    assert_eq!(validate_markdown_mathjax("ok.md", ok_nested).unwrap(), 1);
    let bad_nested = "$`\\text{\\text{a_b}}`$\n";
    assert!(
        validate_markdown_mathjax("bad.md", bad_nested)
            .unwrap_err()
            .contains("unescaped `_`")
    );
    // Backslash before multi-byte UTF-8 character must not panic or mis-slice.
    assert_eq!(
        validate_markdown_mathjax("utf8.md", "\\é $x + 1$\n").unwrap(),
        1
    );
    assert_eq!(
        validate_markdown_mathjax("utf8_trail.md", "plain \\").unwrap(),
        0
    );

    // GFM highlighter escapes HTML tags/ampersands and handles UTF-8 backslash escapes safely.
    let xss = highlight_zed_gfm_inner("s = \"<script>&</script> \\é\"; t = \"\"\"\\é\"\"\";");
    assert!(!xss.contains("<script>"));
    assert!(xss.contains("&lt;script&gt;&amp;&lt;/script&gt;"));

    // Multi-byte UTF-8 visible column width boundary (92 passes, 93 fails) + quote entities.
    assert_eq!(visible_gfm_html_width("a&#39;b&apos;c"), 5);
    let exact_92 = format!("```zed\n{}\n```\n", "λ".repeat(MAX_GFM_ZED_LINE_WIDTH));
    assert_eq!(
        validate_markdown_zed_line_widths("w92.md", &exact_92).unwrap(),
        1
    );
    let over_93 = format!("```zed\n{}\n```\n", "λ".repeat(MAX_GFM_ZED_LINE_WIDTH + 1));
    assert!(validate_markdown_zed_line_widths("w93.md", &over_93).is_err());
}

#[test]
fn bug14_lean_sha256_fips_vectors_and_french_quote_bypass_plus_plan_dag_overflow() {
    use crate::lean_gate::{scan_forbidden_constructs, strip_lean_comments_and_strings};
    use crate::lean_gate_sha256::sha256_hex;
    use crate::plan_dag::PlanRow;
    use crate::plan_dag_validate::validate_plan_rows;

    // FIPS 180-4 448-bit and 896-bit SHA-256 test vectors.
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    assert_eq!(
        sha256_hex(
            b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
        ),
        "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
    );

    // Lean French-quote and interpolated-string bypasses must be caught.
    for payload in [
        "theorem t : True := by «sorry»\n",
        "def s := s!\"ok {sorry}\"\n",
    ] {
        let stripped = strip_lean_comments_and_strings(payload).unwrap();
        assert!(
            !scan_forbidden_constructs(&stripped).is_empty(),
            "must catch Lean bypass: {payload}"
        );
    }

    // Plan DAG level i32::MAX overflow must return Err instead of panicking/wrapping.
    let overflow_rows = vec![
        PlanRow {
            level: i32::MAX,
            id: "A".to_owned(),
            title: "Done: root".to_owned(),
            needs: vec![],
        },
        PlanRow {
            level: 0,
            id: "B".to_owned(),
            title: "Active: child".to_owned(),
            needs: vec!["A".to_owned()],
        },
    ];
    let err = validate_plan_rows(&overflow_rows).unwrap_err();
    assert!(err.to_string().contains("overflow"));
}
