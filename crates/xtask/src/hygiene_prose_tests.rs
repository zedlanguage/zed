//! Unit tests for the `xtask check-dag` banned-prose hygiene scanner.

use crate::check_workspace_dag;
use crate::hygiene_prose::find_banned_prose;

#[test]
fn rejects_all_banned_prose_terms_in_comments_docs_strings_and_test_titles() {
    for (src, expected_line, expected_term) in [
        ("// check golden output\nfn f() {}\n", 1, "golden"),
        ("/// Verify seam stability.\npub fn f() {}\n", 1, "seam"),
        ("//! Clean seams between modules.\n", 1, "seam"),
        ("/* We leverage this cache. */\n", 1, "leverage"),
        ("/* nested /* guardrail */ comment */\n", 1, "guardrail"),
        (
            "fn f() {\n    let msg = \"Single source of truth\";\n    let _ = msg;\n}\n",
            2,
            "single source of truth",
        ),
        (
            "// single source\n// of truth\nfn f() {}\n",
            1,
            "single source of truth",
        ),
        (
            "fn f() {\n    let msg = r#\"avoid Russian dolls\"#;\n    let _ = msg;\n}\n",
            2,
            "Russian doll",
        ),
        ("const B: &[u8] = b\"golden bytes\";\n", 1, "golden"),
        ("const R: &[u8] = br#\"guardrails\"#;\n", 1, "guardrail"),
        (
            "fn msg() -> &'static str { \"coverage gate failed\" }\n",
            1,
            "milestone gate",
        ),
        ("// PMU scaling gate rejects O(n^2)\n", 1, "milestone gate"),
        ("// Gate 1 passed\n", 1, "milestone gate"),
        ("// Gates 1-5 passed\n", 1, "milestone gate"),
        ("// gate2 check\n", 1, "milestone gate"),
        ("// 2.0x gate exceeded\n", 1, "milestone gate"),
        ("// 95% gate check\n", 1, "milestone gate"),
        ("#[test]\nfn golden_digest_check() {}\n", 2, "golden"),
        (
            "#[core::prelude::v1::test]\npub async fn pmu_scaling_gate_rejects() {}\n",
            2,
            "milestone gate",
        ),
        (
            "#[doc = \"Enforce guardrail invariant\"]\npub fn g() {}\n",
            1,
            "guardrail",
        ),
        (
            "#[doc = r#\"leverage cache\"#]\npub fn g() {}\n",
            1,
            "leverage",
        ),
        (
            "#[test]\n// intervening comment\n/* block */\nfn check_gate_1() {}\n",
            4,
            "milestone gate",
        ),
        ("// Carbon finding\nfn f() {}\n", 1, "AI model name"),
        ("// Fable audit note\nfn f() {}\n", 1, "AI model name"),
        ("// Astra review\nfn f() {}\n", 1, "AI model name"),
        ("// Claude / Opus / Sonnet\nfn f() {}\n", 1, "AI model name"),
        (
            "// Codex / OpenAI / Anthropic / Gemini\nfn f() {}\n",
            1,
            "AI model name",
        ),
    ] {
        assert_eq!(
            find_banned_prose(src),
            Some((expected_line, expected_term)),
            "expected banned prose `{expected_term}` at line {expected_line} in:\n{src}",
        );
    }
}

#[test]
fn allows_code_identifiers_barriers_dag_labels_and_ordinary_words() {
    let benign = r##"
//! Hardware circuit and DAG node helpers.
// LogicGate evaluates AND/OR/XOR boolean gates without side effects.
// `Gate -> P2 -> C` (initial PE `P2`) is still pending.
// Delegate, propagate, aggregate, mitigate, navigate, negate, seamless.
pub struct LogicGate {
    pub gate: u32,
}

impl LogicGate {
    pub fn golden_ratio_code_ident(gate: u32, seam_idx: usize) -> u32 {
        let leverage = gate.wrapping_add(seam_idx as u32);
        let label = "gate";
        let ch = '"';
        let esc = '\'';
        let _ = (label, ch, esc);
        leverage
    }
}

#[test]
#[inline]
fn logic_gate_and_barrier_work() {
    let gate = std::sync::Barrier::new(2);
    let _ = &gate;
    let s = "line1\\\nline2";
    let _ = s;
}

#[test]
const NOT_A_FN: u32 = 1;
fn golden_after_non_fn() {}

#[test]
pub fn after_brace_reset() {
    let _ = 1;
}
fn seam_non_test_fn() {}
"##;
    assert_eq!(find_banned_prose(benign), None);
    // Unterminated block comment / quoted string / raw string must not panic.
    assert_eq!(find_banned_prose("/* clean unterminated"), None);
    assert_eq!(find_banned_prose("let s = \"clean unterminated"), None);
    assert_eq!(find_banned_prose("let s = r#\"clean unterminated"), None);
    assert_eq!(find_banned_prose("#[attr(clean"), None);
    assert_eq!(find_banned_prose("#[test]\nfn 123"), None);
    assert_eq!(
        find_banned_prose("fn f<'a>(x: &'a str) -> &'a str { x }\n"),
        None
    );
}

#[test]
fn check_workspace_dag_enforces_banned_prose_across_src_and_tests() {
    let base = std::env::temp_dir().join(format!("xtask_prose_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let write = |rel: &str, body: &str| {
        let path = base.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, body).unwrap();
    };
    write("Cargo.toml", "[workspace]\nmembers = [\"syn\", \"xt\"]\n");
    write("clippy.toml", "allow-unwrap-in-tests = true\n");
    write("syn/Cargo.toml", "[package]\nname = \"zed-syntax\"\n");
    write("xt/Cargo.toml", "[package]\nname = \"xtask\"\n");
    write(
        "syn/src/lib.rs",
        "pub struct LogicGate(pub u32);\npub fn ok() { let gate = 1; let _ = gate; }\n",
    );
    write(
        "syn/tests/sub/clean.rs",
        "#[test]\nfn logic_gate_passes() { let _ = \"gate\"; }\n",
    );
    write("syn/tests/sub/notes.txt", "golden seam guardrail\n");
    // Scanner's own definition & test files inside `xtask` are self-exempt.
    write(
        "xt/src/hygiene_prose.rs",
        "pub const PAT: &str = \"golden\";\n",
    );
    write(
        "xt/src/hygiene_prose_tests.rs",
        "#[test]\nfn check_golden() {}\n",
    );
    write("xt/src/lib.rs", "pub fn clean() {}\n");
    assert_eq!(check_workspace_dag(&base).unwrap(), 2);

    // Inject banned prose into a test file -> MUST FAIL check_workspace_dag.
    write(
        "syn/tests/sub/bad_test.rs",
        "#[test]\nfn scaling_gate_test() {}\n",
    );
    let err = check_workspace_dag(&base).expect_err("banned prose in tests/ must fail check-dag");
    assert!(
        err.to_string()
            .contains("banned prose term `milestone gate`"),
        "unexpected error: {err}",
    );

    // Non-UTF-8 file under tests/ returns a clean read error.
    let _ = std::fs::remove_file(base.join("syn/tests/sub/bad_test.rs"));
    std::fs::write(base.join("syn/tests/sub/invalid.rs"), [0xffu8, 0xfeu8]).unwrap();
    assert!(check_workspace_dag(&base).is_err());

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn scanner_edge_cases_cover_test_attr_comments_unclosed_attr_numeric_ratio_and_quotes() {
    // Newline + line comment + block comment between `fn` and `#[test]` title.
    let with_comments = "#[test]\nfn // note\n/* block\ncomment */ golden_title() {}\n";
    assert_eq!(find_banned_prose(with_comments), Some((4, "golden")));

    // Non-fn item after `#[test]` resets test-attr flag cleanly.
    assert_eq!(find_banned_prose("#[test]\nstruct GoldenThing;\n"), None);

    // Unclosed attribute & nested delimiters + numeric ratio tokens before `gate`.
    assert_eq!(
        find_banned_prose("#[cfg(all([a]))]\n// 95% gate\n"),
        Some((2, "milestone gate"))
    );
    assert_eq!(
        find_banned_prose("// 8x gate\n"),
        Some((1, "milestone gate"))
    );
    assert_eq!(find_banned_prose("#[attr(unclosed"), None);

    // Non-ident quote / trailing single quote in `skip_char_or_lifetime`.
    assert_eq!(find_banned_prose("fn f() { let _ = '1; }\n'"), None);
}

#[test]
fn xt_b_01_self_exemption_requires_exact_crate_relative_path() {
    let root = std::env::temp_dir().join("zed_xt_b01_self_exempt_test");
    let _ = std::fs::remove_dir_all(&root);
    let nested = root.join("src").join("nested");
    std::fs::create_dir_all(&nested).expect("mkdir");
    std::fs::write(
        nested.join("hygiene_prose.rs"),
        "// golden fixture
",
    )
    .expect("write");
    let members = vec![("xtask".to_owned(), root.clone())];
    assert!(
        crate::hygiene_prose::check_banned_prose(&members).is_err(),
        "nested src/nested/hygiene_prose.rs must not be exempt"
    );
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn bug5_catches_raw_ident_and_whitespace_test_attr_bypasses() {
    assert_eq!(
        find_banned_prose("#[test]\nfn r#golden() {}\n"),
        Some((2, "golden"))
    );
    assert_eq!(
        find_banned_prose("# [test]\nfn golden_title() {}\n"),
        Some((2, "golden"))
    );
}

#[test]
fn bug10_catches_comment_and_char_inside_test_attribute_bypass() {
    // Block comment containing `]` inside `#[...]` must not close attribute early.
    let src1 = "#[/* ] */ test]\nfn golden_hidden() {}\n";
    assert_eq!(find_banned_prose(src1), Some((2, "golden")));

    // Line comment inside `#[...]` must also preserve `#[test]` recognition and scan comment text.
    let src2 = "#[// ok ]\ntest]\nfn golden_multiline() {}\n";
    assert_eq!(find_banned_prose(src2), Some((3, "golden")));

    // Banned word inside attribute comment must be caught.
    let src3 = "#[/* golden comment */ allow(dead_code)]\nfn clean() {}\n";
    assert_eq!(find_banned_prose(src3), Some((1, "golden")));

    // Char literal `']'` inside attribute must not prematurely close attribute.
    let src4 = "#[cfg_attr(all(), doc = \"ok\")]\n#[doc = ']']\nfn clean() {}\n";
    assert_eq!(find_banned_prose(src4), None);
}
