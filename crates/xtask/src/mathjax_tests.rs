//! Unit tests for `crate::mathjax` ensuring >= 95% coverage and fail-closed defect rejection.

use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};

use super::mathjax::{check_repo_mathjax, validate_markdown_mathjax, validate_tex_expr};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> std::path::PathBuf {
    let d = std::env::temp_dir().join(format!(
        "zed_xtask_mj_{tag}_{}_{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

#[test]
fn valid_inline_display_and_fenced_math_pass() {
    let md = concat!(
        "# Sample\n",
        "Inline $x + y = z$ and display $$\\frac{a}{b}$$ and escaped \\$100.\n",
        "Code span `$not math` and `` $also not$ `` ignored.\n",
        "```rust\nlet cost = \"$10\";\n```\n",
        "$$\n\\begin{aligned}\n\\left(a + b\\right) &= c \\\\\n\\{x\\} &= y\n\\end{aligned}\n$$\n",
        "```math\n\\sum_{i=1}^{n} i = \\frac{n(n+1)}{2}\n```\n",
    );
    let count = validate_markdown_mathjax("sample.md", md).unwrap();
    assert_eq!(count, 4);
}

#[test]
fn rejects_all_malformed_tex_constructs() {
    for (expr, needle) in [
        ("   ", "empty math"),
        ("x \\to α", "non-ASCII"),
        ("x + \\", "trailing backslash"),
        ("\\right)", "unmatched `\\right`"),
        ("\\left(x", "unclosed `\\left`"),
        ("\\begin{aligned}x\\end{cases}", "mismatched `\\end{cases}`"),
        ("\\end{aligned}", "unmatched `\\end{aligned}`"),
        ("\\begin{aligned}x", "unclosed `\\begin{aligned}`"),
        ("\\begin x", "expected `{env}`"),
        ("\\begin{aligned", "unclosed `{env}`"),
        ("\\begin{}x\\end{}", "empty environment"),
        ("x}", "unmatched `}`"),
        ("{x", "unclosed `{`"),
    ] {
        let err = validate_tex_expr("bad.md", 1, expr).unwrap_err();
        assert!(err.contains(needle), "expected `{needle}` in `{err}`");
    }
}

#[test]
fn rejects_unclosed_delimiters_fences_and_backticks() {
    assert!(
        validate_markdown_mathjax("a.md", "broken $x + y\n")
            .unwrap_err()
            .contains("unclosed math")
    );
    assert!(
        validate_markdown_mathjax("b.md", "broken $$x + y\n")
            .unwrap_err()
            .contains("unclosed math")
    );
    assert!(
        validate_markdown_mathjax("c.md", "$$\nx + y\n")
            .unwrap_err()
            .contains("unclosed `$$`")
    );
    assert!(
        validate_markdown_mathjax("d.md", "```rust\nlet x = 1;\n")
            .unwrap_err()
            .contains("unclosed fenced")
    );
    assert!(
        validate_markdown_mathjax("e.md", "broken `code\n")
            .unwrap_err()
            .contains("unclosed inline backtick")
    );
    assert!(validate_markdown_mathjax("f.md", "inline $x \\$ y$ ok\n").is_ok());
    assert!(
        validate_markdown_mathjax("g.md", "broken `code\n\nnext para\n")
            .unwrap_err()
            .contains("unclosed inline backtick")
    );
    assert_eq!(
        validate_markdown_mathjax("h.md", "wrapped `span\ncloses` ok $x=1$\n").unwrap(),
        1
    );
}

#[test]
fn check_repo_mathjax_skips_build_dir_and_passes_workspace() {
    let dir = temp_dir("repo");
    fs::create_dir_all(dir.join("build")).unwrap();
    fs::write(dir.join("build/ignored.md"), "$broken\n").unwrap();
    fs::create_dir_all(dir.join("docs")).unwrap();
    fs::write(dir.join("docs/ok.md"), "Good: $a + b = c$\n").unwrap();

    let summary = check_repo_mathjax(&dir).unwrap();
    assert_eq!(summary.files_checked, 1);
    assert_eq!(summary.expressions_checked, 1);

    let _ = fs::remove_dir_all(&dir);

    let ws_summary = check_repo_mathjax(&super::workspace_root()).unwrap();
    assert!(ws_summary.files_checked >= 50);
    assert!(ws_summary.expressions_checked >= 500);
}
