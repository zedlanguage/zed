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
fn valid_inline_backtick_display_and_fenced_math_pass() {
    let md = concat!(
        "# Sample\n",
        "Inline $x + y = z$, backtick $`\\mathbf{x}_i = A_i \\mathbf{x}_{i-1}`$, display $$\\frac{a}{b}$$, escaped \\$100.\n",
        "Code span `$not math` and `` $also not$ `` ignored.\n",
        "```rust\nlet cost = \"$10\";\n```\n\n",
        "$$\na + b = c\n$$\n",
        "```math\n\\begin{aligned}\n\\left(a + b\\right) &= c \\\\\n\\{\\text{is\\_empty}(x)\\} &= y\n\\end{aligned}\n```\n",
        "```math\n\\sum_{i=1}^{n} i = \\frac{n(n+1)}{2}\n```\n",
    );
    let count = validate_markdown_mathjax("sample.md", md).unwrap();
    assert_eq!(count, 6);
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
        ("\\text{a\\textunderscore{}b}", "\\textunderscore"),
        ("\\text{is_empty}", "unescaped `_`"),
        ("\\texttt{bad_id}", "unescaped `_`"),
    ] {
        let err = validate_tex_expr("bad.md", 1, expr).unwrap_err();
        assert!(err.contains(needle), "expected `{needle}` in `{err}`");
    }
    assert!(validate_tex_expr("ok.md", 1, "\\text{ok\\_id} + \\text x").is_ok());
}

#[test]
fn rejects_github_gfm_vs_mathjax_hazards() {
    for (md, needle) in [
        ("Bad $ x + y $ space\n", "leading/trailing space"),
        ("AoS$\\leftrightarrow$SoA\n", "glued to alphanumeric"),
        ("Targeting ($O(n \\log n)$)\n", "inside `(...)`"),
        (
            "Sub $\\mathbf{x}_i = A_i \\mathbf{x}_{i-1}$\n",
            "GFM-sensitive",
        ),
        ("Star $a * b$\n", "GFM-sensitive"),
        ("Esc $\\{\\mathbf{d}\\}$\n", "GFM-sensitive"),
        ("| A | $O(|x|)$ |\n", "splits GFM cell"),
        ("Raw $`a < b`$\n", "double-escapes"),
        ("| A | $`O(|x|)`$ |\n", "splits GFM cell"),
        ("Unclosed $`x + y\n", "unclosed backtick math"),
        ("No blank\n$$\nx = 1\n$$\n", "without preceding blank line"),
        ("\n   $$\nx = 1\n   $$\n", "indented `$$`"),
        ("\n$$\n\\{x\\}\n$$\n", "mangled by GitHub"),
        ("Inline $$S <: T$$ bad\n", "mangled by GitHub"),
    ] {
        let err = validate_markdown_mathjax("gfm.md", md).unwrap_err();
        assert!(
            err.contains(needle),
            "expected `{needle}` in `{err}` for `{md}`"
        );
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
        validate_markdown_mathjax("c.md", "\n$$\nx + y\n")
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
    assert_eq!(summary.tables_checked, 0);
    assert!(format!("{summary:?}").contains("tables_checked: 0"));
    assert!(check_repo_mathjax(&dir.join("missing_subdir")).is_err());
    let bad_dir = temp_dir("unreadable");
    fs::write(bad_dir.join("bad_utf8.md"), [0xff_u8, 0xfe_u8]).unwrap();
    assert!(check_repo_mathjax(&bad_dir).is_err());
    let _ = fs::remove_dir_all(&bad_dir);

    let _ = fs::remove_dir_all(&dir);

    let ws_summary = check_repo_mathjax(&super::workspace_root()).unwrap();
    assert!(ws_summary.files_checked >= 50);
    assert!(ws_summary.expressions_checked >= 500);
    assert!(ws_summary.tables_checked >= 20);
}

#[test]
fn validates_gfm_tables_and_rejects_unescaped_pipes_and_column_mismatches() {
    let valid = concat!(
        "| Col A | Col B | Col C |\n",
        "| :--- | :---: | ---: |\n",
        "| `a \\| b` | `x \\|\\| y` | `&&&`/`\\|\\|\\|` |\n",
        "| plain \\\\ | `ok` | trailing \\| |\n",
        "\n",
        "> | Quoted A | Quoted B |\n",
        "> | --- | --- |\n",
        "> | `T \\| #err` | ok |\n",
        "\n",
        "```zed\n| not | a | table | row |\n| --- |\n```\n",
        "~~~\n| also | ignored |\n| --- | --- |\n| one |\n~~~\n",
    );
    assert_eq!(validate_markdown_mathjax("ok_tbl.md", valid).unwrap(), 0);

    for (md, needle) in [
        (
            "| A | B |\n| --- | --- |\n| `T | #atom` | ok |\n",
            "expected 2",
        ),
        (
            "| A | B |\n| --- | --- |\n| `&&&`/`|||` | ok |\n",
            "expected 2",
        ),
        (
            "| A | B | C |\n| --- | --- | --- |\n| plain \\\\| split | ok | cell |\n",
            "has 4 columns, expected 3",
        ),
        (
            "| A | B | C |\n| --- | --- | --- |\n| only | two |\n",
            "has 2 columns, expected 3",
        ),
        (
            "| A | B | C |\n| --- | --- |\n| 1 | 2 |\n",
            "header has 3 columns, delimiter has 2",
        ),
        (
            "| `A | B` | C |\n| --- | --- | --- |\n| 1 | 2 | 3 |\n",
            "unescaped `|` inside inline code span in markdown table header",
        ),
        (
            "| A | B | C |\n| --- | --- | --- |\n| `x | y` | only_two |\n",
            "unescaped `|` inside inline code span in markdown table row",
        ),
        (
            "> | A | B |\n> | --- | --- |\n> | bad | pipe | extra |\n",
            "has 3 columns, expected 2",
        ),
    ] {
        let err = validate_markdown_mathjax("bad_tbl.md", md).unwrap_err();
        assert!(
            err.contains(needle),
            "expected `{needle}` in `{err}` for `{md}`"
        );
    }
}
