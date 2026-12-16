//! Workspace-wide diagnostic catalog completeness verification (`R9-04c`).
//!
//! Scans every production Rust source file under `crates/*/src/**/*.rs`
//! (skipping test-only files and `#[cfg(test)]` items) and asserts that 100%
//! of emitted `E_*`, `W_*`, and `R_*` diagnostic codes exist in `zed-diag`'s
//! offline catalog with structured metadata, zero duplicates, and fail-closed
//! rejection of unknown codes.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_diag::{RuleIndex, Severity, all_rules, lookup_rule};

type TestRes = Result<(), Box<dyn Error>>;

fn collect_prod_rs_files(crates_dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    let mut crate_dirs: Vec<PathBuf> = fs::read_dir(crates_dir)?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.is_dir())
        .collect();
    crate_dirs.sort();

    let mut stack = Vec::new();
    for cdir in crate_dirs {
        let src = cdir.join("src");
        if src.is_dir() {
            stack.push(src);
        }
    }
    while let Some(dir) = stack.pop() {
        let mut entries: Vec<PathBuf> = fs::read_dir(&dir)?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .collect();
        entries.sort();
        for path in entries {
            if path.is_dir() {
                stack.push(path);
            } else if is_prod_rs_file(&path) {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

fn is_prod_rs_file(path: &Path) -> bool {
    if path.extension().and_then(|e| e.to_str()) != Some("rs") {
        return false;
    }
    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
    !(name == "tests.rs" || name.ends_with("_tests.rs") || name.ends_with("_test.rs"))
}

fn is_diag_code_literal(lit: &str) -> bool {
    let prefix_ok = lit.starts_with("E_") || lit.starts_with("W_") || lit.starts_with("R_");
    prefix_ok
        && lit.len() >= 4
        && lit
            .bytes()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
}

fn skip_cfg_test_item(bytes: &[u8], mut i: usize) -> usize {
    // Advance past any chained attributes until item start.
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if bytes.get(i..i + 2) == Some(b"#[") {
            let mut d = 1usize;
            i += 2;
            while i < bytes.len() && d > 0 {
                match bytes[i] {
                    b'[' => d += 1,
                    b']' => d -= 1,
                    _ => {}
                }
                i += 1;
            }
            continue;
        }
        break;
    }
    let mut brace_depth = 0usize;
    let mut saw_brace = false;
    while i < bytes.len() {
        match bytes[i] {
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'"' => {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                i = (i + 1).min(bytes.len());
            }
            b'{' => {
                saw_brace = true;
                brace_depth += 1;
                i += 1;
            }
            b'}' if saw_brace => {
                brace_depth = brace_depth.saturating_sub(1);
                i += 1;
                if brace_depth == 0 {
                    return i;
                }
            }
            b';' if !saw_brace => return i + 1,
            _ => i += 1,
        }
    }
    i
}

fn extract_prod_diag_codes(src: &str, out: &mut BTreeSet<String>) {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes.get(i..i + 2) == Some(b"//") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes.get(i..i + 2) == Some(b"/*") {
            let mut d = 1usize;
            i += 2;
            while i < bytes.len() && d > 0 {
                if bytes.get(i..i + 2) == Some(b"/*") {
                    d += 1;
                    i += 2;
                } else if bytes.get(i..i + 2) == Some(b"*/") {
                    d -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }
        if bytes.get(i..i + 12) == Some(b"#[cfg(test)]") {
            i = skip_cfg_test_item(bytes, i + 12);
            continue;
        }
        if bytes[i] == b'"' {
            let start = i + 1;
            let mut end = start;
            while end < bytes.len() && bytes[end] != b'"' {
                if bytes[end] == b'\\' && end + 1 < bytes.len() {
                    end += 2;
                } else {
                    end += 1;
                }
            }
            if end < bytes.len() {
                let lit = &src[start..end];
                if is_diag_code_literal(lit) {
                    out.insert(lit.to_owned());
                }
            }
            i = (end + 1).min(bytes.len());
            continue;
        }
        i += 1;
    }
}

#[test]
fn workspace_emitted_diag_codes_are_100_percent_cataloged() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .ok_or("cannot locate workspace root")?;
    let files = collect_prod_rs_files(&root.join("crates"))?;
    assert!(files.len() >= 100, "expected workspace crate source files");

    let mut emitted = BTreeSet::new();
    for path in &files {
        let text = fs::read_to_string(path)?;
        extract_prod_diag_codes(&text, &mut emitted);
    }
    assert!(
        emitted.len() >= 360,
        "expected >= 360 distinct emitted codes, found {}",
        emitted.len()
    );

    let mut missing = Vec::new();
    for code in &emitted {
        if lookup_rule(code).is_none() {
            missing.push(code.clone());
        }
    }
    assert!(
        missing.is_empty(),
        "uncataloged emitted diagnostic codes ({}): {:?}",
        missing.len(),
        missing
    );

    let rules = all_rules();
    let mut seen = BTreeSet::new();
    for pair in rules.windows(2) {
        assert!(
            pair[0].code < pair[1].code,
            "catalog not strictly sorted: {} >= {}",
            pair[0].code,
            pair[1].code
        );
    }
    for rule in rules {
        assert!(
            seen.insert(rule.code),
            "duplicate catalog code {}",
            rule.code
        );
        assert!(!rule.title.is_empty());
        assert!(!rule.summary.is_empty());
        assert!(!rule.repair_hint().is_empty());
        assert!(rule.spec_ref.starts_with("design/"));
        let expected_sev = if rule.code.starts_with("E_") {
            Severity::Error
        } else if rule.code.starts_with("W_") {
            Severity::Warning
        } else {
            Severity::Remark
        };
        assert_eq!(
            rule.severity, expected_sev,
            "severity mismatch for {}",
            rule.code
        );
        let json = rule.render_json();
        assert!(json.contains("\"repair_hint\":"));
        assert!(json.contains(rule.code));
        assert_eq!(lookup_rule(rule.code), Some(rule));
        assert_eq!(lookup_rule(&rule.code.to_ascii_lowercase()), Some(rule));
    }
    Ok(())
}

#[test]
fn nonexistent_sentinel_fails_lookup_closed() {
    assert_eq!(lookup_rule("E_NONEXISTENT_SENTINEL"), None);
    assert_eq!(lookup_rule("e_nonexistent_sentinel"), None);
    assert_eq!(lookup_rule(""), None);
    assert_eq!(lookup_rule("   "), None);

    let idx = RuleIndex::from_codes(
        all_rules()
            .iter()
            .map(|r| r.code.to_owned())
            .collect::<Vec<_>>(),
    );
    assert_eq!(idx.get("E_NONEXISTENT_SENTINEL"), None);
    assert!(idx.get("E_TYPE_MISMATCH").is_some());
}

#[test]
fn unregistered_emitted_code_is_detected_by_completeness_scanner() {
    let fake_src =
        r#"pub const E_AUDIT_UNREGISTERED_SENTINEL: &str = "E_AUDIT_UNREGISTERED_SENTINEL";"#;
    let mut extracted = BTreeSet::new();
    extract_prod_diag_codes(fake_src, &mut extracted);
    assert!(extracted.contains("E_AUDIT_UNREGISTERED_SENTINEL"));
    assert!(
        lookup_rule("E_AUDIT_UNREGISTERED_SENTINEL").is_none(),
        "unregistered sentinel must fail catalog lookup closed"
    );
}
