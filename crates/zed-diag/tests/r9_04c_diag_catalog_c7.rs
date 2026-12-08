//! Catalog completeness and contract tests for `C7`:
//! Verifies the 5 newly cataloged codes (`E_RES_RESERVED`, `E_SYN_BREAK_VALUE`,
//! `E_SYN_CARRY_FORWARD_KEYED`, `E_SYN_LOCAL_INITIAL`, `E_SYN_WILDCARD_INITIAL`)
//! and asserts that every `E_SYN_*`, `E_LEX_*`, and `E_RES_RESERVED` code emitted
//! in production syntax/workspace diagnostic converters resolves in `lookup_rule`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::Path;

use zed_diag::{Severity, all_rules, lookup_rule};

type TestRes = Result<(), Box<dyn Error>>;

const C7_CODES: [&str; 5] = [
    "E_RES_RESERVED",
    "E_SYN_BREAK_VALUE",
    "E_SYN_CARRY_FORWARD_KEYED",
    "E_SYN_LOCAL_INITIAL",
    "E_SYN_WILDCARD_INITIAL",
];

fn extract_diag_codes(src: &str, prefixes: &[&str]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let bytes = src.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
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
                if prefixes.iter().any(|p| lit.starts_with(p))
                    && lit
                        .bytes()
                        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                {
                    out.insert(lit.to_owned());
                }
            }
            i = end + 1;
        } else {
            i += 1;
        }
    }
    out
}

#[test]
fn c7_five_missing_codes_are_cataloged_sorted_and_renderable() -> TestRes {
    let rules = all_rules();
    for pair in rules.windows(2) {
        assert!(
            pair[0].code < pair[1].code,
            "catalog must remain strictly sorted: {} >= {}",
            pair[0].code,
            pair[1].code
        );
    }
    for code in C7_CODES {
        let entry = lookup_rule(code).ok_or_else(|| format!("missing catalog entry {code}"))?;
        assert_eq!(entry.code, code);
        assert_eq!(entry.severity, Severity::Error);
        assert_eq!(lookup_rule(&code.to_ascii_lowercase()), Some(entry));
        assert!(!entry.title.is_empty());
        assert!(!entry.summary.is_empty());
        assert!(!entry.bad_example.is_empty());
        assert!(!entry.good_example.is_empty());
        assert!(entry.spec_ref.starts_with("design/"));
        assert!(entry.render_plain().contains(code));
        assert!(entry.render_json().contains(code));
    }
    Ok(())
}

#[test]
fn every_emitted_syntax_and_reserved_diag_code_resolves_in_catalog() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .ok_or("cannot locate workspace root")?;

    let mut emitted = BTreeSet::new();
    for rel in [
        "crates/zed-syntax/src/diag_convert.rs",
        "crates/zed-syntax/src/diag_dot_assign.rs",
    ] {
        let text = fs::read_to_string(root.join(rel))?;
        emitted.extend(extract_diag_codes(&text, &["E_SYN_", "E_LEX_"]));
    }
    let ws_diags = fs::read_to_string(root.join("crates/zed-driver/src/workspace_diags.rs"))?;
    emitted.extend(extract_diag_codes(&ws_diags, &["E_RES_"]));

    assert!(
        emitted.contains("E_RES_RESERVED"),
        "expected E_RES_RESERVED in workspace_diags.rs"
    );
    for code in C7_CODES {
        assert!(emitted.contains(code), "expected emitted code {code}");
    }
    for code in &emitted {
        assert!(
            lookup_rule(code).is_some(),
            "emitted production diagnostic code `{code}` is missing from zed-diag catalog"
        );
    }
    Ok(())
}
