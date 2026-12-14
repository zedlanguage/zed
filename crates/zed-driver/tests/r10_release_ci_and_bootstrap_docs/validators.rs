//! Structural YAML workflow validator and Markdown documentation hygiene
//! checkers for `.github/workflows/release-v0.0.1.yml`, `docs/BOOTSTRAPPING.md`,
//! and `docs/RELEASE_NOTES_v0.0.1.md`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

pub type CheckRes<T = ()> = Result<T, String>;

pub const EXPECTED_SEVEN_TARGETS: &[(&str, &str, &str)] = &[
    ("x86_64-linux", "zedc-x86_64-linux", "ubuntu-latest"),
    ("aarch64-linux", "zedc-aarch64-linux", "ubuntu-24.04-arm"),
    ("x86_64-macos", "zedc-x86_64-macos", "macos-15-intel"),
    ("aarch64-macos", "zedc-aarch64-macos", "macos-15"),
    (
        "x86_64-windows",
        "zedc-x86_64-windows.exe",
        "windows-latest",
    ),
    (
        "aarch64-windows",
        "zedc-aarch64-windows.exe",
        "windows-11-arm",
    ),
    ("wasm32-wasi", "zedc-wasm32-wasi.wasm", "ubuntu-latest"),
];

pub const EXPECTED_SELFHOST_SUITES: &[&str] = &[
    "zed/tests/selfhost_suite",
    "zed/tests/selfhost_suite_part2",
    "zed/tests/selfhost_suite_part3",
    "zed/tests/selfhost_suite_part4",
    "zed/tests/selfhost_suite_part5",
    "zed/tests/selfhost_suite_part6",
    "zed/tests/selfhost_suite_part7",
    "zed/tests/selfhost_suite_part8",
    "zed/tests/selfhost_suite_part9",
    "zed/tests/selfhost_suite_part10",
    "zed/tests/selfhost_suite_part11",
    "zed/tests/selfhost_suite_part12",
    "zed/tests/selfhost_suite_part13",
    "zed/tests/selfhost_suite_part14",
    "zed/tests/selfhost_suite_part15",
    "zed/tests/selfhost_bench_suite",
];

pub const MAX_DOC_LINES: usize = 500;

fn banned_vendor_tokens() -> [&'static str; 10] {
    [
        concat!("an", "thropic"),
        concat!("open", "ai"),
        concat!("clau", "de"),
        concat!("gem", "ini"),
        concat!("co", "dex"),
        concat!("op", "us"),
        concat!("son", "net"),
        concat!("car", "bon"),
        concat!("fab", "le"),
        concat!("ast", "ra"),
    ]
}

fn has_ascii_word(haystack_lower: &str, needle_lower: &str) -> bool {
    let hb = haystack_lower.as_bytes();
    let nb = needle_lower.as_bytes();
    if nb.is_empty() || nb.len() > hb.len() {
        return false;
    }
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    for i in 0..=(hb.len() - nb.len()) {
        if &hb[i..i + nb.len()] == nb {
            let left_ok = i == 0 || !is_word(hb[i - 1]);
            let right_ok = i + nb.len() == hb.len() || !is_word(hb[i + nb.len()]);
            if left_ok && right_ok {
                return true;
            }
        }
    }
    false
}

/// Checks text for forbidden host paths, legacy `zedlanguage/` URLs, and AI vendor names.
pub fn check_common_hygiene(label: &str, text: &str) -> CheckRes {
    let bad_paths = [
        concat!("/ho", "me/"),
        concat!("/Us", "ers/"),
        concat!("C:\\Us", "ers\\"),
    ];
    let bad_org = concat!("zed", "language/");
    let vendors = banned_vendor_tokens();
    for (idx, line) in text.lines().enumerate() {
        let ln = idx + 1;
        for pat in bad_paths {
            if line.contains(pat) {
                return Err(format!("{label}:{ln}: forbidden host path `{pat}`"));
            }
        }
        let lower = line.to_ascii_lowercase();
        if lower.contains(bad_org) {
            return Err(format!("{label}:{ln}: forbidden legacy org reference"));
        }
        for v in vendors {
            if has_ascii_word(&lower, v) {
                return Err(format!("{label}:{ln}: forbidden vendor/model token `{v}`"));
            }
        }
    }
    Ok(())
}

/// Detects legacy `R0`–`R9` DAG nomenclature tokens (such as `R8`, `R9-04c`, `R0..R9`).
pub fn find_legacy_ring_token(text: &str) -> Option<(usize, String)> {
    for (idx, line) in text.lines().enumerate() {
        let bytes = line.as_bytes();
        let mut i = 0;
        while i + 1 < bytes.len() {
            let prev_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            if prev_ok && bytes[i] == b'R' && bytes[i + 1].is_ascii_digit() {
                let after = bytes.get(i + 2).copied();
                let is_ring = match after {
                    None => true,
                    Some(b) if !b.is_ascii_alphanumeric() && b != b'_' => true,
                    _ => false,
                };
                if is_ring {
                    return Some((idx + 1, line[i..i + 2].to_owned()));
                }
            }
            i += 1;
        }
    }
    None
}

/// Verifies balanced fenced code blocks and valid MathJax `$` / `$$` pairs outside code.
pub fn validate_markdown_fences_and_math(label: &str, text: &str) -> CheckRes {
    let mut in_fence = false;
    let mut fence_start = 0usize;
    let mut in_block_math = false;
    let mut block_math_start = 0usize;
    for (idx, line) in text.lines().enumerate() {
        let ln = idx + 1;
        let trimmed = line.trim_start();
        if trimmed.starts_with("```") {
            in_fence = !in_fence;
            if in_fence {
                fence_start = ln;
            }
            continue;
        }
        if in_fence {
            continue;
        }
        if trimmed == "$$" {
            in_block_math = !in_block_math;
            if in_block_math {
                block_math_start = ln;
            }
            continue;
        }
        check_inline_math_balance(label, ln, line)?;
    }
    if in_fence {
        return Err(format!("{label}:{fence_start}: unclosed fenced code block"));
    }
    if in_block_math {
        return Err(format!(
            "{label}:{block_math_start}: unclosed `$$` MathJax block"
        ));
    }
    Ok(())
}

fn check_inline_math_balance(label: &str, ln: usize, line: &str) -> CheckRes {
    let bytes = line.as_bytes();
    let (mut i, mut in_code, mut dollars) = (0usize, false, 0usize);
    while i < bytes.len() {
        match bytes[i] {
            b'`' => {
                in_code = !in_code;
                i += 1;
            }
            b'\\' if !in_code => i += 2,
            b'$' if !in_code => {
                if bytes.get(i + 1) == Some(&b'$') {
                    i += 2;
                } else {
                    dollars += 1;
                    i += 1;
                }
            }
            _ => i += 1,
        }
    }
    if in_code {
        return Err(format!("{label}:{ln}: unclosed inline backtick span"));
    }
    if !dollars.is_multiple_of(2) {
        return Err(format!(
            "{label}:{ln}: unbalanced inline MathJax `$` delimiter"
        ));
    }
    Ok(())
}

/// Validates a Markdown release/bootstrap document for LOC, hygiene, links, fences, and MathJax.
pub fn validate_doc_hygiene(label: &str, text: &str) -> CheckRes {
    let line_count = text.lines().count();
    if line_count == 0 {
        return Err(format!("{label}: document is empty"));
    }
    if line_count > MAX_DOC_LINES {
        return Err(format!(
            "{label}: {line_count} LOC exceeds {MAX_DOC_LINES} LOC limit"
        ));
    }
    check_common_hygiene(label, text)?;
    if let Some((ln, tok)) = find_legacy_ring_token(text) {
        return Err(format!("{label}:{ln}: legacy DAG nomenclature `{tok}`"));
    }
    validate_markdown_fences_and_math(label, text)?;
    for (idx, line) in text.lines().enumerate() {
        if let Some(pos) = line.find("https://github.com/") {
            let tail = &line[pos + "https://github.com/".len()..];
            if !tail.starts_with("ZedPL/") {
                return Err(format!(
                    "{label}:{}: GitHub link must target ZedPL/ (`{tail}`)",
                    idx + 1
                ));
            }
        }
    }
    Ok(())
}

/// Structural YAML checks for GitHub Actions workflows: rejects tab indentation,
/// unbalanced `${{ ... }}`, duplicate top-level keys, and missing top-level sections.
pub fn validate_workflow_yaml_structure(yaml: &str) -> CheckRes {
    let mut top_keys = BTreeSet::new();
    let mut block_scalar_indent: Option<usize> = None;
    for (idx, raw) in yaml.lines().enumerate() {
        let ln = idx + 1;
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let indent = raw.len() - raw.trim_start_matches(' ').len();
        if let Some(base) = block_scalar_indent {
            if indent > base {
                check_expr_delimiters(ln, raw)?;
                continue;
            }
            block_scalar_indent = None;
        }
        if raw.starts_with('\t') || raw[..indent].contains('\t') {
            return Err(format!("workflow:{ln}: forbidden tab indentation in YAML"));
        }
        if trimmed.starts_with('#') {
            continue;
        }
        check_expr_delimiters(ln, raw)?;
        if indent == 0 {
            let Some((key, _)) = trimmed.split_once(':') else {
                return Err(format!("workflow:{ln}: expected top-level `key:` mapping"));
            };
            if !top_keys.insert(key.trim().to_owned()) {
                return Err(format!("workflow:{ln}: duplicate top-level key `{key}`"));
            }
        }
        if trimmed.ends_with(": |") || trimmed.ends_with(": |-") || trimmed.ends_with(": >") {
            block_scalar_indent = Some(indent);
        }
    }
    for req in ["name", "on", "permissions", "jobs"] {
        if !top_keys.contains(req) {
            return Err(format!("workflow missing required top-level key `{req}:`"));
        }
    }
    Ok(())
}

fn check_expr_delimiters(ln: usize, line: &str) -> CheckRes {
    let opens = line.matches("${{").count();
    let closes = line.matches("}}").count();
    if opens != closes {
        return Err(format!(
            "workflow:{ln}: unbalanced GitHub Actions expression delimiters (`${{{{`={opens}, `}}}}`={closes})"
        ));
    }
    Ok(())
}

#[derive(Debug, Default)]
struct MatrixEntry {
    target_id: String,
    artifact_name: String,
    runs_on: String,
    is_wasi: bool,
    run_fixpoint: bool,
}

fn parse_matrix_entries(yaml: &str) -> Vec<MatrixEntry> {
    let mut entries = Vec::new();
    let mut current: Option<MatrixEntry> = None;
    let mut in_include = false;
    for raw in yaml.lines() {
        let t = raw.trim();
        if t == "include:" {
            in_include = true;
            continue;
        }
        if !in_include {
            continue;
        }
        if t.starts_with("steps:") {
            break;
        }
        if let Some(rest) = t.strip_prefix("- target_id:") {
            if let Some(prev) = current.take() {
                entries.push(prev);
            }
            current = Some(MatrixEntry {
                target_id: rest.trim().to_owned(),
                ..MatrixEntry::default()
            });
        } else if let Some(entry) = current.as_mut() {
            if let Some(v) = t.strip_prefix("artifact_name:") {
                entry.artifact_name = v.trim().to_owned();
            } else if let Some(v) = t.strip_prefix("runs_on:") {
                entry.runs_on = v.trim().to_owned();
            } else if let Some(v) = t.strip_prefix("is_wasi:") {
                entry.is_wasi = v.trim() == "true";
            } else if let Some(v) = t.strip_prefix("run_fixpoint:") {
                entry.run_fixpoint = v.trim() == "true";
            }
        }
    }
    if let Some(last) = current {
        entries.push(last);
    }
    entries
}

/// Validates every release-engineering requirement on `.github/workflows/release-v0.0.1.yml`.
pub fn validate_release_workflow(yaml: &str, expected_toolchain: &str) -> CheckRes {
    validate_workflow_yaml_structure(yaml)?;
    check_common_hygiene("release-v0.0.1.yml", yaml)?;
    if yaml.contains("macos-13") {
        return Err("workflow references retired `macos-13` runner; use `macos-15-intel`".into());
    }
    for req in [
        "tags:",
        "\"v*\"",
        "workflow_dispatch:",
        "dry_run:",
        "actions/checkout@v5",
        "ZedPL/libzed",
        "dtolnay/rust-toolchain@master",
        expected_toolchain,
        "actions/upload-artifact@v4",
        "actions/download-artifact@v4",
        "check --deny-warnings",
        "test --no-cache",
        "r8_stage2_3_fixpoint",
        "wasm-validate",
        "wasmtime run",
        "SHA256SUMS.txt",
        "sha256sum -c SHA256SUMS.txt",
        "docs/RELEASE_NOTES_v0.0.1.md",
        "gh release create",
        "--repo ZedPL/zedc",
        "inputs.dry_run != true",
        "https://github.com/ZedPL/zedc",
        "https://zedlang.org/",
    ] {
        if !yaml.contains(req) {
            return Err(format!("release workflow missing required token `{req}`"));
        }
    }
    let entries = parse_matrix_entries(yaml);
    if entries.len() != EXPECTED_SEVEN_TARGETS.len() {
        return Err(format!(
            "expected {} matrix targets, found {}",
            EXPECTED_SEVEN_TARGETS.len(),
            entries.len()
        ));
    }
    for &(tid, art, runner) in EXPECTED_SEVEN_TARGETS {
        let Some(found) = entries.iter().find(|e| e.target_id == tid) else {
            return Err(format!("matrix missing target `{tid}`"));
        };
        if found.artifact_name != art || found.runs_on != runner {
            return Err(format!(
                "matrix mismatch for `{tid}`: got ({}, {}), want ({art}, {runner})",
                found.artifact_name, found.runs_on
            ));
        }
        if tid == "x86_64-linux" && !found.run_fixpoint {
            return Err("x86_64-linux must enable `run_fixpoint: true`".into());
        }
        if tid == "wasm32-wasi" && !found.is_wasi {
            return Err("wasm32-wasi must enable `is_wasi: true`".into());
        }
    }
    let test_pos = yaml
        .find("test --no-cache")
        .ok_or("missing test --no-cache")?;
    let wasi_pos = yaml.find("wasm-validate").ok_or("missing wasm-validate")?;
    let upload_pos = yaml
        .find("name: Upload verified release artifact")
        .ok_or("missing upload artifact step")?;
    if test_pos >= upload_pos || wasi_pos >= upload_pos {
        return Err("self-test and wasm-validate MUST run before uploading artifacts".into());
    }
    validate_selfhost_suites_in_jobs(yaml)?;
    Ok(())
}

fn validate_selfhost_suites_in_jobs(yaml: &str) -> CheckRes {
    if yaml.contains("if [ -d zed/tests/selfhost_suite_part8 ]") {
        return Err("workflow contains duplicate conditional `selfhost_suite_part8` block".into());
    }
    let split_marker = "name: Build, validate (wasm-validate), and execute (wasmtime)";
    let Some((native_part, wasi_part)) = yaml.split_once(split_marker) else {
        return Err("workflow missing WASI validation step marker".into());
    };
    for &suite in EXPECTED_SELFHOST_SUITES {
        let needle = format!("{suite} ");
        let needle_nl = format!(
            "{suite}
"
        );
        let needle_semi = format!("{suite};");
        let has_native = native_part.contains(&needle)
            || native_part.contains(&needle_nl)
            || native_part.contains(&needle_semi);
        let has_wasi = wasi_part.contains(&needle)
            || wasi_part.contains(&needle_nl)
            || wasi_part.contains(&needle_semi);
        if !has_native {
            return Err(format!(
                "native release job missing required suite `{suite}`"
            ));
        }
        if !has_wasi {
            return Err(format!("WASI release job missing required suite `{suite}`"));
        }
    }
    let bench_glob = "zed/tests/selfhost_bench_suite/b0[1-8]_*.zed";
    if !native_part.contains(bench_glob) || !wasi_part.contains(bench_glob) {
        return Err(
            "both native and WASI jobs must run `selfhost_bench_suite` bench modules".into(),
        );
    }
    let arch_test = "zed/lib/arch/arch_test.zed";
    if !native_part.contains(arch_test) || !wasi_part.contains(arch_test) {
        return Err("both native and WASI jobs must run `zed/lib/arch/arch_test.zed`".into());
    }
    Ok(())
}
