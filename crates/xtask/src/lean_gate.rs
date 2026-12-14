//! Zero-external-dependency Anti-Cheating Formal Verification Baseline Gate for
//! `verify/lean/ZedVerify.lean` and `verify/lean/baseline.lock`.
//!
//! Enforces fail-closed invariants: strips `--` / nested `/- -/` comments, char/string
//! literals, bans proof-bypass constructs (`sorry`, `admit`, `axiom`, `unsafe`,
//! `@[implemented_by`, `@[extern`, `partial def`, `opaque`, `native_decide`, `sorryAx`),
//! checks `#print axioms` / `#guard_msgs`, and locks SHA-256 digests against `baseline.lock`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use crate::lean_gate_sha256::sha256_hex;

pub(crate) const LEAN_VERIFY_REL: &str = "verify/lean/ZedVerify.lean";
pub(crate) const LEAN_LOCK_REL: &str = "verify/lean/baseline.lock";

/// One forbidden proof-bypass token detected outside comments and string literals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ForbiddenHit {
    pub(crate) line: usize,
    pub(crate) construct: &'static str,
}

/// Extracted deterministic formal-verification baseline snapshot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LeanBaseline {
    pub(crate) theorem_count: usize,
    pub(crate) axiom_guard_count: usize,
    pub(crate) definition_count: usize,
    pub(crate) theorems_sha256: String,
    pub(crate) definitions_sha256: String,
    pub(crate) axiom_guards_sha256: String,
    pub(crate) combined_sha256: String,
}

/// Strips Lean 4 `--` line comments, nested `/- ... -/` block comments, and `"..."`
/// string literals while preserving newlines for exact 1-based line numbers.
pub(crate) fn strip_lean_comments_and_strings(src: &str) -> Result<String, String> {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let (mut i, mut depth, mut in_str, mut prev_ident) = (0usize, 0usize, false, false);
    while i < bytes.len() {
        if in_str {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                if bytes[i + 1] == b'\n' {
                    out.push('\n');
                }
                i += 2;
            } else {
                if bytes[i] == b'"' {
                    in_str = false;
                    out.push(' ');
                } else if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if depth > 0 {
            if bytes.get(i..i + 2) == Some(b"/-") {
                depth += 1;
                i += 2;
            } else if bytes.get(i..i + 2) == Some(b"-/") {
                depth -= 1;
                if depth == 0 {
                    out.push(' ');
                }
                i += 2;
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
        } else if bytes.get(i..i + 2) == Some(b"/-") {
            depth = 1;
            prev_ident = false;
            i += 2;
        } else if bytes.get(i..i + 2) == Some(b"--") {
            prev_ident = false;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if !prev_ident
            && bytes[i] == b'\''
            && let Some(ni) = try_skip_lean_char_lit(src, i)
        {
            out.push(' ');
            prev_ident = false;
            i = ni;
        } else if bytes[i] == b'"' {
            in_str = true;
            prev_ident = false;
            i += 1;
        } else {
            let ch = src[i..].chars().next().unwrap_or(' ');
            prev_ident = ch.is_ascii() && is_ident_byte(ch as u8);
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    if depth > 0 {
        return Err("unterminated nested Lean block comment `/- ... -/`".to_owned());
    }
    if in_str {
        return Err("unterminated Lean string literal".to_owned());
    }
    Ok(out)
}

fn try_skip_lean_char_lit(src: &str, i: usize) -> Option<usize> {
    let b = src.as_bytes();
    if b.get(i + 1) == Some(&b'\\') {
        let mut j = i + 2;
        if b.get(j).copied().is_none_or(|c| c == b'\n') {
            return None;
        }
        j += 1;
        while j < b.len() && j <= i + 10 && b[j] != b'\'' && b[j] != b'\n' {
            j += 1;
        }
        return (b.get(j) == Some(&b'\'')).then_some(j + 1);
    }
    let ch = src.get(i + 1..)?.chars().next()?;
    if ch == '\n' || ch == '\'' {
        return None;
    }
    let end = i + 1 + ch.len_utf8();
    (b.get(end) == Some(&b'\'')).then_some(end + 1)
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}
fn is_qualified_ident_byte(b: u8) -> bool {
    is_ident_byte(b) || b == b'.'
}

/// Scans comment-and-string-stripped Lean source for every forbidden proof-bypass construct.
#[must_use]
pub(crate) fn scan_forbidden_constructs(stripped: &str) -> Vec<ForbiddenHit> {
    let mut hits = Vec::new();
    let bytes = stripped.as_bytes();
    let mut line = 1usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if bytes.get(i..i + 2) == Some(b"@[") {
            scan_attr_bracket_block(bytes, i + 2, line, &mut hits);
            i += 2;
            continue;
        }
        if is_ident_byte(b) {
            let start = i;
            while i < bytes.len() && is_qualified_ident_byte(bytes[i]) {
                i += 1;
            }
            let tok = &stripped[start..i];
            if let Some(label) = classify_forbidden_token(tok) {
                hits.push(ForbiddenHit {
                    line,
                    construct: label,
                });
            } else if tok == "attribute" {
                let j = skip_ascii_ws(bytes, i);
                if bytes.get(j) == Some(&b'[') {
                    scan_attr_bracket_block(bytes, j + 1, line, &mut hits);
                }
            } else if tok == "partial" && follows_partial_def(stripped, bytes, i) {
                hits.push(ForbiddenHit {
                    line,
                    construct: "partial def",
                });
            }
            continue;
        }
        i += 1;
    }
    hits
}

fn skip_ascii_ws(bytes: &[u8], mut j: usize) -> usize {
    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
        j += 1;
    }
    j
}

fn scan_attr_bracket_block(
    bytes: &[u8],
    mut j: usize,
    mut line: usize,
    hits: &mut Vec<ForbiddenHit>,
) {
    let mut depth = 1usize;
    while j < bytes.len() && depth > 0 {
        match bytes[j] {
            b'\n' => {
                line += 1;
                j += 1;
            }
            b'[' => {
                depth += 1;
                j += 1;
            }
            b']' => {
                depth -= 1;
                j += 1;
            }
            b if is_ident_byte(b) => {
                let start = j;
                while j < bytes.len() && is_ident_byte(bytes[j]) {
                    j += 1;
                }
                match &bytes[start..j] {
                    b"implemented_by" => hits.push(ForbiddenHit {
                        line,
                        construct: "@[implemented_by",
                    }),
                    b"extern" => hits.push(ForbiddenHit {
                        line,
                        construct: "@[extern",
                    }),
                    _ => {}
                }
            }
            _ => j += 1,
        }
    }
}

fn follows_partial_def(stripped: &str, bytes: &[u8], mut j: usize) -> bool {
    loop {
        j = skip_ascii_ws(bytes, j);
        let start = j;
        while j < bytes.len() && is_ident_byte(bytes[j]) {
            j += 1;
        }
        match &stripped[start..j] {
            "def" => return true,
            "private" | "protected" | "noncomputable" => continue,
            _ => return false,
        }
    }
}

fn classify_forbidden_token(tok: &str) -> Option<&'static str> {
    const FORBIDDEN: &[&str] = &[
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "opaque",
        "native_decide",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
    ];
    FORBIDDEN.iter().copied().find(|&k| k == tok)
}

fn check_guard_msgs_axioms(raw: &str) -> Result<(), String> {
    let bad = ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"];
    for (idx, line) in raw.lines().enumerate() {
        if line.contains("depends on axioms:") {
            for b in bad {
                if line.contains(b) {
                    return Err(format!(
                        "line {}: `#guard_msgs` axiom list contains forbidden `{b}`",
                        idx + 1
                    ));
                }
            }
        }
    }
    Ok(())
}

fn normalize_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn extract_decl_name(rest: &str) -> Option<&str> {
    let tok = rest.split_whitespace().next()?;
    let end = tok
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '\'' || c == '.'))
        .unwrap_or(tok.len());
    let name = &tok[..end];
    (!name.is_empty()).then_some(name)
}

fn extract_theorems_and_defs(
    stripped: &str,
) -> (BTreeMap<String, String>, Vec<String>, BTreeSet<String>) {
    let lines: Vec<&str> = stripped.lines().collect();
    let mut theorems: BTreeMap<String, String> = BTreeMap::new();
    let mut defs: Vec<String> = Vec::new();
    let mut guards: BTreeSet<String> = BTreeSet::new();
    let mut idx = 0usize;
    while idx < lines.len() {
        let t = lines[idx].trim();
        if let Some(rest) = t.strip_prefix("#print axioms ") {
            if let Some(name) = extract_decl_name(rest) {
                guards.insert(name.to_owned());
            }
            idx += 1;
            continue;
        }
        let body = strip_visibility_prefix(t);
        if let Some(rest) = body.strip_prefix("theorem ") {
            if let Some(name) = extract_decl_name(rest) {
                let mut sig = String::from(body);
                let mut j = idx + 1;
                while !sig.contains(":=") && j < lines.len() {
                    let next_t = lines[j].trim();
                    if next_t.starts_with("| ") || next_t == "|" || is_top_level_boundary(next_t) {
                        break;
                    }
                    sig.push(' ');
                    sig.push_str(next_t);
                    j += 1;
                }
                let header = sig.split(":=").next().unwrap_or(&sig);
                theorems.insert(name.to_owned(), normalize_ws(header));
                idx = j;
                continue;
            }
        } else if is_critical_def_line(body) {
            let mut block = String::from(body);
            let mut j = idx + 1;
            while j < lines.len() && !is_top_level_boundary(lines[j].trim()) {
                let next_t = lines[j].trim();
                if !next_t.is_empty() {
                    block.push(' ');
                    block.push_str(next_t);
                }
                j += 1;
            }
            defs.push(normalize_ws(&block));
            idx = j;
            continue;
        }
        idx += 1;
    }
    defs.sort();
    (theorems, defs, guards)
}

fn strip_visibility_prefix(t: &str) -> &str {
    let s = t
        .strip_prefix("private ")
        .or_else(|| t.strip_prefix("protected "))
        .unwrap_or(t);
    s.strip_prefix("noncomputable ").unwrap_or(s)
}

fn is_critical_def_line(body: &str) -> bool {
    ["def ", "inductive ", "structure ", "abbrev ", "class "]
        .iter()
        .any(|p| body.starts_with(p))
}

fn is_top_level_boundary(t: &str) -> bool {
    let b = strip_visibility_prefix(t);
    const PREFS: &[&str] = &[
        "theorem ",
        "lemma ",
        "namespace ",
        "end ",
        "section ",
        "#print ",
        "#guard_msgs",
    ];
    is_critical_def_line(b) || PREFS.iter().any(|p| b.starts_with(p))
}

/// Computes the full anti-cheating baseline snapshot from raw Lean 4 source,
/// failing closed on any forbidden proof-bypass construct or unmatched `#print axioms`.
pub(crate) fn compute_lean_baseline(src: &str) -> Result<LeanBaseline, String> {
    check_guard_msgs_axioms(src)?;
    let stripped = strip_lean_comments_and_strings(src)?;
    let hits = scan_forbidden_constructs(&stripped);
    if !hits.is_empty() {
        let list = hits
            .iter()
            .map(|h| format!("line {}: `{}`", h.line, h.construct))
            .collect::<Vec<_>>()
            .join(", ");
        return Err(format!("forbidden Lean proof-bypass construct(s): {list}"));
    }
    let (theorems, defs, guards) = extract_theorems_and_defs(&stripped);
    if theorems.is_empty() {
        return Err("no `theorem` declarations found in Lean source".to_owned());
    }
    for g in &guards {
        let short = g.rsplit('.').next().unwrap_or(g);
        if !theorems.contains_key(g) && !theorems.contains_key(short) {
            return Err(format!(
                "`#print axioms {g}` does not match any extracted theorem"
            ));
        }
    }
    let thm_blob = theorems.values().cloned().collect::<Vec<_>>().join("\n");
    let def_blob = defs.join("\n");
    let grd_blob = guards.iter().cloned().collect::<Vec<_>>().join("\n");
    let theorems_sha256 = sha256_hex(thm_blob.as_bytes());
    let definitions_sha256 = sha256_hex(def_blob.as_bytes());
    let axiom_guards_sha256 = sha256_hex(grd_blob.as_bytes());
    let combined_src = format!(
        "v1\ntheorems={}\naxioms={}\ndefs={}\n{theorems_sha256}\n\
         {definitions_sha256}\n{axiom_guards_sha256}\n",
        theorems.len(),
        guards.len(),
        defs.len(),
    );
    let combined_sha256 = sha256_hex(combined_src.as_bytes());
    Ok(LeanBaseline {
        theorem_count: theorems.len(),
        axiom_guard_count: guards.len(),
        definition_count: defs.len(),
        theorems_sha256,
        definitions_sha256,
        axiom_guards_sha256,
        combined_sha256,
    })
}

/// Formats `baseline` into the deterministic `verify/lean/baseline.lock` text.
#[must_use]
pub(crate) fn format_baseline_lock(b: &LeanBaseline) -> String {
    format!(
        "# Formal Verification Anti-Cheating Baseline Lockfile\n\
         # Regenerate after audited Lean proof changes via:\n\
         #   cargo run -p xtask -- update-lean-baseline\n\
         schema_version = 1\n\
         file = \"{LEAN_VERIFY_REL}\"\n\
         theorem_count = {}\n\
         axiom_guard_count = {}\n\
         definition_count = {}\n\
         theorems_sha256 = \"{}\"\n\
         definitions_sha256 = \"{}\"\n\
         axiom_guards_sha256 = \"{}\"\n\
         combined_sha256 = \"{}\"\n",
        b.theorem_count,
        b.axiom_guard_count,
        b.definition_count,
        b.theorems_sha256,
        b.definitions_sha256,
        b.axiom_guards_sha256,
        b.combined_sha256,
    )
}

/// Verifies `src` against `lock_text`, failing closed on tamper or removed guards.
pub(crate) fn verify_lean_baseline(src: &str, lock_text: &str) -> Result<LeanBaseline, String> {
    let actual = compute_lean_baseline(src)?;
    let expected = format_baseline_lock(&actual);
    if lock_text.trim() != expected.trim() {
        return Err(format!(
            "Lean baseline mismatch against `{LEAN_LOCK_REL}`:\n  actual theorems={} axioms={} \
             defs={} combined={}\n  run `cargo run -p xtask -- update-lean-baseline` \
             after auditing proof changes",
            actual.theorem_count,
            actual.axiom_guard_count,
            actual.definition_count,
            actual.combined_sha256
        ));
    }
    Ok(actual)
}

/// Runs the anti-cheating baseline gate against workspace files on disk.
pub(crate) fn check_lean_baseline_files(root: &Path) -> Result<LeanBaseline, String> {
    let lean_path = root.join(LEAN_VERIFY_REL);
    let lock_path = root.join(LEAN_LOCK_REL);
    let src = fs::read_to_string(&lean_path)
        .map_err(|e| format!("failed reading {}: {e}", lean_path.display()))?;
    let lock = fs::read_to_string(&lock_path)
        .map_err(|e| format!("failed reading {}: {e}", lock_path.display()))?;
    verify_lean_baseline(&src, &lock)
}

/// Regenerates `verify/lean/baseline.lock` after verifying `ZedVerify.lean` has zero bypasses.
pub(crate) fn update_lean_baseline_files(root: &Path) -> Result<LeanBaseline, String> {
    let lean_path = root.join(LEAN_VERIFY_REL);
    let lock_path = root.join(LEAN_LOCK_REL);
    let src = fs::read_to_string(&lean_path)
        .map_err(|e| format!("failed reading {}: {e}", lean_path.display()))?;
    let baseline = compute_lean_baseline(&src)?;
    fs::write(&lock_path, format_baseline_lock(&baseline))
        .map_err(|e| format!("failed writing {}: {e}", lock_path.display()))?;
    Ok(baseline)
}
