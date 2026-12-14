//! Zero-external-dependency Anti-Cheating Formal Verification Baseline Gate for
//! `verify/lean/ZedVerify.lean` and `verify/lean/baseline.lock`.
//!
//! Enforces fail-closed invariants:
//! 1. Strips Lean 4 `--` line comments, nested `/- ... -/` block comments, and
//!    string literals (failing closed on unterminated comments or strings).
//! 2. Bans every proof-bypass construct (`sorry`, `admit`, `axiom`, `unsafe`,
//!    `@[implemented_by`, `@[extern`, `partial def`, `opaque`, `native_decide`,
//!    `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
//! 3. Verifies every `#print axioms <name>` guard matches a real theorem and
//!    no `#guard_msgs` block approves `sorryAx`/`Lean.ofReduceBool`/`Lean.trustCompiler`.
//! 4. Locks deterministic SHA-256 digests of canonical theorem signatures,
//!    critical definitions, and axiom guards against `verify/lean/baseline.lock`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use crate::lean_gate_sha256::sha256_hex;

/// Relative path to the Lean 4 formal verification artifact.
pub(crate) const LEAN_VERIFY_REL: &str = "verify/lean/ZedVerify.lean";

/// Relative path to the committed anti-cheating baseline lockfile.
pub(crate) const LEAN_LOCK_REL: &str = "verify/lean/baseline.lock";

/// One forbidden proof-bypass token detected outside comments and string literals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ForbiddenHit {
    /// 1-based line number in the Lean source.
    pub(crate) line: usize,
    /// Forbidden construct label.
    pub(crate) construct: &'static str,
}

/// Extracted deterministic formal-verification baseline snapshot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LeanBaseline {
    /// Number of canonical `theorem` declarations extracted.
    pub(crate) theorem_count: usize,
    /// Number of `#print axioms <name>` guards verified.
    pub(crate) axiom_guard_count: usize,
    /// Number of critical definitions (`def`, `inductive`, `structure`, `abbrev`, `class`).
    pub(crate) definition_count: usize,
    /// SHA-256 digest over sorted canonical `theorem <name> : <sig>` lines.
    pub(crate) theorems_sha256: String,
    /// SHA-256 digest over sorted canonical critical definitions.
    pub(crate) definitions_sha256: String,
    /// SHA-256 digest over sorted `#print axioms <name>` guards.
    pub(crate) axiom_guards_sha256: String,
    /// Combined SHA-256 over the three section digests and counts.
    pub(crate) combined_sha256: String,
}

/// Strips Lean 4 `--` line comments, nested `/- ... -/` block comments, and `"..."`
/// string literals while preserving newlines for exact 1-based line numbers.
pub(crate) fn strip_lean_comments_and_strings(src: &str) -> Result<String, String> {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut in_str = false;
    while i < bytes.len() {
        if in_str {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                if bytes[i + 1] == b'\n' {
                    out.push('\n');
                }
                i += 2;
            } else if bytes[i] == b'"' {
                in_str = false;
                out.push(' ');
                i += 1;
            } else {
                if bytes[i] == b'\n' {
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
            i += 2;
        } else if bytes.get(i..i + 2) == Some(b"--") {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if bytes[i] == b'"' {
            in_str = true;
            i += 1;
        } else {
            let ch = src[i..].chars().next().unwrap_or(' ');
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
    match tok {
        "sorry" => Some("sorry"),
        "admit" => Some("admit"),
        "axiom" => Some("axiom"),
        "unsafe" => Some("unsafe"),
        "opaque" => Some("opaque"),
        "native_decide" => Some("native_decide"),
        "sorryAx" => Some("sorryAx"),
        "Lean.ofReduceBool" => Some("Lean.ofReduceBool"),
        "Lean.trustCompiler" => Some("Lean.trustCompiler"),
        _ => None,
    }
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
    is_critical_def_line(b)
        || b.starts_with("theorem ")
        || b.starts_with("lemma ")
        || b.starts_with("namespace ")
        || b.starts_with("end ")
        || b.starts_with("section ")
        || b.starts_with("#print ")
        || b.starts_with("#guard_msgs")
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
        "v1\ntheorems={}\naxioms={}\ndefs={}\n{theorems_sha256}\n{definitions_sha256}\n{axiom_guards_sha256}\n",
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

/// Verifies `src` against the committed `lock_text`, failing closed on any tamper,
/// forbidden bypass construct, weakened theorem signature, or removed `#print axioms` guard.
pub(crate) fn verify_lean_baseline(src: &str, lock_text: &str) -> Result<LeanBaseline, String> {
    let actual = compute_lean_baseline(src)?;
    let expected = format_baseline_lock(&actual);
    if lock_text.trim() != expected.trim() {
        return Err(format!(
            "Lean baseline mismatch against `{LEAN_LOCK_REL}`:\n  actual theorems={} axioms={} defs={} combined={}\n  run `cargo run -p xtask -- update-lean-baseline` after auditing proof changes",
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
