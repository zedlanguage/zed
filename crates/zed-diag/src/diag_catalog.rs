//! Offline diagnostic rule catalog (`design/04-07 §6–§7`) powering
//! `zedc explain [--json] <rule-id>` and agent self-service rule lookup.

use std::fmt::Write as _;

use crate::diag_catalog_part1::RULES_PART1;
use crate::diag_catalog_part2::RULES_PART2;
use crate::diag_catalog_part3::RULES_PART3;
use crate::model::Severity;
use crate::render_json::write_json_str;
use crate::repair::RepairSafety;
use crate::sanitize::push_sanitized_inline;

const TOTAL_RULES: usize = RULES_PART1.len() + RULES_PART2.len() + RULES_PART3.len();

const fn str_gt(a: &str, b: &str) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let len = if ab.len() < bb.len() {
        ab.len()
    } else {
        bb.len()
    };
    let mut i = 0;
    while i < len {
        if ab[i] != bb[i] {
            return ab[i] > bb[i];
        }
        i += 1;
    }
    ab.len() > bb.len()
}

const fn concat_rules() -> [RuleExplain; TOTAL_RULES] {
    let mut out = [RULES_PART1[0]; TOTAL_RULES];
    let mut i = 0;
    while i < RULES_PART1.len() {
        out[i] = RULES_PART1[i];
        i += 1;
    }
    let mut j = 0;
    while j < RULES_PART2.len() {
        out[RULES_PART1.len() + j] = RULES_PART2[j];
        j += 1;
    }
    let mut m = 0;
    while m < RULES_PART3.len() {
        out[RULES_PART1.len() + RULES_PART2.len() + m] = RULES_PART3[m];
        m += 1;
    }
    // Const insertion sort guarantees strict ASCII ordering for `binary_search_by_key`.
    let mut k = 1;
    while k < TOTAL_RULES {
        let key = out[k];
        let mut p = k;
        while p > 0 && str_gt(out[p - 1].code, key.code) {
            out[p] = out[p - 1];
            p -= 1;
        }
        out[p] = key;
        k += 1;
    }
    out
}

static ALL_RULES: [RuleExplain; TOTAL_RULES] = concat_rules();

/// Structured offline explanation entry for a permanent Zed diagnostic rule code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RuleExplain {
    /// Permanent diagnostic code (e.g. `"E_UNHANDLED_FAILURE"`).
    pub code: &'static str,
    /// Concise human-readable rule title.
    pub title: &'static str,
    /// Default severity (`Error` or `Warning`).
    pub severity: Severity,
    /// Concise explanation of why the compiler emits this diagnostic.
    pub summary: &'static str,
    /// Normative specification reference under `design/`.
    pub spec_ref: &'static str,
    /// Minimal surface Zed snippet that triggers this diagnostic.
    pub bad_example: &'static str,
    /// Minimal surface Zed snippet that satisfies the rule cleanly.
    pub good_example: &'static str,
    /// Typical [`RepairSafety`] tier of repairs resolving this diagnostic.
    pub typical_safety: RepairSafety,
}

impl RuleExplain {
    /// Renders a concise plain-text explanation suitable for `zedc explain <rule-id>`.
    #[must_use]
    pub fn render_plain(&self) -> String {
        let mut out = String::with_capacity(256);
        let _ = writeln!(out, "{} [{}] — {}", self.code, self.severity, self.title);
        let _ = writeln!(out, "spec: {}", self.spec_ref);
        let _ = writeln!(out, "typical-repair-safety: {}", self.typical_safety);
        let _ = writeln!(out, "summary: {}", self.summary);
        out.push_str("bad:  ");
        push_sanitized_inline(&mut out, self.bad_example);
        out.push('\n');
        out.push_str("good: ");
        push_sanitized_inline(&mut out, self.good_example);
        out.push('\n');
        out
    }

    /// Renders this rule entry as a deterministic RFC 8259 JSON object.
    #[must_use]
    pub fn render_json(&self) -> String {
        let mut out = String::with_capacity(320);
        write_rule_json(&mut out, self);
        out
    }
}

/// Returns the complete statically sorted offline rule catalog.
#[must_use]
pub fn all_rules() -> &'static [RuleExplain] {
    &ALL_RULES
}

/// Looks up a diagnostic rule explanation by code in `O(log R)` time.
///
/// Matches exact canonical codes first and falls back to trimmed uppercase lookup
/// so CLI callers passing lowercase `e_type_mismatch` succeed deterministically.
#[must_use]
pub fn lookup_rule(code: &str) -> Option<&'static RuleExplain> {
    let trimmed = code.trim();
    if let Ok(idx) = ALL_RULES.binary_search_by_key(&trimmed, |r| r.code) {
        return ALL_RULES.get(idx);
    }
    if !trimmed.bytes().any(|b| b.is_ascii_lowercase()) {
        return None;
    }
    let upper = trimmed.to_ascii_uppercase();
    let key = upper.as_str();
    ALL_RULES
        .binary_search_by_key(&key, |r| r.code)
        .ok()
        .and_then(|idx| ALL_RULES.get(idx))
}

/// Renders the entire offline rule catalog as a deterministic JSON array.
#[must_use]
pub fn render_all_rules_json() -> String {
    let mut out = String::with_capacity(ALL_RULES.len().saturating_mul(256) + 2);
    out.push('[');
    for (idx, rule) in ALL_RULES.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        write_rule_json(&mut out, rule);
    }
    out.push(']');
    out
}

fn write_rule_json(out: &mut String, rule: &RuleExplain) {
    out.push_str("{\"code\":");
    write_json_str(out, rule.code);
    out.push_str(",\"title\":");
    write_json_str(out, rule.title);
    out.push_str(",\"severity\":");
    write_json_str(out, rule.severity.as_str());
    out.push_str(",\"summary\":");
    write_json_str(out, rule.summary);
    out.push_str(",\"spec_ref\":");
    write_json_str(out, rule.spec_ref);
    out.push_str(",\"bad_example\":");
    write_json_str(out, rule.bad_example);
    out.push_str(",\"good_example\":");
    write_json_str(out, rule.good_example);
    out.push_str(",\"typical_safety\":");
    write_json_str(out, rule.typical_safety.as_str());
    out.push('}');
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn concat_rules_matches_static_catalog() {
        let built = concat_rules();
        assert_eq!(built.as_slice(), all_rules());
        assert!(str_gt("E_AB", "E_A"));
        assert!(!str_gt("E_A", "E_AB"));
        assert!(!str_gt("E_A", "E_A"));
    }
}
