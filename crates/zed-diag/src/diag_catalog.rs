//! Offline diagnostic rule catalog (`design/04-07 §6–§7`) powering
//! `zedc explain [--json] <rule-id>` and agent self-service rule lookup.

use std::fmt::Write as _;

use crate::diag_catalog_part1::RULES_PART1;
use crate::diag_catalog_part2::RULES_PART2;
use crate::diag_catalog_part3::RULES_PART3;
use crate::diag_catalog_part4::RULES_PART4;
use crate::diag_catalog_part5::RULES_PART5;
use crate::diag_catalog_part6::RULES_PART6;
use crate::diag_catalog_part7::RULES_PART7;
use crate::diag_catalog_part8::RULES_PART8;
use crate::diag_catalog_part9::RULES_PART9;
use crate::model::Severity;
use crate::render_json::write_json_str;
use crate::repair::RepairSafety;
use crate::sanitize::push_sanitized_inline;

const PARTS: &[&[RuleExplain]] = &[
    &RULES_PART1,
    &RULES_PART2,
    RULES_PART3,
    RULES_PART4,
    RULES_PART5,
    RULES_PART6,
    RULES_PART7,
    RULES_PART8,
    RULES_PART9,
];

const fn total_rule_count() -> usize {
    let mut sum = 0;
    let mut p = 0;
    while p < PARTS.len() {
        sum += PARTS[p].len();
        p += 1;
    }
    sum
}

const TOTAL_RULES: usize = total_rule_count();
const INDEX_SLOTS: usize = 1024;
const INDEX_MASK: usize = INDEX_SLOTS - 1;
const EMPTY_SLOT: u16 = u16::MAX;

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

const fn hash_ascii_upper(s: &str) -> u64 {
    let bytes = s.as_bytes();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i].to_ascii_uppercase();
        h ^= b as u64;
        h = h.wrapping_mul(0x0100_0000_01b3);
        i += 1;
    }
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    h
}

const fn concat_rules() -> [RuleExplain; TOTAL_RULES] {
    let mut out = [RULES_PART1[0]; TOTAL_RULES];
    let mut dst = 0;
    let mut p = 0;
    while p < PARTS.len() {
        let slice = PARTS[p];
        let mut i = 0;
        while i < slice.len() {
            out[dst] = slice[i];
            dst += 1;
            i += 1;
        }
        p += 1;
    }
    // Const shell sort guarantees strict ASCII ordering for `all_rules()`.
    let mut gap = TOTAL_RULES / 2;
    while gap > 0 {
        let mut k = gap;
        while k < TOTAL_RULES {
            let key = out[k];
            let mut pos = k;
            while pos >= gap && str_gt(out[pos - gap].code, key.code) {
                out[pos] = out[pos - gap];
                pos -= gap;
            }
            out[pos] = key;
            k += 1;
        }
        gap /= 2;
    }
    out
}

const fn build_static_index(rules: &[RuleExplain; TOTAL_RULES]) -> [u16; INDEX_SLOTS] {
    let mut table = [EMPTY_SLOT; INDEX_SLOTS];
    let mut i = 0;
    while i < TOTAL_RULES {
        let mut slot = (hash_ascii_upper(rules[i].code) as usize) & INDEX_MASK;
        while table[slot] != EMPTY_SLOT {
            slot = (slot + 1) & INDEX_MASK;
        }
        table[slot] = i as u16;
        i += 1;
    }
    table
}

static ALL_RULES: [RuleExplain; TOTAL_RULES] = concat_rules();
static RULE_INDEX: [u16; INDEX_SLOTS] = build_static_index(&ALL_RULES);

/// Structured offline explanation entry for a permanent Zed diagnostic rule code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RuleExplain {
    /// Permanent diagnostic code (e.g. `"E_UNHANDLED_FAILURE"`).
    pub code: &'static str,
    /// Concise human-readable rule title.
    pub title: &'static str,
    /// Default severity (`Error`, `Warning`, or `Remark`).
    pub severity: Severity,
    /// Concise explanation of why the compiler emits this diagnostic.
    pub summary: &'static str,
    /// Normative specification reference under `design/`.
    pub spec_ref: &'static str,
    /// Minimal surface Zed snippet that triggers this diagnostic.
    pub bad_example: &'static str,
    /// Minimal surface Zed snippet or actionable hint that satisfies the rule cleanly.
    pub good_example: &'static str,
    /// Typical [`RepairSafety`] tier of repairs resolving this diagnostic.
    pub typical_safety: RepairSafety,
}

impl RuleExplain {
    /// Returns the concise actionable repair hint for this diagnostic rule.
    #[must_use]
    pub const fn repair_hint(&self) -> &'static str {
        self.good_example
    }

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
        let mut out = String::with_capacity(384);
        write_rule_json(&mut out, self);
        out
    }
}

/// Zero-allocation `O(1)` open-addressed index over an arbitrary slice of diagnostic codes.
#[derive(Clone, Debug)]
pub struct RuleIndex {
    codes: Vec<String>,
    slots: Vec<u32>,
    mask: usize,
}

impl RuleIndex {
    /// Builds an open-addressed power-of-2 index over `codes` in `O(N)` time.
    #[must_use]
    pub fn from_codes(codes: Vec<String>) -> Self {
        let cap = (codes.len().saturating_mul(2).max(8)).next_power_of_two();
        let mask = cap - 1;
        let mut slots = vec![u32::MAX; cap];
        for (idx, code) in codes.iter().enumerate() {
            let mut slot = (hash_ascii_upper(code) as usize) & mask;
            while slots[slot] != u32::MAX {
                slot = (slot + 1) & mask;
            }
            slots[slot] = idx as u32;
        }
        Self { codes, slots, mask }
    }

    /// Looks up `code` (case-insensitively on ASCII, trimmed) in `O(1)` with zero heap allocation.
    #[must_use]
    pub fn get(&self, code: &str) -> Option<usize> {
        let trimmed = code.trim();
        if trimmed.is_empty() {
            return None;
        }
        let mut slot = (hash_ascii_upper(trimmed) as usize) & self.mask;
        loop {
            let entry = self.slots[slot];
            if entry == u32::MAX {
                return None;
            }
            let idx = entry as usize;
            if self.codes[idx].eq_ignore_ascii_case(trimmed) {
                return Some(idx);
            }
            slot = (slot + 1) & self.mask;
        }
    }

    /// Returns the number of indexed diagnostic codes.
    #[must_use]
    pub fn len(&self) -> usize {
        self.codes.len()
    }

    /// Returns `true` when zero diagnostic codes are indexed.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.codes.is_empty()
    }
}

/// Returns the complete statically sorted offline rule catalog.
#[must_use]
pub fn all_rules() -> &'static [RuleExplain] {
    &ALL_RULES
}

/// Looks up a diagnostic rule explanation by code in `O(1)` time with zero heap allocations.
///
/// Matches exact canonical codes and ASCII case-insensitive spellings (trimmed) deterministically.
#[must_use]
pub fn lookup_rule(code: &str) -> Option<&'static RuleExplain> {
    let trimmed = code.trim();
    if trimmed.is_empty() {
        return None;
    }
    let mut slot = (hash_ascii_upper(trimmed) as usize) & INDEX_MASK;
    loop {
        let idx = RULE_INDEX[slot];
        if idx == EMPTY_SLOT {
            return None;
        }
        let rule = &ALL_RULES[usize::from(idx)];
        if rule.code.eq_ignore_ascii_case(trimmed) {
            return Some(rule);
        }
        slot = (slot + 1) & INDEX_MASK;
    }
}

/// Renders the entire offline rule catalog as a deterministic JSON array.
#[must_use]
pub fn render_all_rules_json() -> String {
    let mut out = String::with_capacity(ALL_RULES.len().saturating_mul(320) + 2);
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
    out.push_str(",\"repair_hint\":");
    write_json_str(out, rule.repair_hint());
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
    fn concat_rules_and_index_match_static_catalog() {
        assert_eq!(total_rule_count(), all_rules().len());
        let built = concat_rules();
        assert_eq!(built.as_slice(), all_rules());
        let idx_table = build_static_index(&built);
        assert_eq!(idx_table, RULE_INDEX);
        assert!(str_gt("E_AB", "E_A"));
        assert!(!str_gt("E_A", "E_AB"));
        assert!(!str_gt("E_A", "E_A"));
        assert_eq!(lookup_rule(""), None);
        assert_eq!(lookup_rule("   "), None);
        assert_eq!(lookup_rule("E_NONEXISTENT_SENTINEL"), None);

        let dyn_idx = RuleIndex::from_codes(
            all_rules()
                .iter()
                .map(|r| r.code.to_owned())
                .collect::<Vec<_>>(),
        );
        assert_eq!(dyn_idx.len(), all_rules().len());
        assert!(!dyn_idx.is_empty());
        assert_eq!(dyn_idx.get(""), None);
        assert_eq!(dyn_idx.get("E_NONEXISTENT_SENTINEL"), None);
        for (i, r) in all_rules().iter().enumerate() {
            assert_eq!(dyn_idx.get(r.code), Some(i));
            assert_eq!(dyn_idx.get(&r.code.to_ascii_lowercase()), Some(i));
            assert_eq!(r.repair_hint(), r.good_example);
        }
        let empty = RuleIndex::from_codes(Vec::new());
        assert!(empty.is_empty());
        assert_eq!(empty.get("E_TYPE_MISMATCH"), None);
    }
}
