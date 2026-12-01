//! Non-mutating repair-plan projection filtered by [`RepairSafety`] tier for
//! `zedc check --fix-plan [--max-safety <tier>] [--json]`.

use std::fmt::Write as _;

use zed_span::SourceMap;

use crate::model::{DiagCode, DiagDoc};
use crate::render_json::{write_json_str, write_repair_json};
use crate::repair::{RepairOption, RepairSafety};
use crate::sanitize::push_sanitized_inline;

/// Single eligible verified repair entry within a [`DiagnosticFixPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixPlanEntry {
    /// Zero-based index into the input diagnostic slice.
    pub diag_index: usize,
    /// Diagnostic rule code owning this repair.
    pub code: DiagCode,
    /// Diagnostic headline for human/agent orientation.
    pub headline: String,
    /// Zero-based index into the diagnostic's `repairs` list.
    pub repair_index: usize,
    /// Verified repair option (strictly `repair.safety <= plan.max_safety`).
    pub repair: RepairOption,
}

/// Non-applying repair plan projected from a diagnostic batch under a
/// maximum [`RepairSafety`] ceiling (`design/04-07 §7`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiagnosticFixPlan {
    /// Maximum safety tier admitted into `entries`.
    pub max_safety: RepairSafety,
    /// Deterministic ordered list of eligible verified repairs.
    pub entries: Vec<FixPlanEntry>,
    /// Count of verified repairs excluded because `repair.safety > max_safety`.
    pub skipped_repairs: usize,
    /// Count of input diagnostics that had zero machine-applicable repairs.
    pub diagnostics_without_repairs: usize,
}

impl DiagnosticFixPlan {
    /// Projects a deterministic, non-applying repair plan from `diags`,
    /// admitting only repairs with `repair.safety <= max_safety`.
    #[must_use]
    pub fn from_diagnostics(diags: &[DiagDoc], max_safety: RepairSafety) -> Self {
        let mut entries = Vec::new();
        let mut skipped_repairs = 0usize;
        let mut diagnostics_without_repairs = 0usize;

        for (diag_index, diag) in diags.iter().enumerate() {
            if diag.repairs.is_empty() {
                diagnostics_without_repairs += 1;
                continue;
            }
            for (repair_index, repair) in diag.repairs.iter().enumerate() {
                if repair.safety <= max_safety {
                    entries.push(FixPlanEntry {
                        diag_index,
                        code: diag.code,
                        headline: diag.headline.clone(),
                        repair_index,
                        repair: repair.clone(),
                    });
                } else {
                    skipped_repairs += 1;
                }
            }
        }

        Self {
            max_safety,
            entries,
            skipped_repairs,
            diagnostics_without_repairs,
        }
    }

    /// Returns `true` when no eligible repairs remain under [`Self::max_safety`].
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Renders a concise plain-text fix plan for CLI users and agents.
    #[must_use]
    pub fn render_plain(&self, sources: &SourceMap) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "fix-plan (max-safety: {}): {} eligible, {} skipped, {} diagnostics without repairs",
            self.max_safety.as_str(),
            self.entries.len(),
            self.skipped_repairs,
            self.diagnostics_without_repairs,
        );
        for (idx, item) in self.entries.iter().enumerate() {
            let _ = write!(
                out,
                "  {}. [{}] [{}] ",
                idx + 1,
                item.code.as_str(),
                item.repair.safety.as_str(),
            );
            push_sanitized_inline(&mut out, &item.repair.description);
            let _ = writeln!(out, " ({} edit(s))", item.repair.edits.len());
            for edit in &item.repair.edits {
                if let Some(file) = sources.get(edit.span.file) {
                    let lc = file.line_col(edit.span.start);
                    out.push_str("     at ");
                    push_sanitized_inline(&mut out, file.name());
                    let _ = write!(out, ":{lc}: `");
                } else {
                    out.push_str("     replace: `");
                }
                push_sanitized_inline(&mut out, &edit.replacement);
                out.push_str("`\n");
            }
        }
        out
    }

    /// Renders this fix plan as a deterministic RFC 8259 JSON object.
    #[must_use]
    pub fn render_json(&self, sources: &SourceMap) -> String {
        let mut out = String::with_capacity(self.entries.len().saturating_mul(192) + 96);
        out.push_str("{\"max_safety\":");
        write_json_str(&mut out, self.max_safety.as_str());
        let _ = write!(
            out,
            ",\"skipped_repairs\":{},\"diagnostics_without_repairs\":{},\"entries\":[",
            self.skipped_repairs, self.diagnostics_without_repairs
        );
        for (idx, item) in self.entries.iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            let _ = write!(out, "{{\"diag_index\":{},\"code\":", item.diag_index);
            write_json_str(&mut out, item.code.as_str());
            out.push_str(",\"headline\":");
            write_json_str(&mut out, &item.headline);
            let _ = write!(out, ",\"repair_index\":{},\"repair\":", item.repair_index);
            write_repair_json(&mut out, &item.repair, sources);
            out.push('}');
        }
        out.push_str("]}");
        out
    }
}
