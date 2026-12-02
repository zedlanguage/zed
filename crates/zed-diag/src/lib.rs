//! Structured compiler diagnostics, verified surface repairs, and deterministic renderers.
//!
//! Diagnostics are pure immutable data ([`DiagDoc`]) with zero Unicode sentinel
//! protocols, zero global state, and deterministic plain-text, ANSI, and JSON
//! rendering against a [`zed_span::SourceMap`].

mod diag_catalog;
mod diag_catalog_part1;
mod diag_catalog_part2;
mod fix_plan;
mod model;
mod render_events;
mod render_json;
mod render_sections;
mod render_text;
mod repair;
mod sanitize;
mod target_blocker;
mod unicode_width;

#[cfg(test)]
mod tests;

pub use diag_catalog::{RuleExplain, all_rules, lookup_rule, render_all_rules_json};
pub use fix_plan::{DiagnosticFixPlan, FixPlanEntry};
pub use model::{
    CYCLE_CODES, DerivationStep, DiagBag, DiagCode, DiagDoc, Label, LabelStyle, Severity,
};
pub use render_json::{render_json, render_json_batch};
pub use render_sections::RenderStyle;
pub use render_text::{render, render_ansi, render_ansi_batch, render_plain, render_plain_batch};
pub use repair::{DiagError, Repair, RepairOption, RepairSafety, TextEdit};
pub use target_blocker::{E_TARGET_BLOCKED, TargetBlocker, TargetBlockerStage};
pub use unicode_width::UNICODE_WIDTH_VERSION;

/// Backwards-compatible alias for [`DiagDoc`].
pub type Diagnostic = DiagDoc;

/// Backwards-compatible alias for [`DiagBag`].
pub type DiagnosticBag = DiagBag;
