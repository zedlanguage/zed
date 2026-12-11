//! Structured compiler diagnostics, verified surface repairs, and deterministic renderers.
//!
//! Diagnostics are pure immutable data ([`DiagDoc`]) with zero Unicode sentinel
//! protocols, zero global state, and deterministic plain-text, ANSI, and JSON
//! rendering against a [`zed_span::SourceMap`].

mod diag_catalog;
mod diag_catalog_part1;
mod diag_catalog_part2;
mod diag_catalog_part3;
mod diag_catalog_part4;
mod diag_catalog_part5;
mod diag_catalog_part6;
mod diag_catalog_part7;
mod diag_catalog_part8;
mod diag_catalog_part9;
mod dot_assign_repairs;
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

pub use diag_catalog::{RuleExplain, RuleIndex, all_rules, lookup_rule, render_all_rules_json};
pub use dot_assign_repairs::{
    E_BLOCK_BARE_WITH_EXPOSED, E_BRANCH_EXPOSED_MISMATCH, E_DOT_EXPOSED_UNBOUND_BLOCK,
    E_DOT_ON_STATE_UPDATE, E_DOT_WILDCARD, E_DUPLICATE_NEXT_STATE_ASSIGN, E_EMPTY_DOT_EXPOSURE,
    E_IF_THEN_MISSING_ELSE, E_LEADING_DOT_EXPR, E_MIXED_IF_BRANCH_FORM, E_REDUNDANT_DOT_EXPOSURE,
    E_RETIRED_LOCAL_BINDING, E_SYN_BARE_ELSE, E_TOP_LEVEL_DOT_BINDING,
    W_REDUNDANT_SELF_NEXT_ASSIGN, W_UNUSED_VALUE, repair_delete_retired_local,
    repair_discard_unused_expr, repair_insert_leading_dot, repair_move_dot_to_initial,
    repair_remove_redundant_self_next_assign, repair_strip_leading_dot, repair_wrap_arm_in_braces,
    repairs_if_then_missing_else, repairs_missing_semi_before_dot_bind,
};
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
