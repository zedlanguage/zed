//! Explainability `--remarks=opt` and `--remarks=reactive` formatting for
//! [`super::reactive_pass::ReactivePassOutput`] and [`super::reactive_pass::ReactivePassStats`].

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_diag::DiagDoc;
use zed_span::Span;
use zed_stage::reactive::format_remarks_table;

use super::reactive_pass::{ReactivePassOutput, ReactivePassStats};

/// Formats explainability [`DiagDoc`] remarks for `--remarks=opt` / `--remarks=reactive`
/// from [`ReactivePassStats`] (returns empty `Vec` when no reactive actions fired).
#[must_use]
pub fn reactive_stats_to_diag_docs(
    span: Span,
    stats: ReactivePassStats,
    profile_tag: &str,
) -> Vec<DiagDoc> {
    if !stats.has_remarks() {
        return Vec::new();
    }
    let mut out = Vec::new();
    if stats.hoisted_nodes > 0 {
        let msg = format!(
            "soft-reactive hoister lifted {} invariant node(s) out of loops \
             (lazy_guarded={}, refused={})",
            stats.hoisted_nodes, stats.lazy_guarded_nodes, stats.hoist_refusals
        );
        out.push(
            DiagDoc::remark("R_OPT_REACTIVE_HOIST", span, msg)
                .with_note("category: opt.reactive")
                .with_note(format!("profile: #{profile_tag}")),
        );
    }
    if stats.static_luts > 0 || stats.memo_checkpoints > 0 {
        let msg = format!(
            "reactive planner admitted {} static LUT(s) and {} memo checkpoint(s) \
             (hot_path_nodes={})",
            stats.static_luts, stats.memo_checkpoints, stats.hot_path_nodes
        );
        out.push(
            DiagDoc::remark("R_OPT_REACTIVE_STAGE", span, msg)
                .with_note("category: opt.reactive")
                .with_note(format!("profile: #{profile_tag}")),
        );
    }
    if stats.retained_ports_admitted > 0 {
        let msg = format!(
            "Rule-6 cross-port solver promoted {} port site(s) to retained mode",
            stats.retained_ports_admitted
        );
        out.push(
            DiagDoc::remark("R_OPT_RETAINED_PORT", span, msg)
                .with_note("category: opt.reactive")
                .with_note(format!("profile: #{profile_tag}")),
        );
    }
    out
}

/// Renders a complete plain-text `--remarks=reactive` table combining both
/// `ChangeStratum` node remarks and Rule-6 `RetainedPort` remarks.
#[must_use]
pub fn render_reactive_explain_table(output: &ReactivePassOutput) -> String {
    let mut buf = format_remarks_table(&output.reactivity_plan);
    for remark in &output.port_plan.remarks {
        let _ = writeln!(buf, "  {}", remark.render_remark());
    }
    buf
}
