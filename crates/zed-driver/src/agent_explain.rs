//! Offline diagnostic rule lookup (`zedc explain`) and non-mutating repair-plan
//! projection (`zedc check --fix-plan [--max-safety <tier>] [--json]`) wired
//! directly to `zed-diag`'s rule catalog and [`DiagnosticFixPlan`].

use std::fmt::Write as _;

use zed_diag::{DiagnosticFixPlan, RepairSafety, all_rules, lookup_rule, render_all_rules_json};
use zed_span::SourceMap;

use crate::DriverError;
use crate::pipeline::{CompileConfig, compile_source};
use crate::unit_link::CompiledWorkspace;

/// Looks up a single permanent diagnostic rule code offline (`O(log R)`) and
/// renders it in concise plain text or deterministic JSON.
pub fn explain_rule(rule_id: &str, json: bool) -> Result<String, DriverError> {
    if rule_id.eq_ignore_ascii_case("all") || rule_id.eq_ignore_ascii_case("list") {
        return Ok(render_rule_catalog(json));
    }
    let Some(rule) = lookup_rule(rule_id) else {
        return Err(DriverError::Runtime(format!(
            "unknown diagnostic rule `{rule_id}`; run `zedc explain list` to inspect all {} rules",
            all_rules().len()
        )));
    };
    if json {
        Ok(rule.render_json())
    } else {
        Ok(rule.render_plain().trim_end_matches('\n').to_owned())
    }
}

/// Renders the entire offline diagnostic rule catalog in plain text or JSON.
#[must_use]
pub fn render_rule_catalog(json: bool) -> String {
    if json {
        return render_all_rules_json();
    }
    let rules = all_rules();
    let mut out = String::with_capacity(rules.len() * 64);
    let _ = writeln!(out, "zedc diagnostic rules ({} rules):", rules.len());
    for r in rules {
        let _ = writeln!(
            out,
            "  {:<32} [{:<7}] ({:<26}) {}",
            r.code,
            r.severity.as_str(),
            r.typical_safety.as_str(),
            r.title
        );
    }
    out.trim_end_matches('\n').to_owned()
}

/// Parses a CLI `--max-safety` tier string into [`RepairSafety`].
pub fn parse_max_safety(raw: &str) -> Result<RepairSafety, DriverError> {
    RepairSafety::parse(raw).ok_or_else(|| {
        let tiers: Vec<&str> = RepairSafety::ALL.iter().map(|s| s.as_str()).collect();
        DriverError::Runtime(format!(
            "invalid repair safety tier `{raw}`; expected one of: {}",
            tiers.join(", ")
        ))
    })
}

/// Result of projecting a non-applying repair plan over a compiled unit/workspace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixPlanReport {
    /// Projected non-mutating [`DiagnosticFixPlan`].
    pub plan: DiagnosticFixPlan,
    /// Number of error diagnostics observed in the unit.
    pub error_count: usize,
    /// Number of warning diagnostics observed in the unit.
    pub warning_count: usize,
    /// Rendered plain-text or JSON fix plan output.
    pub rendered: String,
}

/// Compiles `source` and projects a non-mutating [`DiagnosticFixPlan`] filtered
/// to `repair.safety <= max_safety`.
pub fn fix_plan_source(
    file_name: &str,
    source: &str,
    max_safety: RepairSafety,
    json: bool,
) -> Result<FixPlanReport, DriverError> {
    let unit = compile_source(file_name, source, CompileConfig::default())?;
    let plan = DiagnosticFixPlan::from_diagnostics(unit.diagnostics.as_slice(), max_safety);
    let rendered = render_fix_plan(&plan, &unit.sources, json);
    Ok(FixPlanReport {
        plan,
        error_count: unit.diagnostics.error_count(),
        warning_count: unit.diagnostics.warning_count(),
        rendered,
    })
}

/// Projects a non-mutating [`DiagnosticFixPlan`] directly from a [`CompiledWorkspace`].
#[must_use]
pub fn fix_plan_workspace(
    ws: &CompiledWorkspace,
    max_safety: RepairSafety,
    json: bool,
) -> FixPlanReport {
    let empty_sources = SourceMap::new();
    let (diags, sources) = if let Some(loaded) = &ws.workspace {
        if loaded.has_errors() {
            (loaded.diagnostics.as_slice(), &loaded.sources)
        } else {
            (ws.diagnostics.as_slice(), &loaded.sources)
        }
    } else if let Some(unit) = &ws.compiled {
        (unit.diagnostics.as_slice(), &unit.sources)
    } else {
        (ws.diagnostics.as_slice(), &empty_sources)
    };
    let plan = DiagnosticFixPlan::from_diagnostics(diags, max_safety);
    let rendered = render_fix_plan(&plan, sources, json);
    FixPlanReport {
        plan,
        error_count: ws.diagnostics.error_count(),
        warning_count: ws.diagnostics.warning_count(),
        rendered,
    }
}

fn render_fix_plan(plan: &DiagnosticFixPlan, sources: &SourceMap, json: bool) -> String {
    if json {
        plan.render_json(sources)
    } else {
        plan.render_plain(sources).trim_end_matches('\n').to_owned()
    }
}
