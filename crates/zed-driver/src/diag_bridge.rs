//! Lossless conversion from syntax, resolution, type-checking, and staging
//! diagnostics into canonical [`DiagDoc`] / [`DiagBag`] values and renderers.

use zed_diag::{
    DiagBag, DiagDoc, Label, RepairOption, RepairSafety, Severity, TextEdit, render_ansi_batch,
    render_json_batch, render_plain_batch,
};
use zed_intern::{Interner, SymId};
use zed_resolve::{ResolveError, TypoSuggestion};
use zed_span::{SourceMap, Span};
use zed_stage::{CycleWitness, StagedUnit};
use zed_syntax::SyntaxError;
use zed_syntax::diag::{SyntaxDiag, SyntaxRepairSafety, SyntaxSeverity, syntax_errors_to_diags};

/// Diagnostic rendering output format for `zedc check` and IDE/agent tooling.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum DiagFormat {
    /// Deterministic UTF-8 plain text with zero terminal escape codes.
    #[default]
    Plain,
    /// Terminal ANSI color output.
    Ansi,
    /// RFC 8259 structured JSON array.
    Json,
}

/// Renders a diagnostic batch against `sources` in the requested [`DiagFormat`].
#[must_use]
pub fn render_diagnostics(diags: &[DiagDoc], sources: &SourceMap, format: DiagFormat) -> String {
    match format {
        DiagFormat::Plain => render_plain_batch(diags, sources),
        DiagFormat::Ansi => render_ansi_batch(diags, sources),
        DiagFormat::Json => render_json_batch(diags, sources),
    }
}

/// Collects and canonically sorts all syntax, resolution, type-checking, and
/// staging cycle diagnostics from a [`StagedUnit`] into one [`DiagBag`].
#[must_use]
pub fn collect_unit_diagnostics(staged: &StagedUnit, interner: &Interner) -> DiagBag {
    let mut bag = DiagBag::new();
    for doc in syntax_errors_to_docs(&staged.parsed.errors) {
        bag.push(doc);
    }
    for doc in resolve_errors_to_docs(&staged.resolved.errors, interner) {
        bag.push(doc);
    }
    for doc in staged.typed.diags.as_slice() {
        bag.push(doc.clone());
    }
    for doc in cycle_witnesses_to_docs(&staged.metrics.refused_cycles) {
        bag.push(doc);
    }
    bag.sort_and_dedup();
    bag
}

/// Converts [`SyntaxError`]s into structured [`DiagDoc`]s preserving verified repairs.
#[must_use]
pub fn syntax_errors_to_docs(errors: &[SyntaxError]) -> Vec<DiagDoc> {
    syntax_errors_to_diags(errors)
        .into_iter()
        .map(syntax_diag_to_doc)
        .collect()
}

fn syntax_diag_to_doc(d: SyntaxDiag) -> DiagDoc {
    let severity = match d.severity {
        SyntaxSeverity::Error => Severity::Error,
        SyntaxSeverity::Warning => Severity::Warning,
        SyntaxSeverity::Note => Severity::Note,
    };
    let labels = d
        .labels
        .into_iter()
        .map(|lbl| Label {
            span: lbl.span,
            message: lbl.message,
            primary: lbl.primary,
        })
        .collect();
    let repairs = d
        .repairs
        .into_iter()
        .map(|rep| {
            let edits = rep
                .edits
                .into_iter()
                .map(|e| TextEdit {
                    span: e.span,
                    replacement: e.replacement,
                })
                .collect();
            RepairOption::multi(rep.title, edits).with_safety(map_syntax_safety(rep.safety))
        })
        .collect();
    DiagDoc {
        code: d.code.into(),
        severity,
        headline: d.headline,
        labels,
        derivation: Vec::new(),
        notes: d.notes,
        repairs,
        active_constraints: Vec::new(),
        target_blocker: None,
    }
}

const fn map_syntax_safety(safety: SyntaxRepairSafety) -> RepairSafety {
    match safety {
        SyntaxRepairSafety::FormatOnly => RepairSafety::FormatOnly,
        SyntaxRepairSafety::BehaviorPreserving => RepairSafety::BehaviorPreserving,
        SyntaxRepairSafety::LocalControlOrFallback => RepairSafety::LocalControlOrFallback,
        SyntaxRepairSafety::ApiChanging => RepairSafety::ApiChanging,
        SyntaxRepairSafety::CapabilityOrTargetChanging => RepairSafety::CapabilityOrTargetChanging,
        SyntaxRepairSafety::PrecisionOrOrderRelaxing => RepairSafety::PrecisionOrOrderRelaxing,
        SyntaxRepairSafety::ProofWaiver => RepairSafety::ProofWaiver,
    }
}

/// Converts [`ResolveError`]s into structured [`DiagDoc`]s with resolved names
/// and deterministic typo repair options.
#[must_use]
pub fn resolve_errors_to_docs(errors: &[ResolveError], interner: &Interner) -> Vec<DiagDoc> {
    errors
        .iter()
        .map(|err| resolve_error_to_doc(err, interner))
        .collect()
}

fn sym_str(interner: &Interner, sym: SymId) -> &str {
    interner.resolve(sym).unwrap_or("<unknown>")
}

fn push_typo_repairs(
    doc: &mut DiagDoc,
    span: Span,
    suggestions: &[TypoSuggestion],
    interner: &Interner,
) {
    for sug in suggestions {
        let text = sym_str(interner, sug.name);
        doc.notes.push(format!("did you mean `{text}`?"));
        if !span.is_synthetic() {
            doc.repairs.push(RepairOption::single(
                span,
                text,
                format!("replace with `{text}`"),
            ));
        }
    }
}

fn foreign_keyword_hint(ident: &str) -> Option<&'static str> {
    match ident {
        "fn" | "def" => Some(
            "Zed declares functions without a keyword: write `name(params) -> ReturnType = expr;`",
        ),
        "let" | "mut" => Some(
            "Zed binds locals directly with `x = expr;` (next-state loop updates use `x' = ...` or `--dot-assign` `.x = ...`)",
        ),
        _ => None,
    }
}

fn resolve_error_to_doc(err: &ResolveError, interner: &Interner) -> DiagDoc {
    match err {
        ResolveError::UnresolvedName {
            name,
            namespace,
            span,
            suggestions,
        } => {
            let n = sym_str(interner, *name);
            let mut doc = DiagDoc::error(
                "E_RES_UNRESOLVED",
                *span,
                format!("unresolved {namespace} `{n}`"),
            );
            if let Some(hint) = foreign_keyword_hint(n) {
                doc.notes.push(hint.to_owned());
            } else {
                push_typo_repairs(&mut doc, *span, suggestions, interner);
            }
            doc
        }
        ResolveError::DuplicateDef {
            name,
            namespace,
            first,
            second,
        } => {
            let n = sym_str(interner, *name);
            DiagDoc::error(
                "E_RES_DUPLICATE",
                *second,
                format!("duplicate {namespace} definition `{n}`"),
            )
            .with_secondary_label(*first, format!("`{n}` first defined here"))
        }
        ResolveError::AmbiguousName {
            name,
            span,
            candidates,
        } => {
            let n = sym_str(interner, *name);
            DiagDoc::error(
                "E_RES_AMBIGUOUS",
                *span,
                format!("ambiguous name `{n}` ({} candidates)", candidates.len()),
            )
        }
        ResolveError::InvalidThis { span } => DiagDoc::error(
            "E_RES_INVALID_THIS",
            *span,
            "`this` may only be used inside a method body",
        ),
        ResolveError::UnusedBinding { name, span } => {
            let n = sym_str(interner, *name);
            let mut doc = DiagDoc::error(
                "E_RES_UNUSED_BINDING",
                *span,
                format!("unused binding `{n}`"),
            );
            doc.notes.push(
                "every block or local binding must be read at least once (Invariant 18); discard intentionally with `_ = ...` or prefix with `_`"
                    .to_owned(),
            );
            doc
        }
        other => resolve_unit_error_to_doc(other, interner),
    }
}

fn resolve_unit_error_to_doc(err: &ResolveError, interner: &Interner) -> DiagDoc {
    match err {
        ResolveError::PrivateItem { name, unit, span } => {
            let n = sym_str(interner, *name);
            let u = sym_str(interner, *unit);
            DiagDoc::error(
                "E_RES_PRIVATE",
                *span,
                format!("item `{n}` in unit `{u}` is `local` and cannot be imported"),
            )
        }
        ResolveError::UnknownUnit { path, span } => {
            let joined = path
                .iter()
                .map(|&s| sym_str(interner, s))
                .collect::<Vec<_>>()
                .join(".");
            DiagDoc::error(
                "E_RES_UNKNOWN_UNIT",
                *span,
                format!("unknown imported unit `{joined}`"),
            )
        }
        ResolveError::UnknownImportItem {
            unit,
            item,
            span,
            suggestions,
        } => {
            let u = sym_str(interner, *unit);
            let it = sym_str(interner, *item);
            let mut doc = DiagDoc::error(
                "E_RES_UNKNOWN_ITEM",
                *span,
                format!("unit `{u}` has no exported item `{it}`"),
            );
            push_typo_repairs(&mut doc, *span, suggestions, interner);
            doc
        }
        ResolveError::UnitImportCycle { names, .. } => {
            let cycle = names
                .iter()
                .map(|&s| sym_str(interner, s))
                .collect::<Vec<_>>()
                .join(" -> ");
            DiagDoc::error(
                "E_RES_CYCLE",
                Span::synthetic(),
                format!("cyclic unit imports: {cycle}"),
            )
        }
        ResolveError::MissingCapability {
            capability, span, ..
        } => {
            let cap = sym_str(interner, *capability);
            DiagDoc::error(
                "E_RES_CAPABILITY",
                *span,
                format!("missing required capability `{cap}`"),
            )
        }
        ResolveError::DuplicateBinding(sym)
        | ResolveError::UnboundName(sym)
        | ResolveError::ImportCycle(sym) => {
            let n = sym_str(interner, *sym);
            DiagDoc::error("E_RES_SCOPE", Span::synthetic(), format!("{err} (`{n}`)"))
        }
        _ => DiagDoc::error("E_RES_OTHER", err.span(), err.to_string()),
    }
}

/// Converts refused compilation-DAG `Once` cycle witnesses into [`DiagDoc`]s.
#[must_use]
pub fn cycle_witnesses_to_docs(cycles: &[CycleWitness]) -> Vec<DiagDoc> {
    cycles
        .iter()
        .map(|cw| {
            let chain = cw
                .cycle_nodes
                .iter()
                .map(|id| format!("node#{}", id.0))
                .collect::<Vec<_>>()
                .join(" -> ");
            let mut doc = DiagDoc::error(
                "E_STAGE_CYCLE",
                Span::synthetic(),
                format!(
                    "cyclic compile-time dependency through node#{}: {chain}",
                    cw.once_node.0
                ),
            );
            doc.notes.push(
                "break the cycle across compile-time evaluated definitions or add an explicit type annotation".to_owned(),
            );
            doc
        })
        .collect()
}

#[cfg(test)]
mod safety_bridge_tests {
    use super::*;

    #[test]
    fn syntax_repair_safety_maps_all_seven_variants() {
        let pairs = [
            (SyntaxRepairSafety::FormatOnly, RepairSafety::FormatOnly),
            (
                SyntaxRepairSafety::BehaviorPreserving,
                RepairSafety::BehaviorPreserving,
            ),
            (
                SyntaxRepairSafety::LocalControlOrFallback,
                RepairSafety::LocalControlOrFallback,
            ),
            (SyntaxRepairSafety::ApiChanging, RepairSafety::ApiChanging),
            (
                SyntaxRepairSafety::CapabilityOrTargetChanging,
                RepairSafety::CapabilityOrTargetChanging,
            ),
            (
                SyntaxRepairSafety::PrecisionOrOrderRelaxing,
                RepairSafety::PrecisionOrOrderRelaxing,
            ),
            (SyntaxRepairSafety::ProofWaiver, RepairSafety::ProofWaiver),
        ];
        for (syn, diag) in pairs {
            assert_eq!(map_syntax_safety(syn), diag);
        }
    }
}
