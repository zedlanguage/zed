//! Unit-wide contract diagnostics shared by direct and staged checking.

#![forbid(unsafe_code)]

pub mod members;
pub(crate) mod require;
pub use require::refine_signatures;
pub use require::{integer_domain, target_requirement};

use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, Expr, ExprId};

use crate::TypedUnit;
use crate::approx::check_unit_approx;
use crate::cost_check::{CostCheckConfig, check_unit_cost_plan};
use crate::erased::check_unit_erased;
use crate::lemma_refines::check_unit_lemma_refines;
use crate::obligations::{CheckBuildPolicy, check_unit_obligations};

/// Facts from the same checked compilation used to construct replay subjects.
#[derive(Clone, Debug, Default)]
pub struct ContractEvidence {
    /// Source propositions discharged by the surface checker.
    pub obligations: Vec<crate::obligations::SurfaceObligationRecord>,
    /// Hard placement constraints keyed by the source span of the requirement.
    pub required_targets: Vec<(zed_span::Span, zed_intern::SymId)>,
    /// Error bounds with their numeric graph and source budgets.
    pub approximate: Vec<crate::error_bounds::CheckedApproxSite>,
    /// Cost facets and claims for the analyzed call graph.
    pub costs: Vec<crate::cost_check::CheckedCostFn>,
    /// Whether every function must declare a work bound.
    pub cost_required: bool,
}

/// Enforces source-level obligations against the completed type environment.
pub fn check_contracts(
    typed: &mut TypedUnit,
    ast: &AstArena,
    decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    source: Option<&str>,
) {
    let required_targets = check_placements(typed, ast, decls, interner);
    let obligations =
        check_unit_obligations(ast, decls, interner, source, CheckBuildPolicy::DEFAULT);
    typed.diags.extend_docs(obligations.diagnostics);
    if interner.get("erased").is_some() {
        typed
            .diags
            .extend_docs(check_unit_erased(ast, decls, interner).diagnostics());
    }
    let costs = check_unit_cost_plan(ast, decls, resolved, interner, CostCheckConfig::default());
    typed
        .diags
        .extend_docs(costs.refusals.iter().map(|r| r.to_diag()));
    let approximate = if interner.get("approx").is_some() {
        let report = check_unit_approx(ast, decls, resolved, typed, interner);
        typed.diags.extend_docs(report.diags.into_sorted());
        report.verified
    } else {
        Vec::new()
    };
    if interner.get("lemma").is_some() || interner.get("refines").is_some() {
        let lr = check_unit_lemma_refines(ast, decls, resolved, typed, interner);
        typed.diags.extend_docs(lr.diags);
    }
    typed.contracts = ContractEvidence {
        obligations: obligations.obligations,
        required_targets,
        approximate,
        costs: costs.functions,
        cost_required: costs.unit_cost_required,
    };
}

/// Rejects contracts in positions for which no checker can supply evidence.
fn check_placements(
    typed: &mut TypedUnit,
    ast: &AstArena,
    roots: &[DeclId],
    interner: &Interner,
) -> Vec<(zed_span::Span, zed_intern::SymId)> {
    let mut targets = Vec::new();
    let mut placement = |a: &Annot| {
        if let Some(target) = target_requirement(ast, interner, a) {
            targets.push((a.span, target));
            true
        } else {
            false
        }
    };
    if !["cost", "require", "approx", "erased", "refines"]
        .iter()
        .any(|name| interner.get(name).is_some())
    {
        return targets;
    }
    let top: FastHashSet<_> = roots.iter().copied().collect();
    let mut reject = |a: &Annot, name: &str| {
        typed.diags.push(DiagDoc::error(
            crate::obligations::E_OBLIGATION_UNPROVED,
            a.span,
            format!("no checked target for `@{name}` in this position"),
        ));
    };
    for index in 0..ast.decl_count() {
        let id = DeclId(index as u32);
        match ast.decl(id) {
            Some(Decl::UnitAnnot(a)) if !placement(a) => {
                if let Some(name @ ("require" | "approx" | "erased" | "refines")) =
                    interner.resolve(a.name)
                {
                    reject(a, name);
                } else if interner.resolve(a.name) == Some("cost") && !top.contains(&id) {
                    reject(a, "cost");
                }
            }
            Some(Decl::Annotated { annots, decl }) => {
                for a in annots {
                    let target = ast.decl(*decl);
                    let callable =
                        matches!(target, Some(Decl::Method { .. } | Decl::Function { .. }));
                    if placement(a) {
                        continue;
                    }
                    match interner.resolve(a.name) {
                        Some("cost") if !top.contains(&id) || !callable => reject(a, "cost"),
                        Some("require")
                            if !callable
                                || (!top.contains(&id)
                                    && matches!(target, Some(Decl::Method { .. }))) =>
                        {
                            reject(a, "require")
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    for index in 0..ast.expr_count() {
        if let Some(Expr::Annotated { annots, .. }) = ast.expr(ExprId(index as u32)) {
            for a in annots {
                if !placement(a)
                    && let Some(name @ ("require" | "cost" | "refines")) = interner.resolve(a.name)
                {
                    reject(a, name);
                }
            }
        }
    }
    targets
}
