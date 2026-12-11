//! Nested expression obligation collection and tier-policy diagnostic emission
//! for [`super::check::check_unit_obligations`].

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId, Expr, ExprId, Param};

use super::model::{
    CheckBuildPolicy, CheckBuildTier, SurfaceGrade, SurfaceObligationKind, SurfaceObligationRecord,
};
use super::nested_walk::{push_expr_children, waiver_for};
use super::surface_eval::{SurfaceEvalOutcome, eval_surface_obligation};
use super::surface_poly::check_exhaustive_expr;
use super::surface_wf::{PropIssue, check_prop_well_formed};
use super::{
    E_ENSURE_FORBIDS_REFINE, E_OBLIGATION_NON_BOOL, E_OBLIGATION_REFUTED,
    E_OBLIGATION_UNHANDLED_ATOM, E_OBLIGATION_UNPROVED, N_UNNEEDED_WAIVER, W_OBLIGATION_WAIVER,
};

pub(super) struct Collector<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) policy: CheckBuildPolicy,
    pub(super) obligations: Vec<SurfaceObligationRecord>,
    pub(super) diagnostics: Vec<DiagDoc>,
    pub(super) inj_scratch: Option<Box<(zed_resolve::ResolvedUnit, zed_types::TypeArena)>>,
}

impl Collector<'_> {
    pub(super) fn process_prop(
        &mut self,
        name: String,
        kind: SurfaceObligationKind,
        span: Span,
        expr_id: ExprId,
        params: &[Param],
        waiver_span: Option<Span>,
    ) {
        let is_ensure = kind == SurfaceObligationKind::Ensure;
        let issues = check_prop_well_formed(self.ast, expr_id, self.interner, is_ensure);
        for issue in &issues {
            match issue {
                PropIssue::NonBoolBody { span: s, detail } => {
                    self.diagnostics.push(DiagDoc::error(
                        E_OBLIGATION_NON_BOOL,
                        *s,
                        detail.clone(),
                    ));
                }
                PropIssue::UnhandledFailureAtom { span: s, atom } => {
                    self.diagnostics.push(DiagDoc::error(
                        E_OBLIGATION_UNHANDLED_ATOM,
                        *s,
                        format!("unhandled failure atom `{atom}` in obligation `{name}`."),
                    ));
                }
                PropIssue::EnsureContainsRefine { span: s } => {
                    self.diagnostics.push(DiagDoc::error(
                        E_ENSURE_FORBIDS_REFINE,
                        *s,
                        format!(
                            "`@ensure` obligation `{name}` forbids residual `.refine(...)` check."
                        ),
                    ));
                }
            }
        }
        if !issues.is_empty() {
            return;
        }
        let outcome = eval_surface_obligation(self.ast, expr_id, params, self.interner);
        self.record_outcome(name, kind, span, Some(expr_id), waiver_span, outcome);
    }

    pub(super) fn record_outcome(
        &mut self,
        name: String,
        kind: SurfaceObligationKind,
        span: Span,
        expr_id: Option<ExprId>,
        waiver_span: Option<Span>,
        outcome: SurfaceEvalOutcome,
    ) {
        let (grade, refuted, witness) = match outcome {
            SurfaceEvalOutcome::Proved(g) => (g, false, None),
            SurfaceEvalOutcome::Refuted { witness } => (SurfaceGrade::Unknown, true, Some(witness)),
            SurfaceEvalOutcome::Open => (SurfaceGrade::Unknown, false, None),
        };
        let unneeded_waiver = !refuted && grade.is_proof_grade() && waiver_span.is_some();
        let digest = obligation_digest(&name, grade.label(), span);
        let rec = SurfaceObligationRecord {
            name,
            kind,
            span,
            expr_id,
            grade,
            refuted,
            refutation_witness: witness,
            waiver_span,
            unneeded_waiver,
            obligation_digest: digest,
        };
        emit_tier_diag(&rec, self.policy, &mut self.diagnostics);
        self.obligations.push(rec);
    }

    /// Scans nested expression annotations (`@invariant` on loops, `@exhaustive`
    /// on `match`, `@ensure` on subexpressions) and collects nested `Stmt::Decl`
    /// items iteratively in `O(V + E)`.
    pub(super) fn collect_nested_expr(
        &mut self,
        owner: &str,
        root: ExprId,
        params: &[Param],
        found_decls: &mut Vec<DeclId>,
    ) {
        let mut stack = vec![root];
        let mut counter = 0usize;
        while let Some(id) = stack.pop() {
            let Some(expr) = self.ast.expr(id) else {
                continue;
            };
            if let Expr::Annotated {
                annots,
                expr: inner,
            } = expr
            {
                self.collect_expr_annots(owner, annots, *inner, params, &mut counter);
                stack.push(*inner);
                continue;
            }
            push_expr_children(self.ast, expr, &mut stack, found_decls);
        }
    }

    fn collect_expr_annots(
        &mut self,
        owner: &str,
        annots: &[zed_syntax::ast::Annot],
        inner: ExprId,
        params: &[Param],
        counter: &mut usize,
    ) {
        for annot in annots {
            let aname = self.interner.resolve(annot.name).unwrap_or("_");
            if aname == "invariant"
                && let Some(eid) = annot.args.first().and_then(|a| a.value)
            {
                *counter += 1;
                let waiver = waiver_for(self.ast, self.interner, annots, "invariant");
                self.process_prop(
                    format!("{owner}::loop_invariant#{counter}"),
                    SurfaceObligationKind::LoopInvariant,
                    annot.span,
                    eid,
                    params,
                    waiver,
                );
            } else if aname == "ensure" {
                let Some(eid) = crate::contracts::require::predicate(annot) else {
                    self.diagnostics.push(DiagDoc::error(
                        E_OBLIGATION_NON_BOOL,
                        annot.span,
                        "an ensure clause requires one boolean predicate",
                    ));
                    continue;
                };
                *counter += 1;
                let waiver = waiver_for(self.ast, self.interner, annots, "ensure");
                self.process_prop(
                    format!("{owner}::expr_ensure#{counter}"),
                    SurfaceObligationKind::Ensure,
                    annot.span,
                    eid,
                    params,
                    waiver,
                );
            } else if aname == "exhaustive" {
                *counter += 1;
                let waiver = waiver_for(self.ast, self.interner, annots, "exhaustive");
                let outcome = check_exhaustive_expr(self.ast, inner);
                self.record_outcome(
                    format!("{owner}::exhaustive#{counter}"),
                    SurfaceObligationKind::Exhaustive,
                    annot.span,
                    Some(inner),
                    waiver,
                    outcome,
                );
            }
        }
    }
}

pub(super) fn emit_tier_diag(
    rec: &SurfaceObligationRecord,
    policy: CheckBuildPolicy,
    diagnostics: &mut Vec<DiagDoc>,
) {
    if rec.refuted {
        let wit = rec
            .refutation_witness
            .as_deref()
            .unwrap_or("counterexample found");
        diagnostics.push(DiagDoc::error(
            E_OBLIGATION_REFUTED,
            rec.span,
            format!(
                "obligation `{}` was refuted ({wit}); waivers cannot override refutation.",
                rec.name
            ),
        ));
        return;
    }

    if rec.unneeded_waiver || !rec.grade.is_proof_grade() {
        emit_unproved_or_waiver_diag(rec, policy, diagnostics);
    }
}

fn emit_unproved_or_waiver_diag(
    rec: &SurfaceObligationRecord,
    policy: CheckBuildPolicy,
    diagnostics: &mut Vec<DiagDoc>,
) {
    if let Some(wspan) = rec.waiver_span {
        let strict = policy.tier != CheckBuildTier::Default;
        let doc = if rec.unneeded_waiver && !strict {
            DiagDoc::note(
                N_UNNEEDED_WAIVER,
                wspan,
                format!(
                    "unneeded `@assume` waiver on already proved obligation `{}`.",
                    rec.name
                ),
            )
        } else if strict {
            DiagDoc::error(
                W_OBLIGATION_WAIVER,
                wspan,
                format!(
                    "written `@assume` waiver on `{}` is rejected under strict/total build tier.",
                    rec.name
                ),
            )
        } else {
            DiagDoc::warning(
                W_OBLIGATION_WAIVER,
                wspan,
                format!(
                    "obligation `{}` relies on `@assume` waiver (grade {}).",
                    rec.name,
                    rec.grade.label()
                ),
            )
        };
        diagnostics.push(doc);
    } else {
        diagnostics.push(DiagDoc::error(
            E_OBLIGATION_UNPROVED,
            rec.span,
            format!(
                "obligation `{}` did not reach proof grade (achieved {}).",
                rec.name,
                rec.grade.label()
            ),
        ));
    }
}

pub(super) fn obligation_digest(name: &str, tag: &str, span: Span) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.check.obligations.record.v1");
    h.write_str(name);
    h.write_str(tag);
    h.write_u64(u64::from(span.start.0));
    h.write_u64(u64::from(span.end.0));
    h.finish()
}
