//! Layer-4 Farkas & Omega/Presburger residual obligation discharge pass
//! (`R3-03b1/farkas-cert`, `R6-03/tactics-audit`).
//!
//! Invoked during `compile_source_with_mode` right after Layer-2 `zed-check`
//! contract checking and before ZIR elaboration, so proved linear-arithmetic,
//! integer-cut, and Farkas contradiction obligations clear their residual
//! `E_OBLIGATION_UNPROVED` diagnostics and proceed to ZIR, JIT, stripped
//! `< 1 MB` AOT ELF, and cold-cache `zed.proof.v2` replay.
//!
//! Fast path: when a compilation unit has zero residual `E_OBLIGATION_UNPROVED`
//! errors, returns `ProofDischargeReport::default()` in `O(1)` with zero heap
//! allocations.

#![forbid(unsafe_code)]

mod callsites;
mod linear_ast;
mod solver;

use std::borrow::Cow;

use zed_check::TypedUnit;
use zed_check::contracts::members::{field_bound, law_params};
use zed_check::obligations::{
    E_OBLIGATION_REFUTED, E_OBLIGATION_UNPROVED, SurfaceGrade, SurfaceObligationKind,
};
use zed_diag::{DiagBag, Severity};
use zed_domains::Interval;
use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ParseOutput;
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, InterfaceMember, Param, TypeId};
use zed_verify::{
    FarkasConclusion, FarkasError, LawContext, LinearWitness, OmegaWorkBudget, ProofExpr,
    ProofKernel, ProofTerm, verify_farkas,
};

use callsites::{
    CallAuditEnv, collect_admitted_relational_callees, verify_all_relational_callsites,
};
use linear_ast::peel_decl_annots;
use solver::discharge_surface_obligation;

pub use solver::extract_contradiction_problem;

/// Independently verified certificate produced by Layer-4 residual discharge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DischargedCert {
    /// Sealed `ProofKernel` derivation backed by an Omega/Presburger `FarkasCert`
    /// independently replayed by both `ProofKernel::verify` and `verify_farkas`.
    ProofKernel {
        /// Canonical `expr_digest` of the proved proposition `premises => goal`.
        subject_digest: Digest,
        /// Sealed `Theorem` digest produced by `ProofKernel::verify`.
        theorem_digest: Digest,
        /// Full target proposition `premises => goal`.
        proposition: ProofExpr,
        /// Verified `ProofTerm` (encodable directly into `zed.proof.v2`).
        proof_term: ProofTerm,
        /// Underlying `LinearWitness` (`LinearProblem` + 3-opcode `FarkasCert`).
        linear_witness: LinearWitness,
        /// Conclusion established by `zed_verify::verify_farkas`.
        farkas_conclusion: FarkasConclusion,
    },
    /// Direct 3-opcode Farkas / Gomory–Chvátal linear contradiction witness
    /// independently replayed through `zed_verify::verify_farkas`.
    FarkasContradiction {
        /// Canonical `linear_witness_digest` of `linear_witness`.
        subject_digest: Digest,
        /// Verified `LinearWitness { problem, cert }`.
        linear_witness: LinearWitness,
        /// Conclusion established by `zed_verify::verify_farkas` (`Infeasible`).
        farkas_conclusion: FarkasConclusion,
    },
}

/// One residual contract obligation or precondition call site discharged at Layer 4.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DischargedObligation {
    /// Human-readable obligation identifier (e.g. `cut_sum::ensure#1`).
    pub name: String,
    /// Source span of the obligation annotation or call site.
    pub span: Span,
    /// Verified certificate backing this discharge.
    pub cert: DischargedCert,
}

/// Summary counters and verified certificates emitted by Layer-4 Farkas &
/// Omega/Presburger residual obligation discharge.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ProofDischargeReport {
    /// Residual obligations inspected by Layer-4 Omega/Farkas.
    pub residual_checked: usize,
    /// Subgoals proved via Rung-2 Omega/Presburger + `ProofKernel::verify`.
    pub omega_proved: usize,
    /// Direct `zed_verify::verify_farkas` checks that succeeded during compilation.
    pub farkas_verified: usize,
    /// Relational linear `@require(...)` annotations admitted after satisfiability check.
    pub relational_requires_verified: usize,
    /// Residual `E_OBLIGATION_UNPROVED` diagnostics cleared after proof verification.
    pub diagnostics_cleared: usize,
    /// Residual obligations rejected fail-closed (counterexample, budget, or non-linear).
    pub residual_rejected: usize,
    /// Independently verified certificates bound to the compiled unit.
    pub certificates: Vec<DischargedObligation>,
}

/// Independently replays `witness` directly through [`zed_verify::verify_farkas`].
///
/// When `require_infeasible` is `true`, rejects any certificate whose conclusion
/// is not [`FarkasConclusion::Infeasible`].
///
/// # Errors
/// Returns [`FarkasError`] if any step, weight, Gomory–Chvátal divisor, or final
/// contradiction row fails independent verification.
pub fn verify_linear_certificate(
    witness: &LinearWitness,
    require_infeasible: bool,
) -> Result<FarkasConclusion, FarkasError> {
    let conclusion = verify_farkas(&witness.problem, &witness.cert)?;
    if require_infeasible && conclusion != FarkasConclusion::Infeasible {
        return Err(FarkasError::NotContradiction);
    }
    Ok(conclusion)
}

/// Independently verifies BOTH the sealed [`ProofKernel::verify`] theorem AND
/// its embedded 3-opcode [`zed_verify::FarkasCert`] via [`zed_verify::verify_farkas`].
///
/// # Errors
/// Returns an explanatory error string on any kernel rejection, sub-`Proved`
/// grade, missing `ProofTerm::Domain`, or `verify_farkas` failure.
pub fn verify_omega_certificate(
    laws: &LawContext,
    proposition: &ProofExpr,
    proof_term: &ProofTerm,
) -> Result<(Digest, LinearWitness, FarkasConclusion), String> {
    let theorem = ProofKernel::verify(laws, proposition, proof_term)
        .map_err(|e| format!("ProofKernel rejected witness: {e}"))?;
    let mut cur = proof_term;
    while let ProofTerm::Implies { then, .. } = cur {
        cur = then;
    }
    let ProofTerm::Domain { problem, cert, .. } = cur else {
        return Err("ProofTerm does not terminate in a Domain FarkasCert step".to_owned());
    };
    let witness = LinearWitness {
        problem: (**problem).clone(),
        cert: cert.clone(),
    };
    match verify_linear_certificate(&witness, witness.problem.goal.is_none()) {
        Ok(conclusion) => Ok((theorem.digest(), witness, conclusion)),
        Err(err) => Err(format!("verify_farkas rejected certificate: {err}")),
    }
}

/// Runs Layer-4 Omega/Presburger & Farkas residual obligation discharge over `typed`.
///
/// Clears residual `E_OBLIGATION_UNPROVED` diagnostics strictly for obligations
/// independently verified through `ProofKernel::verify` and `zed_verify::verify_farkas`.
/// When zero `E_OBLIGATION_UNPROVED` diagnostics exist, returns immediately in
/// `O(1)` time with zero heap allocations.
pub fn discharge_residual_obligations(
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    typed: &mut TypedUnit,
    interner: &Interner,
) -> ProofDischargeReport {
    if !has_unproved_obligation_error(typed) {
        return ProofDischargeReport::default();
    }
    let budget = OmegaWorkBudget::DEFAULT;
    let unproved_spans: FastHashSet<Span> = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error && d.code.as_str() == E_OBLIGATION_UNPROVED)
        .filter_map(|d| d.primary_span())
        .collect();
    let refuted_spans: FastHashSet<Span> = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error && d.code.as_str() == E_OBLIGATION_REFUTED)
        .filter_map(|d| d.primary_span())
        .collect();
    let mut report = ProofDischargeReport::default();
    let admission = collect_admitted_relational_callees(
        &parsed.arena,
        &parsed.top_decls,
        resolved,
        interner,
        &unproved_spans,
        budget,
    );
    let mut cleared_spans = admission.admitted_spans.clone();
    report.relational_requires_verified = admission.admitted_spans.len();
    let call_env = CallAuditEnv {
        ast: &parsed.arena,
        resolved,
        interner,
        admission: &admission,
        budget,
    };
    verify_all_relational_callsites(&call_env, &parsed.top_decls, typed, &mut report);
    let owners = collect_owners(&parsed.arena, &parsed.top_decls, resolved, interner);
    let ctx = ObligationDischargeCtx {
        ast: &parsed.arena,
        interner,
        unproved_spans: &unproved_spans,
        refuted_spans: &refuted_spans,
        admitted_defs: &admission.callees,
        rejected_defs: &admission.rejected_defs,
        owners: &owners,
        budget,
    };
    let mut notes = FastHashMap::default();
    discharge_contract_obligations(&ctx, typed, &mut cleared_spans, &mut notes, &mut report);
    report.diagnostics_cleared = apply_diag_updates(typed, &cleared_spans, &notes);
    report
}

pub(crate) struct ObligationOwner<'a> {
    pub(crate) def_id: Option<DefId>,
    pub(crate) params: Cow<'a, [Param]>,
    pub(crate) annots: Vec<Annot>,
    pub(crate) member_bound: Option<(TypeId, Interval)>,
}

struct ObligationDischargeCtx<'a> {
    ast: &'a AstArena,
    interner: &'a Interner,
    unproved_spans: &'a FastHashSet<Span>,
    refuted_spans: &'a FastHashSet<Span>,
    admitted_defs: &'a FastHashMap<DefId, callsites::RelationalCallee>,
    rejected_defs: &'a FastHashSet<DefId>,
    owners: &'a FastHashMap<Span, ObligationOwner<'a>>,
    budget: OmegaWorkBudget,
}

fn discharge_contract_obligations(
    ctx: &ObligationDischargeCtx<'_>,
    typed: &mut TypedUnit,
    cleared_spans: &mut FastHashSet<Span>,
    notes: &mut FastHashMap<Span, String>,
    report: &mut ProofDischargeReport,
) {
    for rec in &mut typed.contracts.obligations {
        if rec.grade.is_proof_grade()
            || !matches!(
                rec.kind,
                SurfaceObligationKind::Ensure
                    | SurfaceObligationKind::LoopInvariant
                    | SurfaceObligationKind::StructInvariant
                    | SurfaceObligationKind::Law
            )
        {
            continue;
        }
        let (Some(expr_id), Some(owner)) = (rec.expr_id, ctx.owners.get(&rec.span)) else {
            continue;
        };
        let eligible = if rec.refuted {
            ctx.refuted_spans.contains(&rec.span)
                && owner
                    .def_id
                    .is_some_and(|d| ctx.admitted_defs.contains_key(&d))
        } else {
            ctx.unproved_spans.contains(&rec.span)
        };
        if !eligible {
            continue;
        }
        if owner.def_id.is_some_and(|d| ctx.rejected_defs.contains(&d)) {
            report.residual_rejected += 1;
            continue;
        }
        report.residual_checked += 1;
        match discharge_surface_obligation(
            ctx.ast,
            ctx.interner,
            &rec.name,
            rec.span,
            expr_id,
            owner,
            ctx.budget,
        ) {
            Ok(certs) => {
                for ob in certs {
                    match &ob.cert {
                        DischargedCert::ProofKernel { .. } => {
                            report.omega_proved += 1;
                            report.farkas_verified += 1;
                        }
                        DischargedCert::FarkasContradiction { .. } => {
                            report.farkas_verified += 1;
                        }
                    }
                    report.certificates.push(ob);
                }
                rec.refuted = false;
                rec.grade = SurfaceGrade::Proved;
                rec.unneeded_waiver = rec.waiver_span.is_some();
                cleared_spans.insert(rec.span);
            }
            Err(detail) => {
                report.residual_rejected += 1;
                notes.insert(rec.span, detail);
            }
        }
    }
}

fn has_unproved_obligation_error(typed: &TypedUnit) -> bool {
    typed
        .diags
        .as_slice()
        .iter()
        .any(|d| d.severity == Severity::Error && d.code.as_str() == E_OBLIGATION_UNPROVED)
}

fn apply_diag_updates(
    typed: &mut TypedUnit,
    cleared_spans: &FastHashSet<Span>,
    notes: &FastHashMap<Span, String>,
) -> usize {
    if cleared_spans.is_empty() && notes.is_empty() {
        return 0;
    }
    let mut kept = DiagBag::new();
    let mut cleared = 0usize;
    for diag in typed.diags.as_slice() {
        let is_contract_err = diag.severity == Severity::Error
            && matches!(
                diag.code.as_str(),
                E_OBLIGATION_UNPROVED | E_OBLIGATION_REFUTED
            );
        if is_contract_err
            && diag
                .primary_span()
                .is_some_and(|sp| cleared_spans.contains(&sp))
        {
            cleared += 1;
            continue;
        }
        let mut doc = diag.clone();
        if is_contract_err && let Some(note) = doc.primary_span().and_then(|sp| notes.get(&sp)) {
            doc.notes.push(note.clone());
        }
        kept.push(doc);
    }
    typed.diags = kept;
    cleared
}

fn collect_owners<'a>(
    ast: &'a AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
) -> FastHashMap<Span, ObligationOwner<'a>> {
    let mut map = FastHashMap::default();
    for &raw in top_decls {
        let (annots, inner) = peel_decl_annots(ast, raw);
        let def_id = resolved.decl_def(inner);
        match ast.decl(inner) {
            Some(Decl::Function { params, .. } | Decl::Method { params, .. }) => {
                for a in &annots {
                    map.insert(
                        a.span,
                        ObligationOwner {
                            def_id,
                            params: Cow::Borrowed(params.as_slice()),
                            annots: annots.clone(),
                            member_bound: None,
                        },
                    );
                }
            }
            Some(Decl::Law { params, .. }) => {
                if let Some(sp) = ast.decl_span(inner) {
                    map.insert(
                        sp,
                        ObligationOwner {
                            def_id,
                            params: Cow::Borrowed(params.as_slice()),
                            annots,
                            member_bound: None,
                        },
                    );
                }
            }
            Some(Decl::Struct { .. }) => {
                for law in ast.struct_laws(inner) {
                    map.insert(
                        law.span,
                        ObligationOwner {
                            def_id,
                            params: Cow::Owned(law_params(ast, inner, &law.params, law.body)),
                            annots: Vec::new(),
                            member_bound: field_bound(ast, interner, inner, &law.params, law.body),
                        },
                    );
                }
            }
            Some(Decl::Interface { members, .. }) => {
                for member in members {
                    if let InterfaceMember::Law {
                        params, span, body, ..
                    } = member
                    {
                        map.insert(
                            *span,
                            ObligationOwner {
                                def_id,
                                params: Cow::Owned(law_params(ast, inner, params, *body)),
                                annots: Vec::new(),
                                member_bound: field_bound(ast, interner, inner, params, *body),
                            },
                        );
                    }
                }
            }
            _ => {}
        }
    }
    map
}
