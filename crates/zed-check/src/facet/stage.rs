//! Normative checker-stage and extension-rule enforcement for user facets,
//! reductions, tactics, and `decide` procedures (`design/04-04 §2.1`–`§2.2`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_span::Span;

use super::E_FACET_CHECKER_STAGE;

/// Verification-ladder proof grade attached to an evidence facet or soundness law.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProofGrade {
    /// Universally proved by symbolic/structural proof rules.
    Proved,
    /// Exhaustively checked over the finite domain.
    CheckedExhaustive,
    /// Recorded under an explicit `@assume(...)` waiver (never licenses rewrites).
    Assumed,
    /// Unproved / below proof grade (never licenses check elimination or rewrites).
    Unproved,
}

/// Static stage-and-totality profile of a user facet, `Reduction`, tactic, or
/// `decide` procedure audited before compiler acceptance (`design/04-04 §2.2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckerStageProfile {
    /// Name of the facet, reduction, tactic, or decision procedure.
    pub name: String,
    /// True iff this definition is an `#evidence` facet (or reduction targeting one).
    pub is_evidence: bool,
    /// True iff the definition (or a transitive callee) relies on `@fuel`.
    pub uses_fuel: bool,
    /// True iff the definition (or a transitive callee) has an unproved loop/recursion cycle.
    pub has_unproved_cycle: bool,
    /// True iff any port operation is reachable from the definition.
    pub reaches_ports: bool,
    /// True iff partial evaluation (`mix`) leaves residual dynamic branches.
    pub has_residual_dynamic_branch: bool,
    /// True iff user code attempts to assert an `Axiom` directly.
    pub claims_axiom: bool,
    /// Proof grade of the justifying soundness law.
    pub soundness_grade: ProofGrade,
    /// Primary declaration source span.
    pub span: Span,
}

/// Returns `true` iff `grade` reaches proof grade (`Proved` or `CheckedExhaustive`)
/// and therefore licenses check elimination or optimization rewrites (`design/04-04 §2.1`).
#[must_use]
pub const fn evidence_licenses_rewrite(grade: ProofGrade) -> bool {
    matches!(grade, ProofGrade::Proved | ProofGrade::CheckedExhaustive)
}

fn stage_err(span: Span, headline: String, note: &str) -> DiagDoc {
    DiagDoc::error(E_FACET_CHECKER_STAGE, span, headline).with_note(note)
}

/// Enforces all normative checker-stage rules on user checking code (`design/04-04 §2.1`–`§2.2`):
/// 1. Algebraic totality (rejects `@fuel` and unproved recursion/loops).
/// 2. Compile-time stage (rejects reachable port operations).
/// 3. Definite verdict (rejects residual dynamic branches from `mix`).
/// 4. Normative extension rule (user code may reject, propose, or hint — never assert `Axiom`).
pub fn check_extension_stage(profile: &CheckerStageProfile) -> Result<ProofGrade, Vec<DiagDoc>> {
    let mut diags = Vec::new();
    let (span, name) = (profile.span, &profile.name);
    if profile.uses_fuel {
        diags.push(stage_err(
            span,
            format!("checker-stage definition `{name}` cannot rely on `@fuel` for totality"),
            "user facets and reductions require algebraic totality via structural descent or `@measure`",
        ));
    }
    if profile.has_unproved_cycle {
        diags.push(stage_err(
            span,
            format!("checker-stage definition `{name}` lacks an algebraic termination proof"),
            "every loop and recursion in checker-stage code must be proved terminating",
        ));
    }
    if profile.reaches_ports {
        diags.push(stage_err(
            span,
            format!("checker-stage definition `{name}` reaches a port operation"),
            "checker-stage code must be pure compile-time code with no reachable ports",
        ));
    }
    if profile.has_residual_dynamic_branch {
        diags.push(stage_err(
            span,
            format!("checker-stage definition `{name}` did not produce a definite verdict"),
            "partial evaluation (`mix`) over the checked program must leave zero residual dynamic branches",
        ));
    }
    if profile.claims_axiom {
        diags.push(stage_err(
            span,
            format!("user checker-stage definition `{name}` cannot assert `Axiom`"),
            "user facets and reductions may reject, propose, or hint; only the language specification introduces `Axiom`",
        ));
    }
    if !diags.is_empty() {
        return Err(diags);
    }
    if profile.is_evidence {
        Ok(profile.soundness_grade)
    } else {
        Ok(ProofGrade::Proved)
    }
}
