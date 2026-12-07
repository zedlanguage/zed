//! [`DischargeVerdict`] outcome record and canonical BLAKE3 obligation content
//! address computation (`design/04-06 §2–§3`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};

use crate::discharge::lattice::{
    BuildPolicy, BuildTier, ObligationCategory, ObligationGrade, TierAction, WaiverKind,
    WaiverRecord, evaluate_tier_policy,
};
use crate::discharge::types::{
    BinderDomain, CounterexampleWitness, OBLIGATION_HASH_TAG, ObligationBinder, RungId,
    StructuralRefusal,
};
use crate::proof_kernel::{ProofExpr, ProofTerm, expr_digest};
use crate::proof_replay::ZedProofArtifact;

/// Complete deterministic outcome of running the nine-rung discharge ladder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DischargeVerdict {
    /// Canonical `Domain::Cert` BLAKE3 content address of this obligation.
    pub obligation_digest: Digest,
    /// Highest achieved grade on the obligation grade lattice.
    pub grade: ObligationGrade,
    /// Rung that produced `grade`, if any.
    pub achieved_rung: Option<RungId>,
    /// Ordered list of rungs attempted.
    pub rungs_attempted: Vec<RungId>,
    /// Concrete counterexample witness when refuted (overrides all waivers).
    pub refutation: Option<CounterexampleWitness>,
    /// Latest deterministic structural refusal, if any.
    pub refusal: Option<StructuralRefusal>,
    /// Result of mandatory Rung 8 `ProofKernel` validation when a `ProofTerm` was supplied.
    pub rung8_verified: Option<Result<Digest, String>>,
    /// Orthogonal waiver recorded at Rung 9, if present.
    pub waiver: Option<WaiverRecord>,
    /// `true` when a waiver was written on an already proof-grade obligation (`Unneeded waiver`).
    pub unneeded_waiver: bool,
    /// Optional `ProofTerm` witness hook synthesized or verified during discharge.
    pub witness_term: Option<ProofTerm>,
    /// Optional `ZedProofArtifact` witness hook for non-trivial Rung 8 certificates.
    pub witness_artifact: Option<ZedProofArtifact>,
}

impl DischargeVerdict {
    /// Returns `true` iff the obligation was refuted by a counterexample.
    #[must_use]
    pub const fn is_refuted(&self) -> bool {
        self.refutation.is_some()
    }

    /// Returns `true` iff the obligation achieved proof grade with no refutation
    /// and no Rung 8 validation failure.
    #[must_use]
    pub const fn is_proved(&self) -> bool {
        self.refutation.is_none()
            && !matches!(self.rung8_verified, Some(Err(_)))
            && self.grade.is_proof_grade()
    }

    /// Returns `true` iff this obligation licenses semantic rewrites or optimizations
    /// (`design/04-06 §2.1`: union of proof grade and waiver, strictly blocked by
    /// refutation or Rung 8 failure).
    #[must_use]
    pub const fn licenses_optimization(&self) -> bool {
        self.refutation.is_none()
            && !matches!(self.rung8_verified, Some(Err(_)))
            && (self.grade.is_proof_grade() || self.waiver.is_some())
    }

    /// Evaluates the exact §2.2 build-tier action for this verdict.
    #[must_use]
    pub fn policy_action(&self, policy: BuildPolicy, category: ObligationCategory) -> TierAction {
        if self.refutation.is_some() || matches!(self.rung8_verified, Some(Err(_))) {
            return TierAction::Reject;
        }
        if matches!(
            category,
            ObligationCategory::Refuted | ObligationCategory::Hole
        ) {
            return TierAction::Reject;
        }
        if let Some(waiver) = &self.waiver {
            if waiver.kind == WaiverKind::ForeignGranted {
                return TierAction::Note;
            }
            if self.grade.is_proof_grade() {
                return match policy.tier {
                    BuildTier::Default => TierAction::Note,
                    BuildTier::Strict | BuildTier::Total => TierAction::Reject,
                };
            }
            return evaluate_tier_policy(policy, ObligationCategory::WrittenTrust, false);
        }
        evaluate_tier_policy(policy, category, self.grade.is_proof_grade())
    }
}

/// Computes the canonical `Domain::Cert` BLAKE3 content address of an obligation.
#[must_use]
pub fn compute_obligation_digest(
    binders: &[ObligationBinder],
    premises: &[ProofExpr],
    goal: &ProofExpr,
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(OBLIGATION_HASH_TAG);
    h.write_u64(binders.len() as u64);
    for b in binders {
        h.write_u32(b.var.raw());
        hash_domain(&mut h, &b.domain);
    }
    h.write_u64(premises.len() as u64);
    for p in premises {
        h.write_digest(expr_digest(p));
    }
    h.write_digest(expr_digest(goal));
    h.finish()
}

fn hash_domain(h: &mut Hasher, root: &BinderDomain) {
    let mut stack = vec![root];
    while let Some(dom) = stack.pop() {
        match dom {
            BinderDomain::Bool => h.write_tag(1),
            BinderDomain::FiniteAtoms(atoms) => {
                h.write_tag(2);
                h.write_u64(atoms.len() as u64);
                for a in atoms {
                    h.write_u32(a.raw());
                }
            }
            BinderDomain::FiniteVals(vals) => {
                h.write_tag(3);
                h.write_u64(vals.len() as u64);
                for v in vals {
                    h.write_digest(expr_digest(&ProofExpr::Val(v.clone())));
                }
            }
            BinderDomain::IntRange { lo, hi } => {
                h.write_tag(4);
                h.write_str(&lo.to_string());
                h.write_str(&hi.to_string());
            }
            BinderDomain::Int => h.write_tag(5),
            BinderDomain::ParametricShape { type_var, arity } => {
                h.write_tag(6);
                h.write_u32(type_var.raw());
                h.write_u64(*arity as u64);
            }
            BinderDomain::Tuple(elems) => {
                h.write_tag(7);
                h.write_u64(elems.len() as u64);
                for e in elems.iter().rev() {
                    stack.push(e);
                }
            }
        }
    }
}
