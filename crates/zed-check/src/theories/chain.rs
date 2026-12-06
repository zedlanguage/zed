//! `#chain` equational and ordered derivation verifier plus proof-hole
//! leading-symbol law candidate index (`design/04-01 §8.2(2)`, `design/04-06 §4.1, §4.4`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;

use super::chain_step::{compute_chain_digest, verify_single_link};
use super::error::TheoryError;
use super::expr::{TheoryBinOp, TheoryExpr, TheoryPath, TheoryRewriteDir, leading_symbol};
use super::model::{TheoryEvidenceGrade, TheoryId, TheoryLaw};
use super::registry::TheoryRegistry;

/// Transitive binary relation connecting adjacent `#chain` claims.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ChainRelation {
    /// Equality `a == b`.
    Eq,
    /// Less-than-or-equal `a <= b`.
    Le,
    /// Strict less-than `a < b`.
    Lt,
    /// Greater-than-or-equal `a >= b`.
    Ge,
    /// Strict greater-than `a > b`.
    Gt,
    /// Implication `a => b`.
    Implies,
}

impl ChainRelation {
    /// Converts this relation to the corresponding [`TheoryBinOp`].
    #[must_use]
    pub const fn to_bin_op(self) -> TheoryBinOp {
        match self {
            Self::Eq => TheoryBinOp::Eq,
            Self::Le => TheoryBinOp::Le,
            Self::Lt => TheoryBinOp::Lt,
            Self::Ge => TheoryBinOp::Ge,
            Self::Gt => TheoryBinOp::Gt,
            Self::Implies => TheoryBinOp::Implies,
        }
    }

    /// Composes two adjacent chain relations transitively, returning `None` when
    /// incompatible (e.g., mixing ascending `<` with descending `>`).
    #[must_use]
    pub const fn compose(self, next: Self) -> Option<Self> {
        match (self, next) {
            (Self::Eq, r) | (r, Self::Eq) => Some(r),
            (Self::Le, Self::Le) => Some(Self::Le),
            (Self::Lt, Self::Le | Self::Lt) | (Self::Le, Self::Lt) => Some(Self::Lt),
            (Self::Ge, Self::Ge) => Some(Self::Ge),
            (Self::Gt, Self::Ge | Self::Gt) | (Self::Ge, Self::Gt) => Some(Self::Gt),
            (Self::Implies, Self::Implies) => Some(Self::Implies),
            _ => None,
        }
    }

    pub(super) const fn tag(self) -> u8 {
        match self {
            Self::Eq => 0,
            Self::Le => 1,
            Self::Lt => 2,
            Self::Ge => 3,
            Self::Gt => 4,
            Self::Implies => 5,
        }
    }
}

/// Justification for a single `#chain` link `claims[i] R claims[i + 1]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ChainLinkKind {
    /// Reflexivity (`a == a`, `a <= a`, `a >= a`, `p => p`).
    Reflexivity,
    /// Matches an active hypothesis `claims[i] R claims[i + 1]` directly.
    Hypothesis,
    /// Equality symmetry from an active hypothesis `claims[i + 1] == claims[i]`.
    SymmetryHyp,
    /// Single capture-avoiding equational rewrite using a named law at `at`
    /// inside `claims[i]` (`rewrite_rhs == false`) or `claims[i + 1]` (`rewrite_rhs == true`).
    LawRewrite {
        /// Cited law name in scope (theory law or ambient proved law).
        law_name: SymId,
        /// Direction in which the equality law is applied.
        direction: TheoryRewriteDir,
        /// Path inside the chosen side (`claims[i]` or `claims[i + 1]`).
        at: TheoryPath,
        /// Whether to rewrite `claims[i + 1]` to match `claims[i]`.
        rewrite_rhs: bool,
        /// Binder instantiation map matching the law's binders.
        bindings: Vec<(SymId, TheoryExpr)>,
    },
    /// Direct instantiation of a named law matching `claims[i] R claims[i + 1]`.
    LawUse {
        /// Cited law name.
        law_name: SymId,
        /// Positional instantiation arguments matching the law's binders.
        args: Vec<TheoryExpr>,
    },
    /// Deferred `@decides` reflection link (checked strictly post-`mix` in `zed-stage::decides`).
    ReflectHint {
        /// Name of the registered `@decides` normalizer.
        normalizer: SymId,
        /// Canonical digest of the link formula `claims[i] R claims[i + 1]`.
        formula_digest: Digest,
    },
    /// Explicit Rung-9 waiver (`#assume(why:)`, always lowers grade to `Assumed`).
    Assume {
        /// Non-empty human justification.
        why: String,
    },
}

/// One step linking `claims[i]` to `claims[i + 1]` inside a [`ChainDerivation`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainStep {
    /// Relation established by this step.
    pub relation: ChainRelation,
    /// Rule justification for this link.
    pub justification: ChainLinkKind,
    /// Source span of this derivation step.
    pub span: Span,
}

/// Complete `#chain` equational or ordered derivation (`design/04-01 §8.2(2)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainDerivation {
    /// Optional owning algebraic theory supplying in-scope axiom laws.
    pub theory: Option<TheoryId>,
    /// Active hypotheses assumed during the derivation.
    pub hypotheses: Vec<TheoryExpr>,
    /// Intermediate claim terms (`claims.len() == steps.len() + 1`, `steps.len() >= 1`).
    pub claims: Vec<TheoryExpr>,
    /// Adjacent link justifications (`steps.len() >= 1`).
    pub steps: Vec<ChainStep>,
    /// Derivation block span.
    pub span: Span,
}

/// Verified summary of a checked [`ChainDerivation`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedChain {
    /// Transitive summary relation between `start` and `end`.
    pub summary_relation: ChainRelation,
    /// First claim `claims[0]`.
    pub start: TheoryExpr,
    /// Final claim `claims[last]`.
    pub end: TheoryExpr,
    /// Monotone minimum evidence grade across all cited laws and steps.
    pub grade: TheoryEvidenceGrade,
    /// Deduplicated, sorted law symbols cited across the chain.
    pub cited_laws: Vec<SymId>,
    /// Zero-based indices of `ReflectHint` steps awaiting Layer-3 `@decides` replay.
    pub pending_reflect_steps: Vec<usize>,
    /// Canonical `Domain::Cert` BLAKE3 digest of this verified chain.
    pub chain_digest: Digest,
}

/// Leading-symbol index over proved laws for `O(1)` proof-hole and failed-link
/// repair candidate discovery (`design/04-06 §4.4`).
#[derive(Clone, Debug, Default)]
pub struct LawHeadIndex {
    by_head: FastHashMap<Option<SymId>, Vec<SymId>>,
}

impl LawHeadIndex {
    /// Builds a deterministic leading-symbol index over `laws`.
    #[must_use]
    pub fn build(laws: &[TheoryLaw]) -> Self {
        let mut by_head: FastHashMap<Option<SymId>, Vec<SymId>> = FastHashMap::default();
        for law in laws {
            let head = leading_symbol(&law.conclusion);
            by_head.entry(head).or_default().push(law.name);
        }
        for bucket in by_head.values_mut() {
            bucket.sort_unstable();
            bucket.dedup();
        }
        Self { by_head }
    }

    /// Returns candidate law names matching `goal`'s leading symbol in `O(1)`
    /// with zero allocations.
    #[inline]
    #[must_use]
    pub fn candidates_for(&self, goal: &TheoryExpr) -> &[SymId] {
        let head = leading_symbol(goal);
        self.by_head.get(&head).map_or(&[], Vec::as_slice)
    }
}

/// Verifies every link and transitive relation of `derivation` strictly iteratively.
///
/// # Errors
/// Returns [`TheoryError::ChainInvalidStep`] on structural errors, incompatible
/// relations, missing/unproved laws, capture violations, or disallowed waivers.
pub fn verify_chain_derivation(
    registry: &TheoryRegistry,
    ambient_laws: &FastHashMap<SymId, (TheoryLaw, TheoryEvidenceGrade)>,
    derivation: &ChainDerivation,
    allow_assumed: bool,
    interner: &Interner,
) -> Result<VerifiedChain, TheoryError> {
    if derivation.steps.is_empty() || derivation.claims.len() != derivation.steps.len() + 1 {
        return Err(TheoryError::ChainInvalidStep {
            step: 0,
            detail: "chain must have >= 1 step and `claims.len() == steps.len() + 1`".to_owned(),
            span: derivation.span,
        });
    }
    let law_scope = collect_law_scope(registry, ambient_laws, derivation)?;
    let hyp_set: FastHashSet<&TheoryExpr> = derivation.hypotheses.iter().collect();

    let mut summary_rel = derivation.steps[0].relation;
    let mut grade = TheoryEvidenceGrade::Proved;
    let mut cited: FastHashSet<SymId> = FastHashSet::default();
    let mut pending_reflect_steps = Vec::new();

    for (idx, step) in derivation.steps.iter().enumerate() {
        if idx > 0 {
            summary_rel = summary_rel.compose(step.relation).ok_or_else(|| {
                TheoryError::ChainInvalidStep {
                    step: idx,
                    detail: format!(
                        "incompatible chain relations `{summary_rel:?}` followed by `{:?}`",
                        step.relation
                    ),
                    span: step.span,
                }
            })?;
        }
        let step_grade = verify_single_link(
            idx,
            step,
            &derivation.claims[idx],
            &derivation.claims[idx + 1],
            &law_scope,
            &hyp_set,
            allow_assumed,
            interner,
            &mut cited,
            &mut pending_reflect_steps,
        )?;
        grade = grade.meet(step_grade);
    }

    let mut cited_laws: Vec<SymId> = cited.into_iter().collect();
    cited_laws.sort_unstable();
    let start = derivation.claims[0].clone();
    let end = derivation.claims[derivation.steps.len()].clone();
    let chain_digest = compute_chain_digest(summary_rel, &derivation.claims, &cited_laws, interner);

    Ok(VerifiedChain {
        summary_relation: summary_rel,
        start,
        end,
        grade,
        cited_laws,
        pending_reflect_steps,
        chain_digest,
    })
}

fn collect_law_scope<'a>(
    registry: &'a TheoryRegistry,
    ambient: &'a FastHashMap<SymId, (TheoryLaw, TheoryEvidenceGrade)>,
    derivation: &ChainDerivation,
) -> Result<FastHashMap<SymId, (&'a TheoryLaw, TheoryEvidenceGrade)>, TheoryError> {
    let mut scope: FastHashMap<SymId, (&'a TheoryLaw, TheoryEvidenceGrade)> =
        FastHashMap::with_capacity_and_hasher(ambient.len(), Default::default());
    for (&name, (law, g)) in ambient {
        scope.insert(name, (law, *g));
    }
    if let Some(tid) = derivation.theory {
        let Some(exp) = registry.expanded(tid) else {
            return Err(TheoryError::ChainInvalidStep {
                step: 0,
                detail: format!("unknown theory `{tid:?}` referenced by `#chain`"),
                span: derivation.span,
            });
        };
        for law in &exp.laws {
            scope.insert(law.name, (law, TheoryEvidenceGrade::Axiom));
        }
    }
    Ok(scope)
}
