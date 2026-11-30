//! Typed errors and deterministic structural refusals for set-theoretic types.
//!
//! Emptiness and subtyping are sound and polynomial (`design/04-01 §2.3.2`):
//! exact over scalars, atoms, tuples, records, and single-clause arrows,
//! conservatively checking single-negative (and length-partitioned array)
//! collection covers so unproven disjunctions remain inhabited rather than
//! unsoundly empty. Whenever a query falls outside the `O(n log n)` tractable
//! fragment (multi-way compound CNF-to-DNF cross-products, coupled multi-box
//! tuple covers, partially overlapping arrow intersections, or non-dividing
//! coprime congruence covers), [`TypeRefusal`] is returned with a plain-English
//! explanation and actionable repair hint.

use thiserror::Error;
use zed_domains::{DomainRefusal, RefusalKind};
use zed_ds::DsError;

/// Structural category describing why a type operation refused an input.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TypeRefusalKind {
    /// Underlying scalar or relational refinement domain refused the operation.
    Domain(RefusalKind),
    /// Type arena reached the maximum `u32::MAX` handle capacity.
    CapacityOverflow,
    /// Intersecting multiple unfactorable compound disjunctions in the same
    /// carrier and arity would cause quadratic or exponential DNF blowup.
    CompoundDnfCrossProduct,
    /// Subtracting three or more mutually oblique, unfactorable tuple boxes
    /// requires general multi-dimensional hypercube cover search.
    CoupledTupleCover,
    /// Checking a negative arrow against multiple partially overlapping positive
    /// arrows requires exponential subset enumeration.
    OverlappingArrowIntersection,
    /// Checking coverage by mutually non-dividing coprime congruence classes
    /// lies in the coNP-complete exact covering system fragment.
    CoprimeCongruenceCover,
}

/// Deterministic structural refusal returned when an exact `O(n log n)` type
/// procedure cannot decide an input without superlinear blowup.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Error)]
#[error("{kind:?}: {reason} (hint: {repair_hint})")]
pub struct TypeRefusal {
    /// Structural refusal category.
    pub kind: TypeRefusalKind,
    /// Plain-English explanation of why the input was refused.
    pub reason: String,
    /// Actionable repair suggestion for the caller or user.
    pub repair_hint: &'static str,
}

impl TypeRefusal {
    /// Constructs a refusal for a multi-way compound DNF cross-product.
    #[must_use]
    pub fn compound_dnf_cross_product(detail: impl Into<String>) -> Self {
        Self {
            kind: TypeRefusalKind::CompoundDnfCrossProduct,
            reason: detail.into(),
            repair_hint: "factor common components out of the compound union or case-split explicitly with `is` or `match`",
        }
    }

    /// Constructs a refusal for an unfactorable coupled multi-box tuple cover.
    #[must_use]
    pub fn coupled_tuple_cover(arity: usize, oblique_boxes: usize) -> Self {
        Self {
            kind: TypeRefusalKind::CoupledTupleCover,
            reason: format!(
                "{oblique_boxes} mutually oblique {arity}-tuples cannot be factored into single-axis slices"
            ),
            repair_hint: "split the match or type annotation along one tuple coordinate at a time",
        }
    }

    /// Constructs a refusal for partially overlapping positive arrow intersections.
    #[must_use]
    pub fn overlapping_arrow_intersection(active_arrows: usize) -> Self {
        Self {
            kind: TypeRefusalKind::OverlappingArrowIntersection,
            reason: format!(
                "{active_arrows} positive arrows have partially overlapping domains covering the target arrow"
            ),
            repair_hint: "partition overloaded function domains into disjoint or nested refinements",
        }
    }

    /// Constructs a refusal for a non-dividing coprime congruence covering system.
    #[must_use]
    pub fn coprime_congruence_cover(count: usize) -> Self {
        Self {
            kind: TypeRefusalKind::CoprimeCongruenceCover,
            reason: format!(
                "{count} negative congruence classes have mutually non-dividing moduli with combined density >= 1"
            ),
            repair_hint: "express modular partitions with a common modulus or a nested divisor chain",
        }
    }

    /// Constructs a refusal for arena handle capacity exhaustion.
    #[must_use]
    pub fn capacity_overflow(what: &'static str) -> Self {
        Self {
            kind: TypeRefusalKind::CapacityOverflow,
            reason: format!("{what} exceeded maximum u32 handle capacity"),
            repair_hint: "split the compilation unit into smaller modules",
        }
    }
}

impl From<DomainRefusal> for TypeRefusal {
    fn from(refusal: DomainRefusal) -> Self {
        Self {
            kind: TypeRefusalKind::Domain(refusal.kind),
            reason: refusal.reason,
            repair_hint: refusal.repair_hint,
        }
    }
}

impl From<DsError> for TypeRefusal {
    fn from(err: DsError) -> Self {
        Self {
            kind: TypeRefusalKind::CapacityOverflow,
            reason: err.to_string(),
            repair_hint: "split the compilation unit into smaller modules",
        }
    }
}
