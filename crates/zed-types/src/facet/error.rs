//! Structured errors for facet algebra, finite lattice laws, registry, and
//! attachment operations (`design/04-04 §2`).

#![forbid(unsafe_code)]

use thiserror::Error;

use super::{FacetArg, FacetId, FacetKind, LatticeLawKind};

/// Structured errors returned by facet algebra, lattice law, registry, and attachment operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FacetError {
    /// Violated `(has_holds) == (kind == Evidence)` (`design/04-04 §2.2`).
    #[error(
        "facet `{name}` has kind {} with has_holds={has_holds}: `holds` must be present iff kind is `#evidence`",
        kind.as_str()
    )]
    InvalidHoldsContract {
        /// Facet name.
        name: String,
        /// Declared facet kind.
        kind: FacetKind,
        /// Whether `holds` was supplied.
        has_holds: bool,
    },
    /// Violated `!(repeatable && removable)` (`design/04-04 §2.2`).
    #[error("facet `{name}` cannot be both `repeatable` and `removable`")]
    RepeatableAndRemovable {
        /// Facet name.
        name: String,
    },
    /// Declared an empty target mask.
    #[error("facet `{name}` must allow at least one target category")]
    EmptyTargets {
        /// Facet name.
        name: String,
    },
    /// Finite lattice contained zero elements.
    #[error("finite lattice must contain at least one element")]
    EmptyLattice,
    /// Finite lattice table had mismatched dimensions or an out-of-range element index.
    #[error("malformed finite lattice table: {detail}")]
    MalformedLatticeTable {
        /// Plain-English description of the shape/index error.
        detail: String,
    },
    /// Finite lattice violated one of the 9 normative `Lattice(E)` laws (`design/04-04 §2.2`).
    #[error("lattice law `{law:?}` violated at witness {witness:?}: {detail}")]
    LatticeLawViolation {
        /// Violated lattice law.
        law: LatticeLawKind,
        /// Concrete violating element index tuple.
        witness: Vec<u16>,
        /// Human-readable counterexample explanation.
        detail: String,
    },
    /// Attempted to register a distinct facet under an already-registered name.
    #[error("duplicate facet name `{name}` (existing {existing}, incoming {incoming})")]
    DuplicateFacetName {
        /// Colliding facet name.
        name: String,
        /// Already-registered facet id.
        existing: FacetId,
        /// Conflicting incoming facet id.
        incoming: FacetId,
    },
    /// Referenced a [`FacetId`] not present in the [`super::FacetRegistry`].
    #[error("unknown facet id {0}")]
    UnknownFacet(FacetId),
    /// Reduction table dimensions did not match its `of` and `from` facet lattices.
    #[error("reduction `{name}` table mismatch: {detail}")]
    ReductionDomainMismatch {
        /// Reduction name.
        name: String,
        /// Plain-English explanation.
        detail: String,
    },
    /// Non-repeatable facet received two distinct arguments on one entity (`design/04-04 §2.3.3`).
    #[error("conflicting `{facet_name}` fact: existing `{existing}` vs incoming `{incoming}`")]
    ContradictoryAttachment {
        /// Facet name.
        facet_name: String,
        /// Existing carried argument.
        existing: FacetArg,
        /// Conflicting incoming argument.
        incoming: FacetArg,
        /// Whether the existing fact was derived from operands.
        existing_derived: bool,
        /// Optional opaque source-site index of the first occurrence.
        first_site: Option<u32>,
        /// Optional opaque source-site index of the second occurrence.
        second_site: Option<u32>,
    },
    /// Repeatable facet set rejected a contradictory pair (`design/04-04 §2.3.3`).
    #[error("contradictory repeatable `{facet_name}` pair (`{first}` vs `{second}`): {reason}")]
    ContradictoryRepeatablePair {
        /// Facet name.
        facet_name: String,
        /// First argument in the conflicting pair.
        first: FacetArg,
        /// Second argument in the conflicting pair.
        second: FacetArg,
        /// Validator explanation.
        reason: String,
    },
    /// Attempted `without` on a type (`design/04-04 §2.3.5`).
    #[error("`without {facet_name}(...)` is only valid after a value expression, never on a type")]
    InvalidRemovalOnType {
        /// Facet name.
        facet_name: String,
    },
    /// Attempted `without` on a facet with `removable: false` (`design/04-04 §2.3.5`).
    #[error("facet `{facet_name}` is not removable (`removable: false`)")]
    NotRemovable {
        /// Facet name.
        facet_name: String,
    },
    /// Attempted `without` when the exact argument was not statically carried (`design/04-04 §2.3.5`).
    #[error("value does not statically carry `{facet_name}({expected})` for `without` removal")]
    MissingForRemoval {
        /// Facet name.
        facet_name: String,
        /// Exact argument requested for removal.
        expected: FacetArg,
    },
}

/// Rejects duplicate element names in a finite lattice in `O(n)` time.
pub(crate) fn check_unique_lattice_names(elem_names: &[String]) -> Result<(), FacetError> {
    let mut seen = std::collections::HashSet::with_capacity(elem_names.len());
    for name in elem_names {
        if !seen.insert(name.as_str()) {
            return Err(FacetError::MalformedLatticeTable {
                detail: format!("duplicate lattice element name `{name}`"),
            });
        }
    }
    Ok(())
}
