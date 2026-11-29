//! Deterministic structural refusal types for refinement and relational domains.
//!
//! When a constraint system lies outside the provably exact `O(n log n)`
//! tractable fragment (for example, coupled multi-variable cycles or moduli
//! exceeding the configured bit bound), solvers return [`DomainRefusal`] with
//! a plain-English reason and actionable repair hint rather than timing out,
//! exhausting memory, or silently reporting UNSAT.

use thiserror::Error;

/// Structural category describing why a domain solver refused an input.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RefusalKind {
    /// Constraint contains a nonlinear product or unsupported term form.
    NonLinearTerm,
    /// Constraint system contains a coupled multi-variable cyclic core outside
    /// the tractable `O(n log n)` fragment.
    CoupledDenseSystem,
    /// Combined congruence modulus (`lcm`) would exceed the configured bit bound.
    ModulusOverflow,
    /// Exact integer solution requires unbounded case splitting over odd parity
    /// cycles or disjunctions.
    UnboundedSplit,
    /// Variable identifier exceeds the declared variable count.
    VarOutOfBounds,
    /// Constraint structure is malformed (for example, zero modulus or empty term list).
    InvalidConstraint,
}

/// Deterministic structural refusal returned when an exact `O(n log n)` solver
/// cannot decide an input without superlinear blowup.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Error)]
#[error("{kind:?}: {reason} (hint: {repair_hint})")]
pub struct DomainRefusal {
    /// Structural refusal category.
    pub kind: RefusalKind,
    /// Plain-English explanation of why the input was refused.
    pub reason: String,
    /// Actionable repair suggestion for the user or calling pass.
    pub repair_hint: &'static str,
}

impl DomainRefusal {
    /// Constructs a refusal for a nonlinear term.
    #[must_use]
    pub fn non_linear(detail: impl Into<String>) -> Self {
        Self {
            kind: RefusalKind::NonLinearTerm,
            reason: detail.into(),
            repair_hint: "introduce a named intermediate binding or factor the constraint into linear bounds",
        }
    }

    /// Constructs a refusal for a coupled dense cyclic relational system.
    #[must_use]
    pub fn coupled_dense_system(detail: impl Into<String>) -> Self {
        Self {
            kind: RefusalKind::CoupledDenseSystem,
            reason: detail.into(),
            repair_hint: "add an explicit intermediate bound or split the coupled constraint cycle into acyclic steps",
        }
    }

    /// Constructs a refusal for a congruence modulus bit-width overflow.
    #[must_use]
    pub fn modulus_overflow(max_bits: u64) -> Self {
        Self {
            kind: RefusalKind::ModulusOverflow,
            reason: format!("combined congruence modulus exceeds {max_bits}-bit structural limit"),
            repair_hint: "use smaller or compatible congruence moduli",
        }
    }

    /// Constructs a refusal for an unbounded parity or disjunctive split.
    #[must_use]
    pub fn unbounded_split(detail: impl Into<String>) -> Self {
        Self {
            kind: RefusalKind::UnboundedSplit,
            reason: detail.into(),
            repair_hint: "add an explicit range or parity assertion on one variable in the cycle",
        }
    }

    /// Constructs a refusal for an out-of-bounds variable handle.
    #[must_use]
    pub fn var_out_of_bounds(var: u32, var_count: usize) -> Self {
        Self {
            kind: RefusalKind::VarOutOfBounds,
            reason: format!("variable v{var} exceeds declared variable count {var_count}"),
            repair_hint: "declare all referenced variables before constructing the constraint system",
        }
    }

    /// Constructs a refusal for a malformed constraint.
    #[must_use]
    pub fn invalid_constraint(detail: impl Into<String>) -> Self {
        Self {
            kind: RefusalKind::InvalidConstraint,
            reason: detail.into(),
            repair_hint: "ensure moduli are positive and constraints reference valid terms",
        }
    }
}
