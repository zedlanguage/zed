//! Monotone e-class analysis lattice and `@cryptosafe` secret-bit invariants
//! (`R7-02a/egraph-core`, `design/04-type-system-and-verification/04-facets-units-and-security.md §7.4`).
//!
//! Every e-class carries a monotone secret bit (`false -> true` only), a
//! monotone `Wipe`-barrier flag, and a flat constant-folding lattice. Rewrites
//! flagged [`RewriteSafety::PublicOnly`] or [`RewriteSafety::EliminatesWipe`]
//! are refused fail-closed before mutating union-find state whenever a secret
//! or wipe-protected e-class is involved.

#![forbid(unsafe_code)]

use zed_num::{CanonF32, CanonF64, Int, Rat};

use super::node::{EClassId, EGraphError, ENode, ENodeId, SecretViolationKind};

/// `@cryptosafe` constant-time safety classification of an equational rewrite.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum RewriteSafety {
    /// Safe on both public and `@cryptosafe` secret classes (DIT-preserving, branch-free).
    SecretSafe = 0,
    /// Forbidden on secret classes (introduces branches, lookups, short-circuits, or non-DIT ops).
    PublicOnly = 1,
    /// Deletes or bypasses a `@cryptosafe` `Wipe` barrier node; always refused on wipe/secret classes.
    EliminatesWipe = 2,
}

/// Provenance reason attached to every proof-forest merge edge.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MergeReason {
    /// Explicit rewrite rule application carrying its rule ID and `@cryptosafe` safety class.
    Explicit {
        /// Stable identifier of the rewrite rule.
        rule_id: u32,
        /// Constant-time safety classification of this rule.
        safety: RewriteSafety,
    },
    /// Automatic congruence closure (`f(a) == f(b)` derived from `a == b`).
    Congruence,
    /// Associative-commutative canonicalization / flattening.
    AcCanonicalize,
    /// Exact constant folding carrying its `@cryptosafe` safety class.
    ConstantFold {
        /// Constant-time safety classification (e.g., `PublicOnly` for absorbing-zero folds).
        safety: RewriteSafety,
    },
}

impl MergeReason {
    /// Returns the `@cryptosafe` safety classification of this merge reason.
    #[must_use]
    pub const fn safety(self) -> RewriteSafety {
        match self {
            Self::Explicit { safety, .. } | Self::ConstantFold { safety } => safety,
            Self::Congruence | Self::AcCanonicalize => RewriteSafety::SecretSafe,
        }
    }
}

/// Flat monotone constant-value lattice tracked per e-class.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ConstLattice {
    /// No constant e-node has been observed in this class yet (lattice bottom).
    Unknown,
    /// Exact arbitrary-precision integer constant.
    Int(Int),
    /// Exact canonical rational constant.
    Rat(Rat),
    /// Canonical IEEE 754 `f64` constant.
    F64(CanonF64),
    /// Canonical IEEE 754 `f32` constant.
    F32(CanonF32),
    /// Boolean literal constant.
    Bool(bool),
    /// Distinct constants merged into the same class (lattice top).
    Conflict,
}

impl ConstLattice {
    /// Returns the stable discriminant byte used for framed BLAKE3 hashing.
    #[must_use]
    pub const fn tag(&self) -> u8 {
        match self {
            Self::Unknown => 0,
            Self::Int(_) => 1,
            Self::Rat(_) => 2,
            Self::F64(_) => 3,
            Self::F32(_) => 4,
            Self::Bool(_) => 5,
            Self::Conflict => 6,
        }
    }

    /// Extracts the initial constant-lattice value of a newly interned [`ENode`].
    #[must_use]
    pub fn from_node(node: &ENode) -> Self {
        match node {
            ENode::ConstInt(v) => Self::Int(v.clone()),
            ENode::ConstRat(v) => Self::Rat(v.clone()),
            ENode::ConstF64(v) => Self::F64(*v),
            ENode::ConstF32(v) => Self::F32(*v),
            ENode::ConstBool(v) => Self::Bool(*v),
            ENode::Var(_)
            | ENode::Unary(_, _)
            | ENode::Binary(_, _, _)
            | ENode::AcMulti(_, _)
            | ENode::CtSelect { .. }
            | ENode::Op { .. } => Self::Unknown,
        }
    }

    /// Computes the commutative, associative, idempotent lattice join `self ⊔ other`.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Unknown, rhs) => rhs.clone(),
            (lhs, Self::Unknown) => lhs.clone(),
            (lhs, rhs) if lhs == rhs => lhs.clone(),
            _ => Self::Conflict,
        }
    }
}

/// Internal per-e-class metadata stored in the flat e-class arena.
#[derive(Clone, Debug)]
pub(crate) struct EClassData {
    /// Canonical representative e-node originally assigned to this class.
    pub(crate) rep_node: ENodeId,
    /// Monotone `@cryptosafe` secret bit (`false -> true` only).
    pub(crate) secret: bool,
    /// Monotone flag recording whether any member e-node is a `Wipe` barrier.
    pub(crate) has_wipe: bool,
    /// Monotone constant-folding lattice value.
    pub(crate) const_val: ConstLattice,
    /// All e-node IDs currently belonging to this e-class (valid on canonical roots).
    pub(crate) nodes: Vec<ENodeId>,
    /// Parent `(enode_id, parent_class_id)` references pointing into this e-class.
    pub(crate) parents: Vec<(ENodeId, EClassId)>,
}

impl EClassData {
    /// Creates a singleton e-class record for a freshly interned e-node.
    pub(crate) fn singleton(node_id: ENodeId, node: &ENode, secret: bool) -> Self {
        Self {
            rep_node: node_id,
            secret,
            has_wipe: node.is_wipe(),
            const_val: ConstLattice::from_node(node),
            nodes: vec![node_id],
            parents: Vec::new(),
        }
    }
}

/// Checks the normative `@cryptosafe` secret-bit and `Wipe`-preservation guard
/// before any merge mutates union-find state.
pub(crate) fn check_merge_secret_invariant(
    lhs_id: EClassId,
    rhs_id: EClassId,
    lhs: &EClassData,
    rhs: &EClassData,
    reason: MergeReason,
) -> Result<(), EGraphError> {
    let either_secret = lhs.secret || rhs.secret;
    let either_wipe = lhs.has_wipe || rhs.has_wipe;
    match reason.safety() {
        RewriteSafety::SecretSafe => Ok(()),
        RewriteSafety::PublicOnly => {
            if either_secret {
                return Err(EGraphError::SecretInvariantViolation {
                    lhs: lhs_id,
                    rhs: rhs_id,
                    reason: SecretViolationKind::UnsafeRewriteOnSecret,
                });
            }
            Ok(())
        }
        RewriteSafety::EliminatesWipe => {
            if either_secret || either_wipe {
                return Err(EGraphError::SecretInvariantViolation {
                    lhs: lhs_id,
                    rhs: rhs_id,
                    reason: SecretViolationKind::WipeElisionOnSecret,
                });
            }
            Ok(())
        }
    }
}
