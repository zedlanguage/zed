//! Public context, port-commutation policy, and typed error definitions for
//! independent 28-law structural replay.

use std::collections::BTreeMap;

use thiserror::Error;
use zed_intern::SymId;
use zed_zir::ZirError;

use crate::cert::{AlgebraLawId, RewriteRule};
use crate::cert_error::CertError;
use crate::farkas::FarkasError;

/// Default maximum `Theta` body node count eligible for Law 12 unfolding.
pub const DEFAULT_MAX_UNFOLD_NODES: usize = 16;

/// Declared commutativity policy for a named port under Law 23
/// (`PortCommutationBarrier`).
///
/// Defaults fail-closed to [`PortCommutePolicy::None`]: port operations never
/// commute unless explicitly authorized in [`LawReplayContext`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum PortCommutePolicy {
    /// Operations on this port never commute (fail-closed default).
    #[default]
    None,
    /// All independent operations on this port commute freely.
    All,
    /// Independent operations commute outside `Theta` loops and are never CSEd.
    Interchangeable,
    /// Operations commute only with a proved distinct-key Farkas witness.
    DistinctKeys,
    /// Operations commute only on statically disjoint keypaths.
    Keypath,
}

/// Policy and environment context supplied to the independent law replayer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LawReplayContext {
    /// When `false` (strict default), IEEE-754 float reassociation is forbidden.
    pub determinism_relaxed: bool,
    /// Explicit per-port commutativity permissions (absent ports default to `None`).
    pub port_commutativity: BTreeMap<SymId, PortCommutePolicy>,
    /// Interned `#notFound` atom symbol required for Law 19 empty `MapGet` rewrites.
    pub not_found_atom: Option<SymId>,
    /// Maximum `Theta` body node count accepted for Law 12 one-step unfolding.
    pub max_unfold_nodes: usize,
}

impl Default for LawReplayContext {
    fn default() -> Self {
        Self::strict()
    }
}

impl LawReplayContext {
    /// Constructs the fail-closed strict verification context: bit-identical
    /// determinism, no port commutations permitted, no implicit `#notFound`
    /// atom, and `max_unfold_nodes = 16`.
    #[must_use]
    pub fn strict() -> Self {
        Self {
            determinism_relaxed: false,
            port_commutativity: BTreeMap::new(),
            not_found_atom: None,
            max_unfold_nodes: DEFAULT_MAX_UNFOLD_NODES,
        }
    }

    /// Authorizes `policy` for `port`.
    #[must_use]
    pub fn with_port_policy(mut self, port: SymId, policy: PortCommutePolicy) -> Self {
        self.port_commutativity.insert(port, policy);
        self
    }

    /// Sets the interned `#notFound` atom used when replaying Law 19 empty lookups.
    #[must_use]
    pub const fn with_not_found_atom(mut self, atom: SymId) -> Self {
        self.not_found_atom = Some(atom);
        self
    }

    /// Controls whether IEEE-754 float reassociation is permitted.
    #[must_use]
    pub const fn with_determinism_relaxed(mut self, relaxed: bool) -> Self {
        self.determinism_relaxed = relaxed;
        self
    }

    /// Sets the maximum `Theta` body node count permitted by Law 12 unfolding.
    #[must_use]
    pub const fn with_max_unfold_nodes(mut self, max_nodes: usize) -> Self {
        self.max_unfold_nodes = max_nodes;
        self
    }

    /// Returns the authorized commutativity policy for `port` (fail-closed `None`).
    #[must_use]
    pub fn port_policy(&self, port: SymId) -> PortCommutePolicy {
        self.port_commutativity
            .get(&port)
            .copied()
            .unwrap_or(PortCommutePolicy::None)
    }
}

/// Rejection reasons of the independent 28-law structural replay verifier.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum LawReplayError {
    /// Input `before` module failed structural ZIR validation.
    #[error("invalid `before` ZIR module: {0}")]
    InvalidBeforeZir(#[source] ZirError),
    /// Output `after` module failed structural ZIR validation.
    #[error("invalid `after` ZIR module: {0}")]
    InvalidAfterZir(#[source] ZirError),
    /// Independently replayed ZIR module at `step` failed structural validation.
    #[error("invalid replayed ZIR module at step {step}: {source}")]
    InvalidReplayedZir {
        /// Zero-based step index.
        step: usize,
        /// Underlying ZIR validation defect.
        #[source]
        source: ZirError,
    },
    /// Certificate failed structural validation or hash chaining.
    #[error("invalid rewrite certificate: {0}")]
    InvalidCert(#[from] CertError),
    /// `before` module α-invariant hash disagrees with the certificate step.
    #[error("`before` module hash mismatch at step {step}")]
    BeforeHashMismatch {
        /// Zero-based step index.
        step: usize,
    },
    /// `after` module α-invariant hash disagrees with the certificate step.
    #[error("`after` module hash mismatch at step {step}")]
    AfterHashMismatch {
        /// Zero-based step index.
        step: usize,
    },
    /// Supplied trace snapshot count does not match `cert.steps.len()`.
    #[error("trace state count {found} does not match certificate step count {expected}")]
    TraceLengthMismatch {
        /// Expected number of post-step modules.
        expected: usize,
        /// Supplied number of post-step modules.
        found: usize,
    },
    /// Step carries a non-law justification (`DomainFact` or `Fusion`).
    #[error("step {step} justification {rule:?} is not an algebraic law step")]
    UnsupportedJustification {
        /// Zero-based step index.
        step: usize,
        /// Unsupported rule kind.
        rule: RewriteRule,
    },
    /// Step declares an empty matched-node set.
    #[error("step {step} has an empty matched node set")]
    EmptyMatchedNodes {
        /// Zero-based step index.
        step: usize,
    },
    /// Step matched-node list is not strictly ascending.
    #[error("step {step} matched node ids are not strictly ascending")]
    UnsortedMatchedNodes {
        /// Zero-based step index.
        step: usize,
    },
    /// Step cites a matched node id outside `before.nodes`.
    #[error("step {step} matched node {node} is out of bounds (node count {node_count})")]
    MatchedNodeOutOfBounds {
        /// Zero-based step index.
        step: usize,
        /// Out-of-bounds node id.
        node: u32,
        /// Number of nodes in `before`.
        node_count: usize,
    },
    /// A claimed matched node did not satisfy the law's structural or side conditions.
    #[error("step {step} failed side conditions for {law:?} at node {node}")]
    SideConditionFailed {
        /// Zero-based step index.
        step: usize,
        /// Claimed catalog law.
        law: AlgebraLawId,
        /// First unexplained or rejected matched node id.
        node: u32,
    },
    /// Embedded Farkas linear side-condition witness failed replay.
    #[error("step {step} invalid linear witness: {source}")]
    InvalidLinearWitness {
        /// Zero-based step index.
        step: usize,
        /// Underlying Farkas replay failure.
        #[source]
        source: FarkasError,
    },
    /// Law step required a Farkas linear witness, but `side` was `None`.
    #[error("step {step} missing required linear witness for {law:?}")]
    MissingLinearWitness {
        /// Zero-based step index.
        step: usize,
        /// Law requiring a linear side condition.
        law: AlgebraLawId,
    },
    /// Embedded linear witness does not match the step's proved side-condition problem.
    #[error("step {step} linear witness does not match side-condition obligation for {law:?}")]
    LinearWitnessMismatch {
        /// Zero-based step index.
        step: usize,
        /// Law whose linear obligation was mismatched.
        law: AlgebraLawId,
    },
    /// Independent replay produced a different α-invariant module hash than `step.after`.
    #[error("step {step} replayed module hash does not match `after` for {law:?}")]
    ReplayHashMismatch {
        /// Zero-based step index.
        step: usize,
        /// Replayed law.
        law: AlgebraLawId,
    },
    /// Output module retains a forged or conflicting multi-use `AliasClass::Unique` value.
    #[error("step {step} output retains conflicting multi-use AliasClass::Unique on {value:?}")]
    ForgedUniqueAlias {
        /// Zero-based step index (or `cert.steps.len()` for final output check).
        step: usize,
        /// Value carrying the conflicting `AliasClass::Unique` annotation.
        value: zed_zir::ValueId,
    },
}
