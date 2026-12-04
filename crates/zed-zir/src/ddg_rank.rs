//! Three-Tier Algebraic Data Dependency Graph (DDG) rank and version metadata
//! attached to canonical ZIR value edges (`design/01-01`, `design/03-01`,
//! `design/03-04`, `design/03-05`, `design/06-04`, `R5-03/ddg-zir-ir`).
//!
//! Stored in an optional parallel table [`crate::ZirModule::ddg_ranks`] so
//! existing [`crate::EdgeFact`] struct literals remain 100% source-compatible
//! while carrying exact version-binding and well-founded partial-order metadata
//! into `zed-verify`.

use crate::ir::ValueId;

/// Coarse three-tier stratification of a runtime DDG edge.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DdgTier {
    /// Tier 1: statically determinable acyclic dataflow in source.
    Tier1Static,
    /// Tier 2: branch-selected or versioned data-dependent indexing / disjoint write.
    Tier2Dynamic,
    /// Tier 3: unfolding loop/generation lag, hyperplane wavefront, recursive call, or wave delay.
    Tier3HigherOrder,
}

/// Lexicographic `(epoch, step)` version rank witnessing exact immutable version
/// binding and well-founded partial ordering (`rank(u) < rank(v)`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VersionRank {
    /// Outer immutable version, collection snapshot, generation, or wave epoch.
    pub epoch: u64,
    /// Intra-epoch partial-order rank strictly increasing along dependencies.
    pub step: u64,
}

impl VersionRank {
    /// Creates a [`VersionRank`] from `(epoch, step)`.
    #[inline]
    #[must_use]
    pub const fn new(epoch: u64, step: u64) -> Self {
        Self { epoch, step }
    }

    /// Returns `true` iff `self` strictly precedes `other` in lexicographic `(epoch, step)` order.
    #[inline]
    #[must_use]
    pub const fn strictly_precedes(self, other: Self) -> bool {
        self.epoch < other.epoch || (self.epoch == other.epoch && self.step < other.step)
    }
}

/// Algebraic DDG stratification witness attached to a ZIR SSA value edge.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DdgEdgeRank {
    /// Tier 1: static acyclic intra-region data dependency.
    Tier1Static,
    /// Tier 2: conditional / branch-selected dependency (`Gamma` / `ElseHandle`).
    Tier2BranchInduced,
    /// Tier 2: data-dependent indexed read targeting committed snapshot `ver_epoch`.
    Tier2VersionedRead {
        /// Immutable collection or element epoch bound by this read.
        ver_epoch: u64,
    },
    /// Tier 2: disjoint-write partition witness (`witness_id`) separating concurrent updates.
    Tier2DisjointWrite {
        /// Identifier of the static disjoint-write partition witness.
        witness_id: u32,
    },
    /// Tier 3: loop/generation lookback lag (`min_lag >= 1`, `max_window >= min_lag`).
    Tier3GenLag {
        /// Minimum strictly positive generation lag (`>= 1`).
        min_lag: u32,
        /// Maximum bounded lookback window (`>= min_lag`).
        max_window: u32,
    },
    /// Tier 3: generalized `d`-D hyperplane wavefront schedule (`n · d_k >= 1`).
    Tier3Hyperplane {
        /// Identifier of the verified hyperplane wavefront schedule.
        schedule_id: u32,
    },
    /// Tier 3: well-founded recursive call unfolding belonging to call-graph SCC `scc_id`.
    Tier3RecCall {
        /// Strongly connected component identifier in the module call graph.
        scc_id: u32,
    },
    /// Tier 3: reactive / DBSP wave delay or nested fix feedback (`min_delay >= 1`).
    Tier3WaveDelay {
        /// Wave scope depth at which progress strictly advances.
        delta_scope: u16,
        /// Minimum strictly positive delay / step increment (`>= 1`).
        min_delay: u32,
    },
}

impl DdgEdgeRank {
    /// Returns the coarse [`DdgTier`] classification for this edge rank.
    #[inline]
    #[must_use]
    pub const fn tier(self) -> DdgTier {
        match self {
            Self::Tier1Static => DdgTier::Tier1Static,
            Self::Tier2BranchInduced
            | Self::Tier2VersionedRead { .. }
            | Self::Tier2DisjointWrite { .. } => DdgTier::Tier2Dynamic,
            Self::Tier3GenLag { .. }
            | Self::Tier3Hyperplane { .. }
            | Self::Tier3RecCall { .. }
            | Self::Tier3WaveDelay { .. } => DdgTier::Tier3HigherOrder,
        }
    }

    /// Returns the canonical binary discriminant tag for this variant.
    #[inline]
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Tier1Static => 0,
            Self::Tier2BranchInduced => 1,
            Self::Tier2VersionedRead { .. } => 2,
            Self::Tier2DisjointWrite { .. } => 3,
            Self::Tier3GenLag { .. } => 4,
            Self::Tier3Hyperplane { .. } => 5,
            Self::Tier3RecCall { .. } => 6,
            Self::Tier3WaveDelay { .. } => 7,
        }
    }
}

/// Optional per-value DDG rank and exact version-binding record stored in
/// [`crate::ZirModule::ddg_ranks`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ValueDdgRank {
    /// Target SSA value carrying this DDG rank annotation.
    pub value: ValueId,
    /// Optional upstream ranked value edge from which this version derives.
    pub source: Option<ValueId>,
    /// Stratification tier and algebraic witness parameters.
    pub edge_rank: DdgEdgeRank,
    /// Lexicographic `(epoch, step)` version rank for exact version binding.
    pub version_rank: VersionRank,
}

impl ValueDdgRank {
    /// Constructs a [`ValueDdgRank`] record.
    #[inline]
    #[must_use]
    pub const fn new(
        value: ValueId,
        source: Option<ValueId>,
        edge_rank: DdgEdgeRank,
        version_rank: VersionRank,
    ) -> Self {
        Self {
            value,
            source,
            edge_rank,
            version_rank,
        }
    }
}
