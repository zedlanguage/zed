//! Incremental dependency-cone invalidation, glitch-free rank-ordered wave
//! propagation, Adapton/BSalaC early cutoff, `TraceOrderCert` version-rank
//! enforcement, and deterministic wave-boundary replay (`R5-02b/dirty-cone`,
//! `design/05-05 §5.1`–`§5.2`, `design/03-05 §5.4`–`§5.6`).

#![forbid(unsafe_code)]

mod engine;
mod evict;
mod graph;
mod replay;
mod selective;
mod stage;

use thiserror::Error;
use zed_hash::Digest;
use zed_rt::{FactAddr, MemoError};
use zed_verify::{Grade, TraceOrderError, check_version_rank_order};
use zed_zir::{ValueId, VersionRank};

pub use self::engine::DirtyConeEngine;
pub use self::graph::DirtyConeGraph;
pub use self::replay::{
    DirtyConeEvictionRecord, DirtyConeReplayLog, DirtyConeWaveRecord, ReplayVerifyReport,
};

/// Dense zero-based node handle inside a [`DirtyConeGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ConeNodeId(pub u32);

impl ConeNodeId {
    /// Converts this node identifier into a slice index.
    #[inline]
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Evaluation barrier classification of a node in a [`DirtyConeGraph`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum NodeMode {
    /// Standard pure/monotone operator scheduled immediately once dirty predecessors settle.
    #[default]
    Monotone,
    /// Non-monotone CALM barrier (`design/05-05 §5.2`) firing strictly once all upstream
    /// wave deltas at lower [`VersionRank`] have settled.
    CalmBarrier,
}

/// Static specification of one node in a [`DirtyConeGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ConeNodeSpec {
    /// Dense unique node identifier (`0..node_count`).
    pub id: ConeNodeId,
    /// Stable content-addressed [`FactAddr`] key inside the backing [`zed_rt::MemoArena`].
    pub fact_addr: FactAddr,
    /// Well-founded lexicographic [`VersionRank`] strictly increasing along all edges.
    pub rank: VersionRank,
    /// Monotone vs. CALM barrier scheduling mode.
    pub mode: NodeMode,
    /// Optional bound ZIR [`ValueId`] cross-checked against `TraceOrderCert`.
    pub zir_value: Option<ValueId>,
}

/// Directed data dependency edge `src -> dst` in a [`DirtyConeGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ConeEdgeSpec {
    /// Upstream producer node.
    pub src: ConeNodeId,
    /// Downstream consumer node.
    pub dst: ConeNodeId,
}

/// Deterministic report produced by one wave commit in [`DirtyConeEngine`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WaveReport {
    /// Monotonic wave timestamp committed.
    pub epoch: u64,
    /// Number of unique nodes entering the active dirty cone during this wave.
    pub dirty_cone_size: usize,
    /// Derived nodes evaluated in exact ascending `(VersionRank, ConeNodeId)` order.
    pub evaluated_nodes: Vec<ConeNodeId>,
    /// Input or derived nodes whose recomputation matched prior value (`CutoffResult::Unchanged`).
    pub cutoff_nodes: Vec<ConeNodeId>,
    /// CALM barrier nodes that fired during this wave after all upstream predecessors settled.
    pub calm_barriers_fired: Vec<ConeNodeId>,
    /// Canonical BLAKE3 digests of input deltas committed in this wave (sorted by node ID).
    pub input_digests: Vec<(ConeNodeId, FactAddr)>,
    /// Canonical BLAKE3 digests of output sink nodes whose values changed in this wave.
    pub output_digests: Vec<(ConeNodeId, FactAddr)>,
}

/// Cumulative deterministic statistics for a [`DirtyConeEngine`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DirtyConeStats {
    /// Total static nodes in the dependency graph.
    pub node_count: usize,
    /// Total static dependency edges in the graph.
    pub edge_count: usize,
    /// Total wave commits completed.
    pub wave_count: u64,
    /// Cumulative derived node evaluations performed across all waves.
    pub total_evaluated: u64,
    /// Cumulative early-cutoff short-circuits (`CutoffResult::Unchanged`).
    pub total_cutoffs: u64,
    /// Cumulative CALM barrier fires across all waves.
    pub total_calm_barriers: u64,
    /// Most recent committed wave epoch (`None` before the first wave).
    pub last_epoch: Option<u64>,
    /// Proof grade of an attached `TraceOrderCert`, if certified.
    pub certified_grade: Option<Grade>,
    /// Canonical BLAKE3 digest of an attached `TraceOrderCert`, if certified.
    pub cert_digest: Option<Digest>,
}

/// Fail-closed errors returned by [`DirtyConeGraph`], [`DirtyConeEngine`], and
/// [`DirtyConeReplayLog`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DirtyConeError {
    /// Two node specifications declared the same [`ConeNodeId`].
    #[error("duplicate dirty-cone node id {}", id.0)]
    DuplicateNode {
        /// Duplicated node handle.
        id: ConeNodeId,
    },
    /// Node handle fell outside the dense `0..node_count` domain.
    #[error("dirty-cone node id {} out of range (node count {node_count})", id.0)]
    OutOfBoundsNode {
        /// Out-of-bounds node handle.
        id: ConeNodeId,
        /// Total number of declared nodes.
        node_count: usize,
    },
    /// Two nodes declared the same backing [`FactAddr`] cache key.
    #[error("duplicate FactAddr key between dirty-cone nodes {} and {}", first.0, second.0)]
    DuplicateFactAddr {
        /// First node holding this address.
        first: ConeNodeId,
        /// Second conflicting node.
        second: ConeNodeId,
    },
    /// Directed edge referenced the same node as both source and destination.
    #[error("dirty-cone self-edge on node {}", id.0)]
    SelfEdge {
        /// Self-referencing node handle.
        id: ConeNodeId,
    },
    /// Duplicate directed edge `(src -> dst)`.
    #[error("duplicate dirty-cone edge {} -> {}", src.0, dst.0)]
    DuplicateEdge {
        /// Source node.
        src: ConeNodeId,
        /// Destination node.
        dst: ConeNodeId,
    },
    /// Edge violated strict lexicographic `VersionRank` precedence (forbids cycles & backward ranks).
    #[error(
        "dirty-cone edge {} ({src_rank:?}) -> {} ({dst_rank:?}) violates strict VersionRank order",
        src.0,
        dst.0
    )]
    RankViolation {
        /// Source node.
        src: ConeNodeId,
        /// Source rank.
        src_rank: VersionRank,
        /// Destination node.
        dst: ConeNodeId,
        /// Destination rank.
        dst_rank: VersionRank,
    },
    /// Wave timestamp did not strictly advance beyond the prior committed epoch.
    #[error("non-monotonic wave epoch {given_epoch} <= last committed epoch {last_epoch}")]
    NonMonotonicEpoch {
        /// Last committed wave epoch.
        last_epoch: u64,
        /// Rejected wave epoch.
        given_epoch: u64,
    },
    /// Input delta targeted a derived node (`in_degree > 0`) instead of a graph input.
    #[error("wave delta targeted derived node {} (in_degree > 0)", id.0)]
    DeltaTargetsDerivedNode {
        /// Offending derived node handle.
        id: ConeNodeId,
    },
    /// Two deltas in the same wave targeted the same input node.
    #[error("duplicate wave delta for input node {}", id.0)]
    DuplicateDelta {
        /// Duplicated input node handle.
        id: ConeNodeId,
    },
    /// Evaluating a derived node required an uninitialized upstream predecessor value.
    #[error("missing cached value for upstream predecessor node {}", id.0)]
    MissingInputValue {
        /// Uninitialized predecessor node handle.
        id: ConeNodeId,
    },
    /// Independent `TraceOrderCert` verification failed.
    #[error("TraceOrderCert verification failed: {0}")]
    TraceOrder(#[from] TraceOrderError),
    /// Bound ZIR value was absent from `module.ddg_ranks` or disagreed with node's `VersionRank`.
    #[error(
        "dirty-cone node {} ZIR rank mismatch: expected {expected:?}, found {found:?}",
        id.0
    )]
    CertRankMismatch {
        /// Offending node handle.
        id: ConeNodeId,
        /// Rank declared on the graph node.
        expected: VersionRank,
        /// Rank observed in `module.ddg_ranks` (`None` if missing).
        found: Option<VersionRank>,
    },
    /// Backing [`zed_rt::MemoArena`] operation failed (OOM budget, closure, or cross-heap mismatch).
    #[error("memo arena error: {0}")]
    Memo(#[from] MemoError),
    /// Caller-supplied pure node evaluator reported an error.
    #[error("node {} evaluation failed: {detail}", id.0)]
    EvalFailed {
        /// Failing node handle.
        id: ConeNodeId,
        /// Failure detail.
        detail: String,
    },
    /// Deterministic wave replay diverged or failed tamper detection.
    #[error("dirty-cone replay divergence at wave {wave_index} (epoch {epoch}): {detail}")]
    ReplayDivergence {
        /// Zero-based wave index.
        wave_index: usize,
        /// Wave epoch.
        epoch: u64,
        /// Divergence detail.
        detail: String,
    },
}

/// `O(1)` zero-allocation lexicographic [`VersionRank`] strict precedence check
/// delegating directly to [`zed_verify::check_version_rank_order`].
#[inline]
#[must_use]
pub const fn check_edge_version_rank(src: VersionRank, dst: VersionRank) -> bool {
    check_version_rank_order(src, dst)
}

/// Zero-allocation `O(|E|)` check verifying every edge in `edges` obeys strict
/// lexicographic [`VersionRank`] precedence against dense `nodes` (`nodes[i].id == ConeNodeId(i)`).
#[must_use]
pub fn check_all_ranks_consistent(nodes: &[ConeNodeSpec], edges: &[ConeEdgeSpec]) -> bool {
    for edge in edges {
        let Some(src) = nodes.get(edge.src.index()) else {
            return false;
        };
        let Some(dst) = nodes.get(edge.dst.index()) else {
            return false;
        };
        if !check_edge_version_rank(src.rank, dst.rank) {
            return false;
        }
    }
    true
}
