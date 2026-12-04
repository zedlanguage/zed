//! First-class ZIR streaming pipeline and `Arrangement` metadata (`R5-02a/stream-fuse`).
//!
//! Represents DBSP streaming operators, push-pull 4-tier invertibility metadata
//! (`design/03-03 §3.7`), wave scope depth and ordering tags (`design/03-05 §5.1`),
//! effect/failure-order barriers, verified remap-conservation injectivity witnesses,
//! α-invariant BLAKE3 `ArrangementKey` content addresses, and `O(V + E)` structural
//! validation (`design/03-05 §§5.3–5.6`).

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::Digest;

use crate::remap::{
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirProofGrade, ZirWitnessDetail,
};

pub use crate::stream_ir_codec::{
    STREAM_CODEC_MAGIC, STREAM_CODEC_VERSION, decode_stream_plan, encode_stream_plan,
};
pub use crate::stream_ir_hash::{
    ARRANGEMENT_KEY_HASH_TAG, STREAM_IR_HASH_TAG, compute_arrangement_key,
    compute_stage_alpha_digests, compute_stream_plan_digest,
};
pub use crate::stream_ir_ops::{
    FusedChainStep, FusedTerminalFold, KeyExtractorOp, STREAM_DEFAULT_OVERFLOW_ATOM, StreamFoldOp,
    StreamMapOp, StreamPredOp,
};
pub use crate::stream_ir_validate::validate_stream_plan;

/// Compact zero-based stage index within a [`StreamPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StreamStageId(pub u32);

impl StreamStageId {
    /// Returns this stage identifier as a `usize` slice index.
    #[inline]
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Hierarchical `WaveStamp` nesting depth (`0` = outermost root wave, `k` = `k`
/// nested scopes such as incremental `fix`).
///
/// Arrangements at distinct `WaveScopeDepth`s carry incompatible progress frontiers
/// and must never be merged by CSE.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WaveScopeDepth(pub u16);

/// Canonical stream delivery and arrangement comparator tag (`design/03-05 §5.1`).
///
/// Arrangements with distinct `OrderTag`s impose incompatible key/wave orderings
/// and must never be merged by CSE.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OrderTag {
    /// Total canonical lexicographic wave ordering (`<=lex`).
    Lex,
    /// Intra-wave lexicographic ordering with cross-wave product interleaving.
    Wave,
    /// Arrival-sequence order (`.merge`).
    Arrival,
    /// Explicit custom key/value comparator identified by canonical fingerprint.
    CustomComparator(u64),
}

/// Purity and failure-atom effect classification for push-pull fusion barriers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StreamEffect {
    /// Total deterministic stage with zero failure atoms and zero external port calls.
    Pure,
    /// Deterministic pure stage that may short-circuit with a typed failure atom.
    MayFailPure {
        /// Canonical failure atom tag surfaced on failure (e.g. `#intOverflow`, `#divByZero`).
        failure_tag: u32,
    },
    /// External port or stateful effect barrier; fusion must never cross this stage.
    Impure {
        /// Logical port identifier for effect-ordering provenance.
        port_id: u32,
    },
}

impl StreamEffect {
    /// Returns `true` iff this stage is an impure external port barrier.
    #[inline]
    #[must_use]
    pub const fn is_impure(self) -> bool {
        matches!(self, Self::Impure { .. })
    }

    /// Returns `true` iff this stage may surface a deterministic failure atom.
    #[inline]
    #[must_use]
    pub const fn may_fail(self) -> bool {
        matches!(self, Self::MayFailPure { .. })
    }
}

/// Compositional meet of two push-pull edge invertibility tiers (`design/03-03 §3.7`).
///
/// Weakest tier wins: `Bijective > Injective > FinitelyInvertible > Backlinked`.
#[inline]
#[must_use]
pub const fn invertibility_meet(
    a: ZirEdgeInvertibility,
    b: ZirEdgeInvertibility,
) -> ZirEdgeInvertibility {
    match (a, b) {
        (ZirEdgeInvertibility::Backlinked, _) | (_, ZirEdgeInvertibility::Backlinked) => {
            ZirEdgeInvertibility::Backlinked
        }
        (ZirEdgeInvertibility::FinitelyInvertible, _)
        | (_, ZirEdgeInvertibility::FinitelyInvertible) => ZirEdgeInvertibility::FinitelyInvertible,
        (ZirEdgeInvertibility::Injective, _) | (_, ZirEdgeInvertibility::Injective) => {
            ZirEdgeInvertibility::Injective
        }
        (ZirEdgeInvertibility::Bijective, ZirEdgeInvertibility::Bijective) => {
            ZirEdgeInvertibility::Bijective
        }
    }
}

/// Returns `true` iff `tier` guarantees key uniqueness preservation (`Bijective` or `Injective`).
#[inline]
#[must_use]
pub const fn preserves_key_uniqueness(tier: ZirEdgeInvertibility) -> bool {
    matches!(
        tier,
        ZirEdgeInvertibility::Bijective | ZirEdgeInvertibility::Injective
    )
}

/// Verified remap-conservation injectivity witness summary attached to a streaming
/// `Map` stage (`design/03-05 §5.3`, consuming `zed-zir::remap::ZirInjectivityCert`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StreamInjectivityWitness {
    /// Discharging 10-entry injectivity catalog discriminant.
    pub catalog_entry: ZirCatalogEntry,
    /// Push-pull invertibility tier established by the witness.
    pub invertibility: ZirEdgeInvertibility,
    /// Proof grade backing the injectivity claim.
    pub grade: ZirProofGrade,
    /// `true` iff a `#transactional` store constraint still requires `#collision` checks.
    pub requires_collision_atom: bool,
    /// Non-zero BLAKE3 digest committing the source [`ZirInjectivityCert`].
    pub cert_digest: Digest,
}

impl StreamInjectivityWitness {
    /// Projects a verified [`ZirInjectivityCert`] into a compact [`StreamInjectivityWitness`].
    #[must_use]
    pub fn from_remap_cert(cert: &ZirInjectivityCert) -> Self {
        let grade = match &cert.detail {
            ZirWitnessDetail::VerifiedCall { grade, .. }
            | ZirWitnessDetail::UniqueField { grade, .. } => *grade,
            ZirWitnessDetail::ExhaustiveLiteral { .. } => ZirProofGrade::CheckedExhaustive,
            _ => ZirProofGrade::Proved,
        };
        Self {
            catalog_entry: cert.entry,
            invertibility: cert.invertibility,
            grade,
            requires_collision_atom: cert.requires_collision_atom,
            cert_digest: cert.digest,
        }
    }

    /// Returns `true` iff this witness soundly justifies static `distinct` elision:
    /// proof-grade (`Axiom | CheckedExhaustive | Proved`), key-unique (`Bijective | Injective`),
    /// collision-free (`!requires_collision_atom`), and bound to a non-zero certificate digest.
    #[inline]
    #[must_use]
    pub fn is_sound_for_distinct_elision(&self) -> bool {
        preserves_key_uniqueness(self.invertibility)
            && self.grade.is_proof_grade()
            && !self.requires_collision_atom
            && self.cert_digest != Digest::ZERO
    }
}

/// Canonical α-invariant BLAKE3 content address of an indexed `Arrangement`.
///
/// Two `Arrangement` stages share the exact same `ArrangementKey` iff their enclosing
/// region, `WaveScopeDepth`, `OrderTag`, [`KeyExtractorOp`], and upstream dataflow
/// subgraph are α-equivalent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ArrangementKey(pub Digest);

/// First-class ZIR streaming pipeline stage kind (`design/03-05 §§5.3–5.6`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StreamStageKind {
    /// External or input wave stream source.
    Source {
        /// Logical source identifier.
        source_id: u32,
        /// `true` iff every emitted wave batch is already guaranteed distinct (weights in `{0, 1}`).
        initially_distinct: bool,
    },
    /// Per-entry stream transformation with 4-tier invertibility and optional injectivity witness.
    Map {
        /// Upstream input stage.
        input: StreamStageId,
        /// Map transformation operator.
        op: StreamMapOp,
        /// Push-pull edge invertibility tier.
        invertibility: ZirEdgeInvertibility,
        /// Optional verified remap-conservation injectivity witness.
        witness: Option<StreamInjectivityWitness>,
    },
    /// Per-entry predicate filter preserving key uniqueness.
    Where {
        /// Upstream input stage.
        input: StreamStageId,
        /// Filter predicate.
        pred: StreamPredOp,
    },
    /// One-to-many stream expansion (not guaranteed distinct).
    FlatMap {
        /// Upstream input stage.
        input: StreamStageId,
        /// Optional static per-element fanout bound (`Some(b)` => `FinitelyInvertible`).
        fanout_bound: Option<u32>,
        /// Per-element map applied before fanout replication.
        op: StreamMapOp,
    },
    /// DBSP single-arrangement `diff_distinct` clamping positive weights to `+1`.
    Distinct {
        /// Upstream input stage.
        input: StreamStageId,
    },
    /// Bounded `z^{-depth}` temporal delay (`depth >= 1`).
    Delay {
        /// Upstream input stage.
        input: StreamStageId,
        /// Lookback depth (`>= 1`).
        depth: u32,
    },
    /// DBSP temporal integration `I(Δs)`.
    Integrate {
        /// Upstream input stage.
        input: StreamStageId,
    },
    /// DBSP temporal differentiation `D(s)`.
    Differentiate {
        /// Upstream input stage.
        input: StreamStageId,
    },
    /// First-class shared indexed Z-set `Arrangement` node deduplicated by CSE.
    Arrangement {
        /// Upstream stream indexed by this arrangement.
        input: StreamStageId,
        /// Key projection operator.
        key_extractor: KeyExtractorOp,
        /// Ordering / comparator tag (must match enclosing stage).
        order: OrderTag,
        /// Hierarchical wave scope depth (must match enclosing stage).
        scope: WaveScopeDepth,
    },
    /// Indexed or one-sided unindexed equijoin (`left ⋈ right`).
    StreamJoin {
        /// Left input stream or arrangement.
        left: StreamStageId,
        /// Right input stream or arrangement.
        right: StreamStageId,
        /// `true` when lowered to one-sided probe (ephemeral `left` probes indexed `right`).
        one_sided_left_ephemeral: bool,
    },
    /// Indexed or one-sided unindexed semijoin (`left ⋉ right`).
    StreamSemijoin {
        /// Left input stream or arrangement.
        left: StreamStageId,
        /// Right input stream or arrangement.
        right: StreamStageId,
        /// `true` when lowered to one-sided probe (ephemeral `left` probes indexed `right`).
        one_sided_left_ephemeral: bool,
    },
    /// Event-time tumbling window with watermark closure (`width >= 1`, `allowed_lateness >= 0`).
    TumblingWindow {
        /// Upstream event stream.
        input: StreamStageId,
        /// Strictly positive window width (`>= 1`).
        width: i64,
        /// Non-negative allowed lateness (`>= 0`).
        allowed_lateness: i64,
    },
    /// Terminal scalar reduction over a stream batch.
    Fold {
        /// Upstream stream stage.
        input: StreamStageId,
        /// Fold reduction operator.
        op: StreamFoldOp,
    },
    /// Hybrid push-pull fused `map`/`where` chain with optional zero-alloc terminal fold.
    FusedPushPull {
        /// Upstream stream stage feeding the fused chain.
        input: StreamStageId,
        /// Strictly ordered fused `Map`/`Where` steps (`>= 1`, zero `Impure`, `<= 1` `MayFailPure`).
        steps: Vec<FusedChainStep>,
        /// Optional fused terminal fold eliminating all intermediate batch allocations.
        terminal_fold: Option<FusedTerminalFold>,
    },
    /// Enters a nested wave / incremental `fix` scope (`scope_out = scope_in + 1`).
    EnterScope {
        /// Upstream outer-scope stream stage.
        input: StreamStageId,
        /// Logical inner scope identifier.
        inner_scope: u16,
    },
    /// Exits the innermost nested wave scope (`scope_out = scope_in - 1`).
    LeaveScope {
        /// Upstream inner-scope stream stage.
        input: StreamStageId,
    },
    /// Nested incremental `fix` feedback back-edge advancing the inner fix coordinate (`step_inc >= 1`).
    NestedFixFeedback {
        /// Upstream stage feeding back into the next inner fix step.
        input: StreamStageId,
        /// Strictly positive inner fix-step increment (`>= 1`).
        step_inc: u32,
    },
}

/// One node in a topologically ordered [`StreamPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamStage {
    /// Dense zero-based topological identifier (`id.index() == position in plan.stages`).
    pub id: StreamStageId,
    /// Enclosing ZIR region identifier (CSE never crosses regions).
    pub region_id: u32,
    /// Hierarchical wave scope nesting depth.
    pub scope: WaveScopeDepth,
    /// Canonical delivery / comparator order tag.
    pub order: OrderTag,
    /// Purity and failure-atom effect classification.
    pub effect: StreamEffect,
    /// Concrete streaming operator payload.
    pub kind: StreamStageKind,
}

/// Topologically ordered, α-content-addressable ZIR streaming dataflow plan.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StreamPlan {
    /// Acyclic stages ordered so every input satisfies `input.0 < stage.id.0`.
    pub stages: Vec<StreamStage>,
    /// Observable plan output stage identifiers.
    pub outputs: Vec<StreamStageId>,
}

/// Structural validation errors for [`StreamPlan`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum StreamIrError {
    /// Stage identifier does not match its dense topological vector position.
    #[error("stage id mismatch at index {index}: found StreamStageId({found})")]
    StageIdMismatch {
        /// Position in `plan.stages`.
        index: usize,
        /// Recorded `stage.id.0`.
        found: u32,
    },
    /// Stage references an out-of-bounds or non-topological (`>= self`) input stage.
    #[error("stage {stage} references invalid input {input}")]
    InvalidStageInput {
        /// Consumer stage id.
        stage: u32,
        /// Referenced input stage id.
        input: u32,
    },
    /// Plan output references an out-of-bounds stage identifier.
    #[error("plan output references out-of-bounds stage {stage}")]
    InvalidOutput {
        /// Referenced output stage id.
        stage: u32,
    },
    /// Stage configuration violates an operator invariant (e.g. `depth == 0`, `width <= 0`).
    #[error("invalid stage {stage} configuration: {reason}")]
    InvalidStageConfig {
        /// Offending stage id.
        stage: u32,
        /// Static invariant failure description.
        reason: &'static str,
    },
    /// Directed cycle in the stream plan violates strict `Δ(C) > 0` delay positivity.
    #[error("stream plan contains a zero-delay directed cycle through stage {stage}")]
    ZeroDelayCycle {
        /// Representative stage participating in the forbidden zero-delay cycle.
        stage: u32,
    },
}

/// Returns up to two upstream input [`StreamStageId`]s of `kind` in deterministic order.
#[must_use]
pub const fn stage_inputs(kind: &StreamStageKind) -> [Option<StreamStageId>; 2] {
    match *kind {
        StreamStageKind::Source { .. } => [None, None],
        StreamStageKind::Map { input, .. }
        | StreamStageKind::Where { input, .. }
        | StreamStageKind::FlatMap { input, .. }
        | StreamStageKind::Distinct { input }
        | StreamStageKind::Delay { input, .. }
        | StreamStageKind::Integrate { input }
        | StreamStageKind::Differentiate { input }
        | StreamStageKind::Arrangement { input, .. }
        | StreamStageKind::TumblingWindow { input, .. }
        | StreamStageKind::Fold { input, .. }
        | StreamStageKind::FusedPushPull { input, .. }
        | StreamStageKind::EnterScope { input, .. }
        | StreamStageKind::LeaveScope { input }
        | StreamStageKind::NestedFixFeedback { input, .. } => [Some(input), None],
        StreamStageKind::StreamJoin { left, right, .. }
        | StreamStageKind::StreamSemijoin { left, right, .. } => [Some(left), Some(right)],
    }
}

/// Rewrites every upstream input reference inside `kind` via dense table `remap`.
pub fn remap_stage_inputs(kind: &mut StreamStageKind, remap: &[StreamStageId]) {
    let map_id = |id: &mut StreamStageId| {
        if let Some(&mapped) = remap.get(id.index()) {
            *id = mapped;
        }
    };
    match kind {
        StreamStageKind::Source { .. } => {}
        StreamStageKind::Map { input, .. }
        | StreamStageKind::Where { input, .. }
        | StreamStageKind::FlatMap { input, .. }
        | StreamStageKind::Distinct { input }
        | StreamStageKind::Delay { input, .. }
        | StreamStageKind::Integrate { input }
        | StreamStageKind::Differentiate { input }
        | StreamStageKind::Arrangement { input, .. }
        | StreamStageKind::TumblingWindow { input, .. }
        | StreamStageKind::Fold { input, .. }
        | StreamStageKind::FusedPushPull { input, .. }
        | StreamStageKind::EnterScope { input, .. }
        | StreamStageKind::LeaveScope { input }
        | StreamStageKind::NestedFixFeedback { input, .. } => map_id(input),
        StreamStageKind::StreamJoin { left, right, .. }
        | StreamStageKind::StreamSemijoin { left, right, .. } => {
            map_id(left);
            map_id(right);
        }
    }
}

/// Computes exact consumer reference counts (stage inputs + plan outputs) in `O(V + E)`.
#[must_use]
pub fn stage_use_counts(plan: &StreamPlan) -> Vec<u32> {
    let mut counts = vec![0u32; plan.stages.len()];
    for stage in &plan.stages {
        for inp in stage_inputs(&stage.kind).into_iter().flatten() {
            if let Some(slot) = counts.get_mut(inp.index()) {
                *slot = slot.saturating_add(1);
            }
        }
    }
    for out in &plan.outputs {
        if let Some(slot) = counts.get_mut(out.index()) {
            *slot = slot.saturating_add(1);
        }
    }
    counts
}
