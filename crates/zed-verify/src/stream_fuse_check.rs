//! Independent tiny-TCB certificate verifier for DBSP push-pull stream fusion,
//! shared indexed `Arrangement` CSE, one-sided unindexed `StreamJoin`/`StreamSemijoin`,
//! and remap-conservation static `distinct` elision (`R5-02a/stream-fuse`,
//! `design/03-05 §§5.3–5.6`, `design/03-03 §3.7`).
//!
//! Strictly Layer 0/1 isolated: depends ONLY on `zed-hash`, `zed-zir`, and
//! `thiserror` — never on `zed-opt`, `zed-check`, `zed-domains`, `zed-stage`,
//! or `zed-codegen`.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::Digest;
use zed_zir::{
    ArrangementKey, OrderTag, StreamInjectivityWitness, StreamIrError, StreamStageId,
    WaveScopeDepth,
};

use crate::Grade;

#[path = "stream_fuse_check_codec.rs"]
mod codec;
#[path = "stream_fuse_check_fuse.rs"]
mod fuse_replay;
#[path = "stream_fuse_check_push_pull.rs"]
mod push_pull_replay;
#[path = "stream_fuse_check_replay.rs"]
mod replay;

pub use self::codec::{
    KIND_STREAM_FUSE_CERT, MAX_FUSED_CHAIN_STEPS, MAX_STREAM_FUSE_STEPS, STREAM_FUSE_CERT_HASH_TAG,
    STREAM_FUSE_STEP_HASH_TAG, compute_stream_fuse_cert_digest, compute_stream_fuse_step_digest,
    decode_stream_fuse_cert, encode_stream_fuse_cert,
};
pub use self::replay::verify_stream_fuse_cert;

/// Typed optimization step witness recorded inside a [`StreamFuseCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StreamFuseStepKind {
    /// Phase 1: Shared indexed `Arrangement` CSE deduplicating `duplicate_stage`
    /// onto `canonical_stage` with matching α-invariant [`ArrangementKey`],
    /// region, [`WaveScopeDepth`], and [`OrderTag`].
    ShareArrangement {
        /// Redundant `Arrangement` stage eliminated in favor of `canonical_stage`.
        duplicate_stage: StreamStageId,
        /// Earlier canonical `Arrangement` stage reused by all consumers.
        canonical_stage: StreamStageId,
        /// Expected α-invariant BLAKE3 arrangement key.
        arrangement_key: ArrangementKey,
        /// Enclosing ZIR region id (must match both arrangements).
        region_id: u32,
        /// Hierarchical wave nesting depth (must match both arrangements).
        scope: WaveScopeDepth,
        /// Ordering/comparator tag (must match both arrangements).
        order: OrderTag,
    },
    /// Phase 2: One-sided unindexed `StreamJoin` or `StreamSemijoin` probing an
    /// indexed right-hand `Arrangement` directly from an ephemeral left stream.
    OneSidedJoin {
        /// Target `StreamJoin` or `StreamSemijoin` stage in the Phase-2 plan.
        join_stage: StreamStageId,
        /// `true` for `StreamSemijoin`, `false` for `StreamJoin`.
        is_semijoin: bool,
        /// Ephemeral single-use left input stream probing `indexed_arrangement`.
        ephemeral_stream: StreamStageId,
        /// Persistent right-hand `Arrangement` stage probed by `ephemeral_stream`.
        indexed_arrangement: StreamStageId,
        /// Optional redundant single-use `IdentityKey` left `Arrangement` bypassed.
        eliminated_arrangement: Option<StreamStageId>,
    },
    /// Phase 3: Static `Distinct` elision justified by upstream distinctness and
    /// verified remap-conservation injectivity witnesses.
    ElideDistinct {
        /// Redundant `Distinct` stage eliminated in the Phase-3 plan.
        distinct_stage: StreamStageId,
        /// Direct upstream stage whose output is already guaranteed distinct.
        upstream_stage: StreamStageId,
        /// Optional `Map` stage supplying the verified injectivity witness.
        witness_stage: Option<StreamStageId>,
        /// Optional verified [`StreamInjectivityWitness`] copied from `witness_stage`.
        witness: Option<StreamInjectivityWitness>,
    },
    /// Phase 4: Hybrid push-pull fusion collapsing a linear single-use `Map`/`Where`
    /// chain (and optional terminal `Fold`) into one [`zed_zir::StreamStageKind::FusedPushPull`].
    PushPullFuse {
        /// Strictly ascending chain of fused stages (`len >= 2`) in the Phase-4 plan.
        stage_ids: Vec<StreamStageId>,
        /// `true` iff the final stage in `stage_ids` is a terminal `Fold`.
        has_terminal_fold: bool,
    },
}

impl StreamFuseStepKind {
    /// Returns the monotonic replay phase ordinal (`0..=3`) for this step kind.
    #[inline]
    #[must_use]
    pub const fn phase_order(&self) -> u8 {
        match self {
            Self::ShareArrangement { .. } => 0,
            Self::OneSidedJoin { .. } => 1,
            Self::ElideDistinct { .. } => 2,
            Self::PushPullFuse { .. } => 3,
        }
    }
}

/// One cryptographically chained step inside a [`StreamFuseCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamFuseStep {
    /// Typed transformation witness.
    pub kind: StreamFuseStepKind,
    /// Running step-chain digest immediately before this step.
    pub before_chain_digest: Digest,
    /// Running step-chain digest committing `(before_chain_digest, kind)`.
    pub after_chain_digest: Digest,
}

/// Self-contained content-addressed certificate backing `R5-02a/stream-fuse`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamFuseCert {
    /// BLAKE3 digest of the unoptimized input [`zed_zir::StreamPlan`].
    pub before_digest: Digest,
    /// BLAKE3 digest of the optimized output [`zed_zir::StreamPlan`].
    pub after_digest: Digest,
    /// Final digest of the rolling step transcript chain (`before_digest` when empty).
    pub final_chain_digest: Digest,
    /// Ordered transformation steps grouped monotonically by phase (`0..=3`).
    pub steps: Vec<StreamFuseStep>,
    /// BLAKE3 digest committing `(before_digest, after_digest, final_chain_digest, steps)`.
    pub cert_digest: Digest,
}

/// Summary report returned when [`verify_stream_fuse_cert`] succeeds with [`Grade::Proved`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamFuseAuditReport {
    /// Independently established verification grade (`Grade::Proved`).
    pub grade: Grade,
    /// Number of duplicate `Arrangement` nodes safely merged by CSE.
    pub arrangements_shared: usize,
    /// Number of `StreamJoin`/`StreamSemijoin` nodes lowered to one-sided probes.
    pub one_sided_joins: usize,
    /// Number of `Distinct` stages elided via verified injectivity conservation.
    pub distincts_elided: usize,
    /// Number of push-pull `map`/`where`/`fold` chains fused without intermediate batches.
    pub chains_fused: usize,
}

/// Independent verification rejection errors for [`StreamFuseCert`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum StreamFuseCheckError {
    /// Input or output [`zed_zir::StreamPlan`] failed structural validation.
    #[error("invalid stream plan: {0}")]
    InvalidPlan(#[from] StreamIrError),
    /// Certificate `cert_digest` does not match its canonical body.
    #[error("stream fusion certificate digest mismatch")]
    CertDigestMismatch,
    /// Certificate `before_digest` does not match the supplied input plan.
    #[error("stream fusion before-plan digest mismatch")]
    BeforeDigestMismatch,
    /// Certificate `after_digest` does not match the supplied output plan.
    #[error("stream fusion after-plan digest mismatch")]
    AfterDigestMismatch,
    /// Rolling step-chain digest broke at `step`.
    #[error("broken stream fusion step chain at index {step}")]
    BrokenStepChain {
        /// Zero-based offending step index.
        step: usize,
    },
    /// Step `step` appeared out of monotonic phase order (`CSE -> OneSided -> Distinct -> Fuse`).
    #[error("stream fusion step {step} violates monotonic phase ordering")]
    OutOfOrderPhase {
        /// Zero-based offending step index.
        step: usize,
    },
    /// Step `step` proposed an unsound `Arrangement` CSE merge.
    #[error("invalid arrangement CSE share at step {step}: {reason}")]
    InvalidArrangementShare {
        /// Zero-based offending step index.
        step: usize,
        /// Static rejection reason.
        reason: &'static str,
    },
    /// Step `step` proposed an unsound one-sided join lowering.
    #[error("invalid one-sided stream join at step {step}: {reason}")]
    InvalidOneSidedJoin {
        /// Zero-based offending step index.
        step: usize,
        /// Static rejection reason.
        reason: &'static str,
    },
    /// Step `step` proposed an unsound `Distinct` elision.
    #[error("invalid distinct elision at step {step}: {reason}")]
    InvalidDistinctElision {
        /// Zero-based offending step index.
        step: usize,
        /// Static rejection reason.
        reason: &'static str,
    },
    /// Step `step` proposed an unsound push-pull fusion (e.g. impure or dual `MayFailPure`).
    #[error("invalid push-pull fusion at step {step}: {reason}")]
    InvalidPushPullFuse {
        /// Zero-based offending step index.
        step: usize,
        /// Static rejection reason.
        reason: &'static str,
    },
    /// Independently replayed plan digest does not match `after` / `cert.after_digest`.
    #[error("independently replayed stream plan digest does not match certified after plan")]
    ReplayDigestMismatch,
}

#[cfg(test)]
mod tests {
    use zed_hash::Digest;
    use zed_zir::{
        FusedChainStep as CStep, FusedTerminalFold, OrderTag, StreamEffect, StreamFoldOp,
        StreamMapOp, StreamPlan, StreamPredOp, StreamStage, StreamStageId as Id,
        StreamStageKind as Kind, WaveScopeDepth, compute_stream_plan_digest,
    };

    use crate::stream_fuse_check::{
        StreamFuseCert, StreamFuseCheckError, StreamFuseStep, StreamFuseStepKind,
        compute_stream_fuse_cert_digest, compute_stream_fuse_step_digest, verify_stream_fuse_cert,
    };

    const PURE: StreamEffect = StreamEffect::Pure;

    fn st(id: u32, kind: Kind) -> StreamStage {
        let (id, scope, order) = (Id(id), WaveScopeDepth(0), OrderTag::Lex);
        StreamStage {
            id,
            region_id: 0,
            scope,
            order,
            effect: PURE,
            kind,
        }
    }

    fn reject(stages: Vec<StreamStage>, out: u32, ids: &[u32], has_terminal_fold: bool) {
        let p = StreamPlan {
            stages,
            outputs: vec![Id(out)],
        };
        let d = compute_stream_plan_digest(&p);
        let stage_ids = ids.iter().copied().map(Id).collect();
        let kind = StreamFuseStepKind::PushPullFuse {
            stage_ids,
            has_terminal_fold,
        };
        let after = compute_stream_fuse_step_digest(d, &kind);
        let step = StreamFuseStep {
            kind,
            before_chain_digest: d,
            after_chain_digest: after,
        };
        let mut c = StreamFuseCert {
            before_digest: d,
            after_digest: d,
            final_chain_digest: after,
            steps: vec![step],
            cert_digest: Digest::ZERO,
        };
        c.cert_digest = compute_stream_fuse_cert_digest(&c);
        let res = verify_stream_fuse_cert(&p, &p, &c);
        assert!(matches!(
            res,
            Err(StreamFuseCheckError::InvalidPushPullFuse { .. })
        ));
    }

    #[test]
    fn push_pull_verifier_rejects_malformed_fused_subchains() {
        let src = st(
            0,
            Kind::Source {
                source_id: 0,
                initially_distinct: false,
            },
        );
        let wh_st = |id, inp| {
            st(
                id,
                Kind::Where {
                    input: Id(inp),
                    pred: StreamPredOp::AlwaysTrue,
                },
            )
        };
        let wh = CStep::Where {
            pred: StreamPredOp::AlwaysTrue,
            effect: PURE,
        };
        let km = CStep::Map {
            op: StreamMapOp::KeyMod { modulus: 2 },
            effect: PURE,
        };
        let tf = Some(FusedTerminalFold {
            op: StreamFoldOp::CountWeighted,
            effect: PURE,
        });
        let fs = |id, inp, steps, terminal_fold| {
            st(
                id,
                Kind::FusedPushPull {
                    input: Id(inp),
                    steps,
                    terminal_fold,
                },
            )
        };

        reject(
            vec![src.clone(), wh_st(1, 0), fs(2, 1, vec![wh], tf)],
            2,
            &[1, 2],
            false,
        );
        reject(
            vec![src.clone(), wh_st(1, 0), fs(2, 1, vec![km], tf)],
            2,
            &[1, 2],
            true,
        );
        reject(
            vec![src, wh_st(1, 0), fs(2, 1, vec![wh], tf), wh_st(3, 2)],
            3,
            &[1, 2, 3],
            false,
        );
    }
}
