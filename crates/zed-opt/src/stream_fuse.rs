//! `O(V + E)` DBSP push-pull stream fusion, shared indexed `Arrangement` CSE,
//! one-sided unindexed `StreamJoin`/`StreamSemijoin`, and remap-conservation
//! static `distinct` elision (`R5-02a/stream-fuse`, `design/03-05 §§5.3–5.6`).
//!
//! Emits a canonical [`StreamFuseCert`] (`KIND_STREAM_FUSE_CERT = 5`) verified
//! independently by `zed-verify::verify_stream_fuse_cert`.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_verify::{StreamFuseCert, StreamFuseCheckError, verify_stream_fuse_cert};
use zed_zir::{StreamIrError, StreamPlan, compute_stream_plan_digest, validate_stream_plan};

#[path = "stream_fuse_cert.rs"]
mod cert;
#[path = "stream_fuse_cse.rs"]
mod cse;
#[path = "stream_fuse_eval.rs"]
mod eval;
#[path = "stream_fuse_eval_ops.rs"]
mod eval_ops;
#[path = "stream_fuse_lower.rs"]
mod lower;
#[path = "stream_fuse_push_pull.rs"]
mod push_pull;
#[path = "stream_fuse_shortcircuit.rs"]
mod shortcircuit;

pub use self::cse::RegionArrangementIndex;
pub use self::eval::{
    DEFAULT_OVERFLOW_ATOM, StreamEvalError, StreamEvalOutcome, StreamEvalStats, StreamParityReport,
    StreamPlanExecutor, StreamRow, StreamValue, canonicalize_rows,
    eval_fused_push_pull_fold_zero_alloc, verify_stream_fuse_parity,
};
pub use self::shortcircuit::{
    FusedPipelineStep, FusedShortCircuitOutcome, FusedShortCircuitStats, FusedShortCircuitTerminal,
    eval_fused_pipeline_zero_alloc,
};

use self::cert::StreamFuseCertBuilder;
use self::cse::run_arrangement_cse;
use self::lower::{run_distinct_elision, run_one_sided_join_lowering};
use self::push_pull::run_push_pull_fusion;

/// Pass toggles controlling [`optimize_stream_plan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamFuseConfig {
    /// Phase 1: deduplicate α-equivalent indexed `Arrangement` stages in `O(V + E)`.
    pub enable_arrangement_cse: bool,
    /// Phase 2: lower ephemeral-left joins/semijoins against indexed `Arrangement`s.
    pub enable_one_sided_join: bool,
    /// Phase 3: elide `Distinct` stages provably preserved by remap-conservation witnesses.
    pub enable_distinct_elision: bool,
    /// Phase 4: fuse push-pull `map`/`where`/`fold` chains without intermediate batches.
    pub enable_push_pull_fuse: bool,
    /// Run `zed-verify::verify_stream_fuse_cert` immediately before returning.
    pub self_verify_cert: bool,
}

impl Default for StreamFuseConfig {
    #[inline]
    fn default() -> Self {
        Self::all()
    }
}

impl StreamFuseConfig {
    /// Returns the default configuration with all four passes and self-verification enabled.
    #[inline]
    #[must_use]
    pub const fn all() -> Self {
        Self {
            enable_arrangement_cse: true,
            enable_one_sided_join: true,
            enable_distinct_elision: true,
            enable_push_pull_fuse: true,
            self_verify_cert: true,
        }
    }
}

/// Rewrite counters reported by [`optimize_stream_plan`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StreamFuseStats {
    /// Duplicate indexed `Arrangement` stages merged onto a canonical arrangement.
    pub arrangements_shared: usize,
    /// `StreamJoin`/`StreamSemijoin` stages lowered to one-sided unindexed probes.
    pub one_sided_joins_lowered: usize,
    /// Redundant `Distinct` stages elided statically via verified injectivity witnesses.
    pub distincts_elided: usize,
    /// Push-pull chains collapsed into [`zed_zir::StreamStageKind::FusedPushPull`].
    pub chains_fused: usize,
    /// Total intermediate stages eliminated across all four phases.
    pub stages_eliminated: usize,
}

/// Errors returned by [`optimize_stream_plan`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum StreamFuseError {
    /// Input [`StreamPlan`] failed structural validation.
    #[error("invalid input stream plan: {0}")]
    InvalidPlan(#[from] StreamIrError),
    /// Emitted [`StreamFuseCert`] failed independent verification in `zed-verify`.
    #[error("emitted stream fusion certificate failed verification: {0}")]
    CertVerificationFailed(#[from] StreamFuseCheckError),
}

/// Certified output of [`optimize_stream_plan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StreamFuseResult {
    /// Optimized [`StreamPlan`] guaranteed semantically equivalent to input.
    pub optimized: StreamPlan,
    /// Independent `zed-verify` certificate (`KIND_STREAM_FUSE_CERT = 5`).
    pub cert: StreamFuseCert,
    /// Pass rewrite summary counters.
    pub stats: StreamFuseStats,
}

/// Runs the 4-phase `O(V + E)` stream fusion optimizer on `plan` and emits an
/// independently verifiable [`StreamFuseCert`].
///
/// Phases execute in strict monotonic order:
/// 1. Shared indexed `Arrangement` CSE (`RegionArrangementIndex`, `O(V + E)`),
/// 2. One-sided unindexed `StreamJoin` / `StreamSemijoin` lowering,
/// 3. Remap-conservation static `distinct` elision,
/// 4. Hybrid push-pull `map`/`where`/`fold` fusion respecting `Impure` and
///    `MayFailPure` barriers.
pub fn optimize_stream_plan(
    plan: &StreamPlan,
    config: &StreamFuseConfig,
) -> Result<StreamFuseResult, StreamFuseError> {
    validate_stream_plan(plan)?;
    let before_digest = compute_stream_plan_digest(plan);
    let mut cert_builder = StreamFuseCertBuilder::new(before_digest);
    let mut stats = StreamFuseStats::default();
    let mut cur = plan.clone();

    if config.enable_arrangement_cse {
        let (next, shared) = run_arrangement_cse(&cur, &mut cert_builder);
        stats.arrangements_shared = shared;
        stats.stages_eliminated += cur.stages.len().saturating_sub(next.stages.len());
        cur = next;
    }

    if config.enable_one_sided_join {
        let (next, lowered) = run_one_sided_join_lowering(&cur, &mut cert_builder);
        stats.one_sided_joins_lowered = lowered;
        stats.stages_eliminated += cur.stages.len().saturating_sub(next.stages.len());
        cur = next;
    }

    if config.enable_distinct_elision {
        let (next, elided) = run_distinct_elision(&cur, &mut cert_builder);
        stats.distincts_elided = elided;
        stats.stages_eliminated += cur.stages.len().saturating_sub(next.stages.len());
        cur = next;
    }

    if config.enable_push_pull_fuse {
        let (next, chains) = run_push_pull_fusion(&cur, &mut cert_builder);
        stats.chains_fused = chains;
        stats.stages_eliminated += cur.stages.len().saturating_sub(next.stages.len());
        cur = next;
    }

    let after_digest = compute_stream_plan_digest(&cur);
    let cert = cert_builder.finish(after_digest);
    if config.self_verify_cert {
        let _ = verify_stream_fuse_cert(plan, &cur, &cert)?;
    }

    Ok(StreamFuseResult {
        optimized: cur,
        cert,
        stats,
    })
}

#[cfg(test)]
mod eval_error_cov_tests {
    use super::*;
    use std::collections::BTreeMap;
    use zed_zir::{
        OrderTag, StreamEffect, StreamFoldOp, StreamMapOp, StreamPlan, StreamStage, StreamStageId,
        StreamStageKind,
    };

    fn stage(id: u32, kind: StreamStageKind) -> StreamStage {
        StreamStage {
            id: StreamStageId(id),
            region_id: 0,
            scope: zed_zir::WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect: StreamEffect::Pure,
            kind,
        }
    }

    #[test]
    fn eval_error_paths_cover_validation_and_expected_batch() {
        let src = stage(
            0,
            StreamStageKind::Source {
                source_id: 1,
                initially_distinct: false,
            },
        );
        let valid = StreamPlan {
            stages: vec![src.clone()],
            outputs: vec![StreamStageId(0)],
        };
        let invalid = StreamPlan {
            stages: vec![],
            outputs: vec![StreamStageId(9)],
        };
        assert!(verify_stream_fuse_parity(&invalid, &valid, &[]).is_err());
        assert!(verify_stream_fuse_parity(&valid, &invalid, &[]).is_err());

        let scalar_id = StreamStageId(1);
        let kinds = [
            StreamStageKind::Distinct { input: scalar_id },
            StreamStageKind::Delay {
                input: scalar_id,
                depth: 1,
            },
            StreamStageKind::Integrate { input: scalar_id },
            StreamStageKind::Differentiate { input: scalar_id },
            StreamStageKind::TumblingWindow {
                input: scalar_id,
                width: 4,
                allowed_lateness: 0,
            },
            StreamStageKind::FlatMap {
                input: scalar_id,
                fanout_bound: Some(2),
                op: StreamMapOp::AddConst(1),
            },
            StreamStageKind::Fold {
                input: scalar_id,
                op: StreamFoldOp::SumWeighted,
            },
            StreamStageKind::FusedPushPull {
                input: scalar_id,
                steps: vec![],
                terminal_fold: None,
            },
        ];
        let empty = BTreeMap::new();
        for kind in kinds {
            let plan = StreamPlan {
                stages: vec![
                    src.clone(),
                    stage(
                        1,
                        StreamStageKind::Fold {
                            input: StreamStageId(0),
                            op: StreamFoldOp::SumWeighted,
                        },
                    ),
                    stage(2, kind),
                ],
                outputs: vec![StreamStageId(2)],
            };
            let Ok(mut exec) = StreamPlanExecutor::new(plan) else {
                continue;
            };
            assert!(matches!(
                exec.step_wave(&empty),
                Err(StreamEvalError::ExpectedBatchInput { .. })
            ));
        }
    }
}
