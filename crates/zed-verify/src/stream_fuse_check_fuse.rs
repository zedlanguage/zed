//! Independent Phase-3 (`ElideDistinct`) soundness verification and deterministic
//! replay for [`crate::StreamFuseCert`] (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use zed_zir::{
    FusedChainStep, StreamPlan, StreamStageId, StreamStageKind, preserves_key_uniqueness,
};

use super::replay::compact_with_redirects;
use super::{StreamFuseCheckError, StreamFuseStep, StreamFuseStepKind};

pub(super) fn replay_phase_elide_distinct(
    plan: &StreamPlan,
    steps: &[StreamFuseStep],
    base_idx: usize,
) -> Result<StreamPlan, StreamFuseCheckError> {
    let distinct_flags = compute_independent_distinct_flags(plan);
    let mut redirect: Vec<Option<StreamStageId>> = vec![None; plan.stages.len()];
    for (offset, step) in steps.iter().enumerate() {
        let (d_i, upstream) =
            verify_elide_distinct_step(plan, &distinct_flags, &redirect, step, base_idx + offset)?;
        redirect[d_i] = Some(upstream);
    }
    Ok(compact_with_redirects(plan, &redirect))
}

fn verify_elide_distinct_step(
    plan: &StreamPlan,
    guaranteed_distinct: &[(bool, Option<StreamStageId>)],
    redirect: &[Option<StreamStageId>],
    step: &StreamFuseStep,
    step_idx: usize,
) -> Result<(usize, StreamStageId), StreamFuseCheckError> {
    let n = plan.stages.len();
    let StreamFuseStepKind::ElideDistinct {
        distinct_stage,
        upstream_stage,
        witness_stage,
        witness,
    } = &step.kind
    else {
        return Err(StreamFuseCheckError::OutOfOrderPhase { step: step_idx });
    };
    let d_i = distinct_stage.index();
    let u_i = upstream_stage.index();
    if d_i >= n || u_i >= n || redirect[d_i].is_some() {
        return Err(StreamFuseCheckError::InvalidDistinctElision {
            step: step_idx,
            reason: "distinct or upstream stage id out of bounds or already elided",
        });
    }
    if plan.stages[d_i].effect.is_impure()
        || !matches!(
            plan.stages[d_i].kind,
            StreamStageKind::Distinct { input } if input == *upstream_stage
        )
    {
        return Err(StreamFuseCheckError::InvalidDistinctElision {
            step: step_idx,
            reason: "target stage is impure or not Distinct over upstream_stage",
        });
    }
    let (is_distinct, chain_wit) = guaranteed_distinct[u_i];
    if !is_distinct {
        return Err(StreamFuseCheckError::InvalidDistinctElision {
            step: step_idx,
            reason: "upstream stage is not provably distinct under remap conservation",
        });
    }
    if let Some(w_id) = witness_stage {
        let w_i = w_id.index();
        let valid_map = chain_wit == Some(*w_id)
            && w_i <= u_i
            && !plan.stages[w_i].effect.is_impure()
            && match &plan.stages[w_i].kind {
                StreamStageKind::Map {
                    op,
                    invertibility,
                    witness: stage_wit,
                    ..
                } => {
                    op.is_pair_injective()
                        && preserves_key_uniqueness(*invertibility)
                        && stage_wit.as_ref() == witness.as_ref()
                        && stage_wit
                            .as_ref()
                            .is_some_and(|w| w.is_sound_for_distinct_elision())
                }
                _ => false,
            };
        if !valid_map {
            return Err(StreamFuseCheckError::InvalidDistinctElision {
                step: step_idx,
                reason: "witness_stage is off-chain or lacks a sound pair-injective witness",
            });
        }
    } else if witness.is_some() {
        return Err(StreamFuseCheckError::InvalidDistinctElision {
            step: step_idx,
            reason: "witness provided without witness_stage",
        });
    }
    Ok((d_i, *upstream_stage))
}

fn compute_independent_distinct_flags(plan: &StreamPlan) -> Vec<(bool, Option<StreamStageId>)> {
    let mut distinct = vec![(false, None); plan.stages.len()];
    for (idx, stage) in plan.stages.iter().enumerate() {
        distinct[idx] = match &stage.kind {
            StreamStageKind::Source {
                initially_distinct, ..
            } => (*initially_distinct, None),
            StreamStageKind::Distinct { .. } => (true, None),
            StreamStageKind::Where { input, .. } | StreamStageKind::Delay { input, .. } => {
                if !stage.effect.is_impure() && input.index() < idx {
                    distinct[input.index()]
                } else {
                    (false, None)
                }
            }
            StreamStageKind::FusedPushPull {
                input,
                steps,
                terminal_fold: None,
            } => {
                let all_pure_where = !stage.effect.is_impure()
                    && steps.iter().all(|s| {
                        matches!(s, FusedChainStep::Where { .. }) && !s.effect().is_impure()
                    });
                if all_pure_where {
                    distinct[input.index()]
                } else {
                    (false, None)
                }
            }
            StreamStageKind::Map {
                input,
                op,
                invertibility,
                witness,
            } => {
                if distinct[input.index()].0
                    && !stage.effect.is_impure()
                    && op.is_pair_injective()
                    && preserves_key_uniqueness(*invertibility)
                    && witness
                        .as_ref()
                        .is_some_and(|w| w.is_sound_for_distinct_elision())
                {
                    (true, Some(stage.id))
                } else {
                    (false, None)
                }
            }
            StreamStageKind::StreamSemijoin { .. }
            | StreamStageKind::FlatMap { .. }
            | StreamStageKind::Integrate { .. }
            | StreamStageKind::Differentiate { .. }
            | StreamStageKind::Arrangement { .. }
            | StreamStageKind::StreamJoin { .. }
            | StreamStageKind::TumblingWindow { .. }
            | StreamStageKind::Fold { .. }
            | StreamStageKind::FusedPushPull {
                terminal_fold: Some(_),
                ..
            }
            | StreamStageKind::EnterScope { .. }
            | StreamStageKind::LeaveScope { .. }
            | StreamStageKind::NestedFixFeedback { .. } => (false, None),
        };
    }
    distinct
}

#[cfg(test)]
mod tests {
    use zed_hash::Digest;
    use zed_zir::{
        FusedChainStep, FusedTerminalFold, OrderTag, StreamEffect, StreamFoldOp, StreamMapOp,
        StreamPlan, StreamPredOp, StreamStage, StreamStageId, StreamStageKind, WaveScopeDepth,
        ZirEdgeInvertibility, compute_stream_plan_digest,
    };

    use crate::stream_fuse_check::{
        StreamFuseCert, StreamFuseCheckError, StreamFuseStep, StreamFuseStepKind,
        compute_stream_fuse_cert_digest, compute_stream_fuse_step_digest, verify_stream_fuse_cert,
    };

    const PURE: StreamEffect = StreamEffect::Pure;

    fn st(id: u32, effect: StreamEffect, kind: StreamStageKind) -> StreamStage {
        StreamStage {
            id: StreamStageId(id),
            region_id: 0,
            scope: WaveScopeDepth(0),
            order: OrderTag::Lex,
            effect,
            kind,
        }
    }

    fn fused(
        id: u32,
        input: u32,
        effect: StreamEffect,
        steps: Vec<FusedChainStep>,
        terminal_fold: Option<FusedTerminalFold>,
    ) -> StreamStage {
        st(
            id,
            effect,
            StreamStageKind::FusedPushPull {
                input: StreamStageId(input),
                steps,
                terminal_fold,
            },
        )
    }

    fn seal(
        before: &StreamPlan,
        after: &StreamPlan,
        kinds: Vec<StreamFuseStepKind>,
    ) -> StreamFuseCert {
        let bd = compute_stream_plan_digest(before);
        let ad = compute_stream_plan_digest(after);
        let mut cur = bd;
        let steps = kinds
            .into_iter()
            .map(|kind| {
                let next = compute_stream_fuse_step_digest(cur, &kind);
                let s = StreamFuseStep {
                    kind,
                    before_chain_digest: cur,
                    after_chain_digest: next,
                };
                cur = next;
                s
            })
            .collect();
        let mut cert = StreamFuseCert {
            before_digest: bd,
            after_digest: ad,
            final_chain_digest: cur,
            steps,
            cert_digest: Digest::ZERO,
        };
        cert.cert_digest = compute_stream_fuse_cert_digest(&cert);
        cert
    }

    #[test]
    fn verifier_covers_fused_where_distinct_elision_and_push_pull_chaining() {
        let src = st(
            0,
            PURE,
            StreamStageKind::Source {
                source_id: 0,
                initially_distinct: true,
            },
        );
        let wh = FusedChainStep::Where {
            pred: StreamPredOp::ValueGt(0),
            effect: PURE,
        };
        let mp = FusedChainStep::Map {
            op: StreamMapOp::AddConst(1),
            effect: PURE,
        };
        let tf = FusedTerminalFold {
            op: StreamFoldOp::SumWeighted,
            effect: PURE,
        };

        // Valid: Source(distinct) -> FusedPushPull([Where]) -> Distinct -> FusedPushPull([Map], Some(fold))
        let before = StreamPlan {
            stages: vec![
                src.clone(),
                fused(1, 0, PURE, vec![wh], None),
                st(
                    2,
                    PURE,
                    StreamStageKind::Distinct {
                        input: StreamStageId(1),
                    },
                ),
                fused(3, 2, PURE, vec![mp], Some(tf)),
            ],
            outputs: vec![StreamStageId(3)],
        };
        let after = StreamPlan {
            stages: vec![src.clone(), fused(1, 0, PURE, vec![wh, mp], Some(tf))],
            outputs: vec![StreamStageId(1)],
        };
        let cert = seal(
            &before,
            &after,
            vec![
                StreamFuseStepKind::ElideDistinct {
                    distinct_stage: StreamStageId(2),
                    upstream_stage: StreamStageId(1),
                    witness_stage: None,
                    witness: None,
                },
                StreamFuseStepKind::PushPullFuse {
                    stage_ids: vec![StreamStageId(1), StreamStageId(2)],
                    has_terminal_fold: true,
                },
            ],
        );
        assert_eq!(verify_stream_fuse_cert(&before, &after, &cert).err(), None);

        // Invalid: non-Where FusedPushPull cannot elide Distinct.
        let non_wh = StreamPlan {
            stages: vec![
                src.clone(),
                fused(1, 0, PURE, vec![mp], None),
                st(
                    2,
                    PURE,
                    StreamStageKind::Distinct {
                        input: StreamStageId(1),
                    },
                ),
            ],
            outputs: vec![StreamStageId(2)],
        };
        let bad_elide = seal(
            &non_wh,
            &non_wh,
            vec![StreamFuseStepKind::ElideDistinct {
                distinct_stage: StreamStageId(2),
                upstream_stage: StreamStageId(1),
                witness_stage: None,
                witness: None,
            }],
        );
        assert!(matches!(
            verify_stream_fuse_cert(&non_wh, &non_wh, &bad_elide),
            Err(StreamFuseCheckError::InvalidDistinctElision { .. })
        ));

        // Invalid: flattened FusedPushPull exceeds crate::stream_fuse_check::MAX_FUSED_CHAIN_STEPS.
        let full = vec![wh; crate::stream_fuse_check::MAX_FUSED_CHAIN_STEPS];
        let over_max = StreamPlan {
            stages: vec![
                src.clone(),
                fused(1, 0, PURE, full, None),
                st(
                    2,
                    PURE,
                    StreamStageKind::Where {
                        input: StreamStageId(1),
                        pred: StreamPredOp::AlwaysTrue,
                    },
                ),
            ],
            outputs: vec![StreamStageId(2)],
        };
        let bad_max = seal(
            &over_max,
            &over_max,
            vec![StreamFuseStepKind::PushPullFuse {
                stage_ids: vec![StreamStageId(1), StreamStageId(2)],
                has_terminal_fold: false,
            }],
        );
        assert!(matches!(
            verify_stream_fuse_cert(&over_max, &over_max, &bad_max),
            Err(StreamFuseCheckError::InvalidPushPullFuse { .. })
        ));

        // Invalid: non-pair-injective Map inside FusedPushPull before downstream Fold.
        let npi_f = StreamPlan {
            stages: vec![
                src.clone(),
                fused(
                    1,
                    0,
                    PURE,
                    vec![FusedChainStep::Map {
                        op: StreamMapOp::KeyMod { modulus: 2 },
                        effect: PURE,
                    }],
                    None,
                ),
                fused(2, 1, PURE, vec![wh], Some(tf)),
            ],
            outputs: vec![StreamStageId(2)],
        };
        let bad_npi = seal(
            &npi_f,
            &npi_f,
            vec![StreamFuseStepKind::PushPullFuse {
                stage_ids: vec![StreamStageId(1), StreamStageId(2)],
                has_terminal_fold: true,
            }],
        );
        assert!(matches!(
            verify_stream_fuse_cert(&npi_f, &npi_f, &bad_npi),
            Err(StreamFuseCheckError::InvalidPushPullFuse { .. })
        ));

        // Invalid: Pure fallible Map fused with non-default MayFailPure FusedPushPull,
        // and dual MayFailPure across FusedPushPull stages.
        let mf7 = StreamEffect::MayFailPure { failure_tag: 7 };
        let mf8 = StreamEffect::MayFailPure { failure_tag: 8 };
        let bad_eff = StreamPlan {
            stages: vec![
                src.clone(),
                fused(
                    1,
                    0,
                    mf7,
                    vec![FusedChainStep::Map {
                        op: StreamMapOp::AddConst(1),
                        effect: mf7,
                    }],
                    None,
                ),
                st(
                    2,
                    PURE,
                    StreamStageKind::Map {
                        input: StreamStageId(1),
                        op: StreamMapOp::AddConst(1),
                        invertibility: ZirEdgeInvertibility::Injective,
                        witness: None,
                    },
                ),
            ],
            outputs: vec![StreamStageId(2)],
        };
        let c_eff = seal(
            &bad_eff,
            &bad_eff,
            vec![StreamFuseStepKind::PushPullFuse {
                stage_ids: vec![StreamStageId(1), StreamStageId(2)],
                has_terminal_fold: false,
            }],
        );
        assert!(matches!(
            verify_stream_fuse_cert(&bad_eff, &bad_eff, &c_eff),
            Err(StreamFuseCheckError::InvalidPushPullFuse { .. })
        ));

        let dual_mf = StreamPlan {
            stages: vec![
                src,
                fused(
                    1,
                    0,
                    mf7,
                    vec![FusedChainStep::Where {
                        pred: StreamPredOp::AlwaysTrue,
                        effect: mf7,
                    }],
                    None,
                ),
                fused(
                    2,
                    1,
                    mf8,
                    vec![FusedChainStep::Where {
                        pred: StreamPredOp::AlwaysTrue,
                        effect: mf8,
                    }],
                    None,
                ),
            ],
            outputs: vec![StreamStageId(2)],
        };
        let c_dual = seal(
            &dual_mf,
            &dual_mf,
            vec![StreamFuseStepKind::PushPullFuse {
                stage_ids: vec![StreamStageId(1), StreamStageId(2)],
                has_terminal_fold: false,
            }],
        );
        assert!(matches!(
            verify_stream_fuse_cert(&dual_mf, &dual_mf, &c_dual),
            Err(StreamFuseCheckError::InvalidPushPullFuse { .. })
        ));
    }
}
