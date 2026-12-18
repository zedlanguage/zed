//! `O(V + E)` Phases 2–3 of `R5-02a/stream-fuse`:
//! - Phase 2: One-sided unindexed `StreamJoin` / `StreamSemijoin`,
//! - Phase 3: Remap-conservation static `distinct` elision (including
//!   `Where`-only `FusedPushPull` subset filters).

#![forbid(unsafe_code)]

use zed_verify::StreamFuseStepKind;
use zed_zir::{
    FusedChainStep, KeyExtractorOp, StreamInjectivityWitness, StreamPlan, StreamStage,
    StreamStageId, StreamStageKind, preserves_key_uniqueness, stage_use_counts,
};

use super::cert::StreamFuseCertBuilder;
use super::cse::compact_redirected_plan;

fn is_stateful_stage_kind(kind: &StreamStageKind) -> bool {
    matches!(
        kind,
        StreamStageKind::Arrangement { .. }
            | StreamStageKind::Integrate { .. }
            | StreamStageKind::Delay { .. }
            | StreamStageKind::EnterScope { .. }
            | StreamStageKind::LeaveScope { .. }
            | StreamStageKind::NestedFixFeedback { .. }
    )
}

fn match_one_sided_left(
    plan: &StreamPlan,
    stage: &StreamStage,
    left: StreamStageId,
    redirect: &[Option<StreamStageId>],
) -> Option<(StreamStageId, Option<StreamStageId>)> {
    let l_i = left.index();
    let left_stage = &plan.stages[l_i];
    match left_stage.kind {
        StreamStageKind::Arrangement {
            input,
            key_extractor: KeyExtractorOp::IdentityKey,
            ..
        } if left_stage.region_id == stage.region_id
            && left_stage.scope == stage.scope
            && left_stage.order == stage.order
            && !left_stage.effect.is_impure()
            && redirect[l_i].is_none()
            && !is_stateful_stage_kind(&plan.stages[input.index()].kind) =>
        {
            Some((input, Some(left)))
        }
        ref k if is_stateful_stage_kind(k) => None,
        _ if left_stage.region_id == stage.region_id && left_stage.scope == stage.scope => {
            Some((left, None))
        }
        _ => None,
    }
}

/// Phase 2: Lowers single-use ephemeral-left `StreamJoin` / `StreamSemijoin` stages
/// probing an indexed right-hand `Arrangement` to one-sided unindexed probes.
pub(super) fn run_one_sided_join_lowering(
    plan: &StreamPlan,
    cert: &mut StreamFuseCertBuilder,
) -> (StreamPlan, usize) {
    let n = plan.stages.len();
    let uses = stage_use_counts(plan);
    let is_output = output_mask(plan);
    let mut updated = plan.clone();
    let mut redirect: Vec<Option<StreamStageId>> = vec![None; n];
    let mut lowered = 0usize;

    for (idx, stage) in plan.stages.iter().enumerate() {
        let (left, right, is_semijoin) = match stage.kind {
            StreamStageKind::StreamJoin {
                left,
                right,
                one_sided_left_ephemeral: false,
            } => (left, right, false),
            StreamStageKind::StreamSemijoin {
                left,
                right,
                one_sided_left_ephemeral: false,
            } => (left, right, true),
            _ => continue,
        };
        if !matches!(
            plan.stages[right.index()].kind,
            StreamStageKind::Arrangement { .. }
        ) {
            continue;
        }
        let l_i = left.index();
        if uses[l_i] != 1 || is_output[l_i] || left == right {
            continue;
        }
        let Some((ephemeral_stream, eliminated_arrangement)) =
            match_one_sided_left(plan, stage, left, &redirect)
        else {
            continue;
        };
        if eliminated_arrangement.is_some() {
            redirect[l_i] = Some(ephemeral_stream);
        }

        match &mut updated.stages[idx].kind {
            StreamStageKind::StreamJoin {
                one_sided_left_ephemeral,
                ..
            }
            | StreamStageKind::StreamSemijoin {
                one_sided_left_ephemeral,
                ..
            } => *one_sided_left_ephemeral = true,
            _ => {}
        }
        lowered += 1;
        cert.push(StreamFuseStepKind::OneSidedJoin {
            join_stage: stage.id,
            is_semijoin,
            ephemeral_stream,
            indexed_arrangement: right,
            eliminated_arrangement,
        });
    }

    if lowered == 0 {
        return (plan.clone(), 0);
    }
    (compact_redirected_plan(&updated, &redirect), lowered)
}

/// Phase 3: Statically elides non-impure `Distinct` stages whenever upstream
/// distinctness is provably preserved via `Source.initially_distinct`,
/// non-impure filters/delays, `Where`-only `FusedPushPull` filters, and
/// pair-injective `Map` stages carrying sound remap-conservation witnesses.
pub(super) fn run_distinct_elision(
    plan: &StreamPlan,
    cert: &mut StreamFuseCertBuilder,
) -> (StreamPlan, usize) {
    let n = plan.stages.len();
    let mut distinct = vec![false; n];
    let mut last_witness: Vec<Option<(StreamStageId, StreamInjectivityWitness)>> = vec![None; n];
    let mut redirect: Vec<Option<StreamStageId>> = vec![None; n];
    let mut elided = 0usize;

    for (idx, stage) in plan.stages.iter().enumerate() {
        match &stage.kind {
            StreamStageKind::Source {
                initially_distinct, ..
            } => {
                distinct[idx] = *initially_distinct;
            }
            StreamStageKind::Where { input, .. } | StreamStageKind::Delay { input, .. } => {
                if !stage.effect.is_impure() && input.index() < idx {
                    distinct[idx] = distinct[input.index()];
                    last_witness[idx] = last_witness[input.index()];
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
                    distinct[idx] = distinct[input.index()];
                    last_witness[idx] = last_witness[input.index()];
                }
            }
            StreamStageKind::Map {
                input,
                op,
                invertibility,
                witness,
            } => {
                if distinct[input.index()]
                    && !stage.effect.is_impure()
                    && op.is_pair_injective()
                    && preserves_key_uniqueness(*invertibility)
                    && let Some(wit) = witness
                    && wit.is_sound_for_distinct_elision()
                {
                    distinct[idx] = true;
                    last_witness[idx] = Some((stage.id, *wit));
                }
            }
            StreamStageKind::Distinct { input } => {
                distinct[idx] = true;
                if !stage.effect.is_impure() && distinct[input.index()] {
                    redirect[idx] = Some(*input);
                    elided += 1;
                    let (witness_stage, witness) = match last_witness[input.index()] {
                        Some((ws, w)) => (Some(ws), Some(w)),
                        None => (None, None),
                    };
                    cert.push(StreamFuseStepKind::ElideDistinct {
                        distinct_stage: stage.id,
                        upstream_stage: *input,
                        witness_stage,
                        witness,
                    });
                }
            }
            _ => {}
        }
    }

    if elided == 0 {
        return (plan.clone(), 0);
    }
    (compact_redirected_plan(plan, &redirect), elided)
}

pub(super) fn output_mask(plan: &StreamPlan) -> Vec<bool> {
    let mut mask = vec![false; plan.stages.len()];
    for out in &plan.outputs {
        mask[out.index()] = true;
    }
    mask
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use crate::stream_fuse::{
        StreamFuseConfig, StreamRow, optimize_stream_plan, verify_stream_fuse_parity,
    };
    use zed_zir::{
        FusedChainStep, FusedTerminalFold, OrderTag, StreamEffect, StreamFoldOp, StreamMapOp,
        StreamPlan, StreamPredOp, StreamStage, StreamStageId, StreamStageKind, WaveScopeDepth,
        ZirEdgeInvertibility,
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

    #[test]
    fn multistage_fused_chaining_distinct_elision_and_barriers() {
        let src = st(
            0,
            PURE,
            StreamStageKind::Source {
                source_id: 0,
                initially_distinct: true,
            },
        );
        let wh = |pred| FusedChainStep::Where { pred, effect: PURE };
        let mp = |op| FusedChainStep::Map { op, effect: PURE };

        // 1. Source(distinct) -> FusedPushPull([Where..]) -> Distinct -> FusedPushPull -> Map -> Fold.
        let plan = StreamPlan {
            stages: vec![
                src.clone(),
                fused(1, 0, PURE, vec![wh(StreamPredOp::KeyGe(0))], None),
                st(
                    2,
                    PURE,
                    StreamStageKind::Distinct {
                        input: StreamStageId(1),
                    },
                ),
                fused(3, 2, PURE, vec![mp(StreamMapOp::AddConst(2))], None),
                st(
                    4,
                    PURE,
                    StreamStageKind::Fold {
                        input: StreamStageId(3),
                        op: StreamFoldOp::SumWeighted,
                    },
                ),
            ],
            outputs: vec![StreamStageId(4)],
        };
        let res = optimize_stream_plan(&plan, &StreamFuseConfig::all()).ok();
        assert!(res.is_some());
        if let Some(r) = res {
            assert_eq!(r.stats.distincts_elided, 1);
            assert_eq!(r.stats.chains_fused, 1);
            assert_eq!(r.optimized.stages.len(), 2);
            let wave = BTreeMap::from([(
                0u32,
                vec![
                    StreamRow::new(1, 10, 1),
                    StreamRow::new(1, 10, -1),
                    StreamRow::new(2, 5, 1),
                ],
            )]);
            assert!(verify_stream_fuse_parity(&plan, &r.optimized, &[wave]).is_ok());
        }

        // 2. Non-Where FusedPushPull must NOT elide Distinct, and Map -> FusedPushPull(Some(fold)) fuses.
        let plan2 = StreamPlan {
            stages: vec![
                src.clone(),
                fused(
                    1,
                    0,
                    PURE,
                    vec![mp(StreamMapOp::KeyMod { modulus: 2 })],
                    None,
                ),
                st(
                    2,
                    PURE,
                    StreamStageKind::Distinct {
                        input: StreamStageId(1),
                    },
                ),
                st(
                    3,
                    PURE,
                    StreamStageKind::Map {
                        input: StreamStageId(2),
                        op: StreamMapOp::AddConst(1),
                        invertibility: ZirEdgeInvertibility::Injective,
                        witness: None,
                    },
                ),
                fused(
                    4,
                    3,
                    PURE,
                    vec![wh(StreamPredOp::ValueGt(0))],
                    Some(FusedTerminalFold {
                        op: StreamFoldOp::CountWeighted,
                        effect: PURE,
                    }),
                ),
            ],
            outputs: vec![StreamStageId(4)],
        };
        let res2 = optimize_stream_plan(&plan2, &StreamFuseConfig::all()).ok();
        assert!(res2.is_some());
        if let Some(r) = res2 {
            assert_eq!(r.stats.distincts_elided, 0);
            assert_eq!(r.stats.chains_fused, 1);
        }

        // 3. Barriers: zed_verify::MAX_FUSED_CHAIN_STEPS overflow, non-pair-injective before terminal fold,
        //    and dual MayFailPure across FusedPushPull stages.
        let half = vec![wh(StreamPredOp::AlwaysTrue); zed_verify::MAX_FUSED_CHAIN_STEPS];
        let max_plan = StreamPlan {
            stages: vec![
                src.clone(),
                fused(1, 0, PURE, half, None),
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
        if let Ok(r) = optimize_stream_plan(&max_plan, &StreamFuseConfig::all()) {
            assert_eq!(r.stats.chains_fused, 0);
        }

        let mf1 = StreamEffect::MayFailPure { failure_tag: 1 };
        let mf2 = StreamEffect::MayFailPure { failure_tag: 2 };
        let barrier_plan = StreamPlan {
            stages: vec![
                src.clone(),
                fused(
                    1,
                    0,
                    mf1,
                    vec![FusedChainStep::Map {
                        op: StreamMapOp::AddConst(1),
                        effect: mf1,
                    }],
                    None,
                ),
                fused(
                    2,
                    1,
                    mf2,
                    vec![FusedChainStep::Where {
                        pred: StreamPredOp::ValueGt(0),
                        effect: mf2,
                    }],
                    Some(FusedTerminalFold {
                        op: StreamFoldOp::SumWeighted,
                        effect: PURE,
                    }),
                ),
            ],
            outputs: vec![StreamStageId(2)],
        };
        if let Ok(r) = optimize_stream_plan(&barrier_plan, &StreamFuseConfig::all()) {
            assert_eq!(r.stats.chains_fused, 0);
        }

        let npi_fold = StreamPlan {
            stages: vec![
                src,
                st(
                    1,
                    PURE,
                    StreamStageKind::Map {
                        input: StreamStageId(0),
                        op: StreamMapOp::KeyMod { modulus: 2 },
                        invertibility: ZirEdgeInvertibility::Backlinked,
                        witness: None,
                    },
                ),
                fused(
                    2,
                    1,
                    PURE,
                    vec![wh(StreamPredOp::AlwaysTrue)],
                    Some(FusedTerminalFold {
                        op: StreamFoldOp::MinValue,
                        effect: PURE,
                    }),
                ),
            ],
            outputs: vec![StreamStageId(2)],
        };
        if let Ok(r) = optimize_stream_plan(&npi_fold, &StreamFuseConfig::all()) {
            assert_eq!(r.stats.chains_fused, 0);
        }
    }
}
