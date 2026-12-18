//! Independent `O(V + E)` Weld builder fusion replay orchestrator.

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_intern::Interner;
use zed_zir::{NodeId, ZirModule, ZirWitnessDetail};

use crate::cert::FusionCert;

use super::analyze::{AnalyzedNode, AppShape, LoopRole, analyze_cert_node};
use super::compact::compact_module_with_node_map;
use super::emit_stages::ProducerStage;
use super::index::{EditBatch, VerifyIndex};
use super::prune::{downgrade_shared_container_aliases, prune_orphaned_pure_defs};
use super::replay_horiz::replay_horizontal;
use super::replay_vert::replay_vertical;
use super::{FuseCheckContext, FuseCheckError};

/// Result of independently replaying one fusion certificate step on `before`.
pub(crate) struct ReplayedFusion {
    pub(crate) module: ZirModule,
    pub(crate) fused_thetas: Vec<NodeId>,
    pub(crate) deforested_count: usize,
    pub(crate) is_affine_layout: bool,
    pub(crate) unique_alias_preserved: bool,
    pub(crate) expected_slot_unique: Vec<(NodeId, Vec<bool>)>,
}

/// Independently classifies and replays `fusion` against `before`, enforcing
/// every Weld soundness guard in `O(V + E)` time.
pub(crate) fn replay_fusion_step(
    before: &ZirModule,
    fusion: &FusionCert,
    interner: &Interner,
    ctx: &FuseCheckContext,
    step_idx: usize,
) -> Result<ReplayedFusion, FuseCheckError> {
    let idx = VerifyIndex::build(before);
    let mut prod_map: FxHashMap<NodeId, AnalyzedNode> = FxHashMap::default();
    let mut cons_map: FxHashMap<NodeId, AnalyzedNode> = FxHashMap::default();
    for &p in &fusion.producers {
        let nid = NodeId(p);
        prod_map.insert(
            nid,
            analyze_cert_node(before, &idx, interner, ctx, nid, step_idx)?,
        );
    }
    for &c in &fusion.consumers {
        let nid = NodeId(c);
        cons_map.insert(
            nid,
            analyze_cert_node(before, &idx, interner, ctx, nid, step_idx)?,
        );
    }

    if is_horizontal_step(&idx, &prod_map, &cons_map) {
        replay_horizontal(before, &idx, fusion, &prod_map, &cons_map, step_idx)
    } else {
        replay_vertical(before, &idx, fusion, ctx, &prod_map, &cons_map, step_idx)
    }
}

fn is_horizontal_step(
    idx: &VerifyIndex,
    prod_map: &FxHashMap<NodeId, AnalyzedNode>,
    cons_map: &FxHashMap<NodeId, AnalyzedNode>,
) -> bool {
    let all_loops = prod_map
        .values()
        .chain(cons_map.values())
        .all(|a| matches!(a, AnalyzedNode::Loop(_)));
    if !all_loops {
        return false;
    }
    for analyzed in cons_map.values() {
        if let AnalyzedNode::Loop(cl) = analyzed
            && let Some(src_prod) = idx.producer(cl.src)
            && prod_map.contains_key(&src_prod)
        {
            return false;
        }
    }
    true
}

pub(crate) fn finish_replay(
    module: &mut ZirModule,
    batch: &mut EditBatch,
    pre_thetas: Vec<(NodeId, Vec<bool>)>,
    deforested_count: usize,
    is_affine_layout: bool,
    unique_alias_preserved: bool,
    step_idx: usize,
) -> Result<ReplayedFusion, FuseCheckError> {
    prune_orphaned_pure_defs(module, batch);
    let (mut compacted, node_map) = compact_module_with_node_map(module, batch);
    downgrade_shared_container_aliases(&mut compacted);
    let mut fused_thetas = Vec::with_capacity(pre_thetas.len());
    let mut expected_slot_unique = Vec::with_capacity(pre_thetas.len());
    for (pre_tn, slot_u) in pre_thetas {
        let mapped = node_map
            .get(pre_tn.index())
            .copied()
            .flatten()
            .unwrap_or(pre_tn);
        fused_thetas.push(mapped);
        expected_slot_unique.push((mapped, slot_u));
    }
    if fused_thetas.is_empty() {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "replay produced zero fused Theta nodes",
        });
    }
    Ok(ReplayedFusion {
        module: compacted,
        fused_thetas,
        deforested_count,
        is_affine_layout,
        unique_alias_preserved,
        expected_slot_unique,
    })
}

pub(crate) fn verify_stage_properties(
    stages: &[ProducerStage<'_>],
    step_idx: usize,
) -> Result<(bool, bool, bool), FuseCheckError> {
    let (mut idx_ok, mut key_ok, mut may_shrink) = (true, true, false);
    for st in stages {
        step_stage_props(st, &mut idx_ok, &mut key_ok, &mut may_shrink, step_idx)?;
    }
    Ok((idx_ok, key_ok, may_shrink))
}

fn step_stage_props(
    st: &ProducerStage<'_>,
    idx_ok: &mut bool,
    key_ok: &mut bool,
    may_shrink: &mut bool,
    step_idx: usize,
) -> Result<(), FuseCheckError> {
    match st {
        ProducerStage::ThetaApp(pl) => {
            if !*idx_ok && pl.uses_idx_in_body {
                return Err(FuseCheckError::KeyValidityViolation {
                    node: pl.outer_node,
                    reason: "stage reads induction index after index-shifting stage",
                });
            }
            if !pl.is_guarded && *may_shrink {
                return Err(FuseCheckError::ReplayMismatch {
                    step: step_idx,
                    reason: "unguarded Theta stage follows a shrinking stage",
                });
            }
            if matches!(
                pl.role,
                LoopRole::Appender {
                    shape: AppShape::Map { .. },
                    ..
                }
            ) {
                *key_ok = *idx_ok;
            } else {
                *idx_ok = false;
                *key_ok = false;
                *may_shrink = true;
            }
        }
        ProducerStage::HighDiscard {
            node,
            pred_arity,
            is_array_out,
            ..
        }
        | ProducerStage::HighWhereMap {
            node,
            map_arity: pred_arity,
            is_array_out,
            ..
        } => {
            if *pred_arity == 2 && !*key_ok {
                return Err(FuseCheckError::KeyValidityViolation {
                    node: *node,
                    reason: "2-arg HighDiscard/HighWhereMap requires valid logical keys",
                });
            }
            *idx_ok = false;
            *may_shrink = true;
            if *is_array_out {
                *key_ok = false;
            }
        }
        ProducerStage::HighReindex {
            node,
            info,
            is_array_out,
            ..
        } => step_reindex_props(*node, info, *is_array_out, idx_ok, key_ok)?,
    }
    Ok(())
}

fn step_reindex_props(
    node: NodeId,
    info: &zed_zir::NodeRemapInfo,
    is_array_out: bool,
    idx_ok: &mut bool,
    key_ok: &mut bool,
) -> Result<(), FuseCheckError> {
    if !*key_ok {
        return Err(FuseCheckError::KeyValidityViolation {
            node,
            reason: "HighReindex requires valid logical keys from upstream",
        });
    }
    let is_id = info
        .cert
        .as_ref()
        .is_some_and(|c| matches!(c.detail, ZirWitnessDetail::Identity));
    if !is_id {
        *idx_ok = false;
        if is_array_out {
            *key_ok = false;
        }
    }
    Ok(())
}

#[cfg(test)]
#[path = "cov_tests.rs"]
mod cov_tests;
