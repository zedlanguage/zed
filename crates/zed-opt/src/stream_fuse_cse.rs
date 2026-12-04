//! `O(V + E)` Shared Indexed `Arrangement` CSE via `FastHashMap<ArrangementKey, StreamStageId>`
//! (`R5-02a/stream-fuse`, `design/03-05 §5.3` Mechanism 2).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_verify::StreamFuseStepKind;
use zed_zir::{
    ArrangementKey, KeyExtractorOp, OrderTag, StreamEffect, StreamPlan, StreamStage, StreamStageId,
    StreamStageKind, WaveScopeDepth, compute_arrangement_key, compute_stage_alpha_digests,
    remap_stage_inputs,
};

use super::cert::StreamFuseCertBuilder;

/// `O(1)` lookup index mapping canonical α-invariant [`ArrangementKey`]s to their
/// first-seen canonical `Arrangement` stage within a [`StreamPlan`].
///
/// Guarantees `O(V + E)` total CSE complexity across arbitrary numbers of sibling
/// arrangement consumers (never `O(N^2)` pairwise comparison).
#[derive(Clone, Debug, Default)]
pub struct RegionArrangementIndex {
    entries: FastHashMap<ArrangementKey, IndexedArrangement>,
}

#[derive(Clone, Copy, Debug)]
struct IndexedArrangement {
    stage_id: StreamStageId,
    region_id: u32,
    scope: WaveScopeDepth,
    order: OrderTag,
    effect: StreamEffect,
    key_extractor: KeyExtractorOp,
}

impl RegionArrangementIndex {
    /// Creates an empty arrangement CSE index.
    #[inline]
    #[must_use]
    pub fn new() -> Self {
        Self {
            entries: FastHashMap::default(),
        }
    }

    /// Returns the number of distinct canonical arrangements indexed so far.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` iff no arrangements have been indexed yet.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Looks up `key`, returning the existing canonical [`StreamStageId`] iff
    /// `(region_id, scope, order, effect, key_extractor)` all match identically;
    /// otherwise inserts `stage.id` as the canonical representative and returns `None`.
    pub fn lookup_or_insert(
        &mut self,
        key: ArrangementKey,
        stage: &StreamStage,
        key_extractor: KeyExtractorOp,
    ) -> Option<StreamStageId> {
        if let Some(existing) = self.entries.get(&key) {
            if existing.region_id == stage.region_id
                && existing.scope == stage.scope
                && existing.order == stage.order
                && existing.effect == stage.effect
                && existing.key_extractor == key_extractor
            {
                return Some(existing.stage_id);
            }
            return None;
        }
        let _ = self.entries.insert(
            key,
            IndexedArrangement {
                stage_id: stage.id,
                region_id: stage.region_id,
                scope: stage.scope,
                order: stage.order,
                effect: stage.effect,
                key_extractor,
            },
        );
        None
    }
}

/// Phase 1: Deduplicates α-equivalent `Arrangement` stages in `O(V + E)` and records
/// one [`StreamFuseStepKind::ShareArrangement`] per merged duplicate.
pub(super) fn run_arrangement_cse(
    plan: &StreamPlan,
    cert: &mut StreamFuseCertBuilder,
) -> (StreamPlan, usize) {
    let n = plan.stages.len();
    let alpha_digests = compute_stage_alpha_digests(plan);
    let mut index = RegionArrangementIndex::new();
    let mut redirect: Vec<Option<StreamStageId>> = vec![None; n];
    let mut shared = 0usize;

    for (idx, stage) in plan.stages.iter().enumerate() {
        let StreamStageKind::Arrangement {
            input,
            key_extractor,
            order,
            scope,
        } = stage.kind
        else {
            continue;
        };
        if stage.effect.is_impure() {
            continue;
        }
        let key = compute_arrangement_key(
            stage.region_id,
            scope,
            order,
            stage.effect,
            key_extractor,
            alpha_digests[input.index()],
        );
        if let Some(canonical_stage) = index.lookup_or_insert(key, stage, key_extractor) {
            redirect[idx] = Some(canonical_stage);
            shared += 1;
            cert.push(StreamFuseStepKind::ShareArrangement {
                duplicate_stage: stage.id,
                canonical_stage,
                arrangement_key: key,
                region_id: stage.region_id,
                scope,
                order,
            });
        }
    }

    if shared == 0 {
        return (plan.clone(), 0);
    }
    (compact_redirected_plan(plan, &redirect), shared)
}

/// Compacts `plan` in `O(V + E)` by dropping redirected stages and rewriting all
/// consumer inputs and outputs to dense topological IDs.
pub(super) fn compact_redirected_plan(
    plan: &StreamPlan,
    redirect: &[Option<StreamStageId>],
) -> StreamPlan {
    let n = plan.stages.len();
    let mut resolved = Vec::with_capacity(n);
    for (idx, red) in redirect.iter().enumerate() {
        let target = match red {
            Some(prev) => resolved[prev.index()],
            None => StreamStageId(idx as u32),
        };
        resolved.push(target);
    }
    let mut new_id = vec![StreamStageId(0); n];
    let mut kept: Vec<StreamStage> = Vec::with_capacity(n);
    for (idx, stage) in plan.stages.iter().enumerate() {
        if redirect[idx].is_some() {
            new_id[idx] = new_id[resolved[idx].index()];
            continue;
        }
        let assigned = StreamStageId(kept.len() as u32);
        new_id[idx] = assigned;
        let mut cloned = stage.clone();
        cloned.id = assigned;
        kept.push(cloned);
    }
    for stage in &mut kept {
        remap_stage_inputs(&mut stage.kind, &new_id);
    }
    let outputs = plan.outputs.iter().map(|o| new_id[o.index()]).collect();
    StreamPlan {
        stages: kept,
        outputs,
    }
}
