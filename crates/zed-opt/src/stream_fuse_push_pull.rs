//! Phase 4 (`O(V + E)`): Hybrid push-pull `Map`/`Where`/`FusedPushPull`/`Fold`
//! chain deforestation with `Impure`, dual-`MayFailPure`, and non-pair-injective
//! Z-set cancellation barriers (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use zed_verify::{MAX_FUSED_CHAIN_STEPS, StreamFuseStepKind};
use zed_zir::{
    FusedChainStep, FusedTerminalFold, STREAM_DEFAULT_OVERFLOW_ATOM, StreamEffect, StreamPlan,
    StreamStage, StreamStageId, StreamStageKind, remap_stage_inputs, stage_use_counts,
};

use super::cert::StreamFuseCertBuilder;
use super::lower::output_mask;

/// Phase 4: Fuses single-use `Map`/`Where`/`FusedPushPull` chains (and eligible
/// terminal `Fold` or fold-terminated `FusedPushPull` stages) into one flat
/// [`StreamStageKind::FusedPushPull`] without materializing intermediate batches.
pub(super) fn run_push_pull_fusion(
    plan: &StreamPlan,
    cert: &mut StreamFuseCertBuilder,
) -> (StreamPlan, usize) {
    let n = plan.stages.len();
    let uses = stage_use_counts(plan);
    let is_output = output_mask(plan);
    let single_next = build_single_consumer_map(plan, &uses, &is_output);

    let mut updated = plan.clone();
    let mut visited = vec![false; n];
    let mut eliminated = vec![false; n];
    let mut chains = 0usize;

    for idx in 0..n {
        if visited[idx] || !is_fusible_chain_head(&plan.stages[idx]) {
            continue;
        }
        let head = &plan.stages[idx];
        let Some(chain) = collect_maximal_chain(plan, &single_next, &visited, head) else {
            visited[idx] = true;
            continue;
        };
        for &sid in &chain.stage_ids {
            visited[sid.index()] = true;
        }
        for &sid in &chain.stage_ids[..chain.stage_ids.len() - 1] {
            eliminated[sid.index()] = true;
        }
        let last_i = chain.stage_ids[chain.stage_ids.len() - 1].index();
        updated.stages[last_i].effect = chain.combined_effect;
        updated.stages[last_i].kind = StreamStageKind::FusedPushPull {
            input: chain.chain_input,
            steps: chain.steps,
            terminal_fold: chain.terminal_fold,
        };
        chains += 1;
        cert.push(StreamFuseStepKind::PushPullFuse {
            stage_ids: chain.stage_ids,
            has_terminal_fold: chain.terminal_fold.is_some(),
        });
    }

    if chains == 0 {
        return (plan.clone(), 0);
    }
    (compact_eliminated_plan(&updated, &eliminated), chains)
}

struct CollectedChain {
    stage_ids: Vec<StreamStageId>,
    chain_input: StreamStageId,
    steps: Vec<FusedChainStep>,
    terminal_fold: Option<FusedTerminalFold>,
    combined_effect: StreamEffect,
}

#[derive(Clone, Copy)]
struct EffectTrack {
    active_may_fail: Option<StreamEffect>,
    seen_pure_fallible: bool,
    seen_non_pair_injective: bool,
}

struct ChainBuildState {
    stage_ids: Vec<StreamStageId>,
    steps: Vec<FusedChainStep>,
    terminal_fold: Option<FusedTerminalFold>,
    track: EffectTrack,
}

fn is_fusible_chain_head(stage: &StreamStage) -> bool {
    !stage.effect.is_impure()
        && matches!(
            stage.kind,
            StreamStageKind::Map { .. }
                | StreamStageKind::Where { .. }
                | StreamStageKind::FusedPushPull {
                    terminal_fold: None,
                    ..
                }
        )
}

fn build_single_consumer_map(
    plan: &StreamPlan,
    uses: &[u32],
    is_output: &[bool],
) -> Vec<Option<StreamStageId>> {
    let mut next = vec![None; plan.stages.len()];
    for stage in &plan.stages {
        let inp = match stage.kind {
            StreamStageKind::Map { input, .. }
            | StreamStageKind::Where { input, .. }
            | StreamStageKind::Fold { input, .. }
            | StreamStageKind::FusedPushPull { input, .. } => input,
            _ => continue,
        };
        if uses[inp.index()] == 1 && !is_output[inp.index()] {
            next[inp.index()] = Some(stage.id);
        }
    }
    next
}

fn is_non_default_may_fail(effect: StreamEffect) -> bool {
    matches!(
        effect,
        StreamEffect::MayFailPure { failure_tag } if failure_tag != STREAM_DEFAULT_OVERFLOW_ATOM
    )
}

fn try_record_effect(track: &mut EffectTrack, effect: StreamEffect, op_can_fail: bool) -> bool {
    if effect.is_impure() {
        return false;
    }
    if effect.may_fail() {
        if track.active_may_fail.is_some()
            || (is_non_default_may_fail(effect) && track.seen_pure_fallible)
        {
            return false;
        }
        track.active_may_fail = Some(effect);
    } else if op_can_fail {
        if track.active_may_fail.is_some_and(is_non_default_may_fail) {
            return false;
        }
        track.seen_pure_fallible = true;
    }
    true
}

fn try_record_chain_step(track: &mut EffectTrack, step: FusedChainStep) -> bool {
    if track.seen_non_pair_injective {
        return false;
    }
    match step {
        FusedChainStep::Map { op, effect } => {
            if !try_record_effect(track, effect, op.can_fail_stage()) {
                return false;
            }
            if !op.is_pair_injective() {
                track.seen_non_pair_injective = true;
            }
            true
        }
        FusedChainStep::Where { pred, effect } => try_record_effect(track, effect, pred.can_fail()),
    }
}

fn collect_maximal_chain(
    plan: &StreamPlan,
    single_next: &[Option<StreamStageId>],
    visited: &[bool],
    head: &StreamStage,
) -> Option<CollectedChain> {
    let chain_input = match head.kind {
        StreamStageKind::Map { input, .. }
        | StreamStageKind::Where { input, .. }
        | StreamStageKind::FusedPushPull {
            input,
            terminal_fold: None,
            ..
        } => input,
        _ => return None,
    };
    let mut state = ChainBuildState {
        stage_ids: Vec::new(),
        steps: Vec::new(),
        terminal_fold: None,
        track: EffectTrack {
            active_may_fail: None,
            seen_pure_fallible: false,
            seen_non_pair_injective: false,
        },
    };

    let mut cur = head.id;
    while state.stage_ids.len() < MAX_FUSED_CHAIN_STEPS && !visited[cur.index()] {
        let st = &plan.stages[cur.index()];
        if !try_append_chain_stage(head, st, &mut state) {
            break;
        }
        if state.terminal_fold.is_some() || state.track.seen_non_pair_injective {
            break;
        }
        match single_next[cur.index()] {
            Some(nxt) => cur = nxt,
            None => break,
        }
    }

    if state.stage_ids.len() < 2 {
        return None;
    }
    Some(CollectedChain {
        stage_ids: state.stage_ids,
        chain_input,
        steps: state.steps,
        terminal_fold: state.terminal_fold,
        combined_effect: state.track.active_may_fail.unwrap_or(StreamEffect::Pure),
    })
}

fn try_append_chain_stage(
    head: &StreamStage,
    st: &StreamStage,
    state: &mut ChainBuildState,
) -> bool {
    if state.track.seen_non_pair_injective
        || st.region_id != head.region_id
        || st.scope != head.scope
        || st.order != head.order
        || st.effect.is_impure()
    {
        return false;
    }
    let mut next_track = state.track;
    match &st.kind {
        StreamStageKind::Map { op, .. } => {
            if state.steps.len() >= MAX_FUSED_CHAIN_STEPS {
                return false;
            }
            let step = FusedChainStep::Map {
                op: *op,
                effect: st.effect,
            };
            if !try_record_chain_step(&mut next_track, step) {
                return false;
            }
            state.steps.push(step);
        }
        StreamStageKind::Where { pred, .. } => {
            if state.steps.len() >= MAX_FUSED_CHAIN_STEPS {
                return false;
            }
            let step = FusedChainStep::Where {
                pred: *pred,
                effect: st.effect,
            };
            if !try_record_chain_step(&mut next_track, step) {
                return false;
            }
            state.steps.push(step);
        }
        StreamStageKind::Fold { op, .. } => {
            if !try_record_effect(&mut next_track, st.effect, op.can_fail()) {
                return false;
            }
            state.terminal_fold = Some(FusedTerminalFold {
                op: *op,
                effect: st.effect,
            });
        }
        StreamStageKind::FusedPushPull {
            steps,
            terminal_fold,
            ..
        } => {
            if !try_append_fused_subchain(steps, *terminal_fold, state, &mut next_track) {
                return false;
            }
        }
        _ => return false,
    }
    state.track = next_track;
    state.stage_ids.push(st.id);
    true
}

fn try_append_fused_subchain(
    steps: &[FusedChainStep],
    terminal_fold: Option<FusedTerminalFold>,
    state: &mut ChainBuildState,
    next_track: &mut EffectTrack,
) -> bool {
    if steps.is_empty() || state.steps.len().saturating_add(steps.len()) > MAX_FUSED_CHAIN_STEPS {
        return false;
    }
    for &step in steps {
        if !try_record_chain_step(next_track, step) {
            return false;
        }
    }
    if let Some(fold) = terminal_fold
        && (next_track.seen_non_pair_injective
            || !try_record_effect(next_track, fold.effect, fold.op.can_fail()))
    {
        return false;
    }
    state.steps.extend_from_slice(steps);
    state.terminal_fold = terminal_fold;
    true
}

fn compact_eliminated_plan(plan: &StreamPlan, eliminated: &[bool]) -> StreamPlan {
    let n = plan.stages.len();
    let mut new_id = vec![StreamStageId(0); n];
    let mut kept: Vec<StreamStage> = Vec::with_capacity(n);
    for (idx, stage) in plan.stages.iter().enumerate() {
        if eliminated[idx] {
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
