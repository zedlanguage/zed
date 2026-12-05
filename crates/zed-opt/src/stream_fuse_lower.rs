//! `O(V + E)` Phases 2–4 of `R5-02a/stream-fuse`:
//! - Phase 2: One-sided unindexed `StreamJoin` / `StreamSemijoin`,
//! - Phase 3: Remap-conservation static `distinct` elision,
//! - Phase 4: Hybrid push-pull `map`/`where`/`fold` fusion with `Impure` and
//!   dual-`MayFailPure` barriers.

#![forbid(unsafe_code)]

use zed_verify::{MAX_FUSED_CHAIN_STEPS, StreamFuseStepKind};
use zed_zir::{
    FusedChainStep, FusedTerminalFold, KeyExtractorOp, STREAM_DEFAULT_OVERFLOW_ATOM, StreamEffect,
    StreamInjectivityWitness, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
    preserves_key_uniqueness, remap_stage_inputs, stage_use_counts,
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
/// non-impure filters/delays, and pair-injective `Map` stages carrying sound
/// remap-conservation [`StreamInjectivityWitness`]es.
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

/// Phase 4: Fuses single-use `Map`/`Where` chains (and eligible terminal `Fold`s)
/// into [`StreamStageKind::FusedPushPull`] without materializing intermediate batches.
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

fn is_fusible_chain_head(stage: &StreamStage) -> bool {
    !stage.effect.is_impure()
        && matches!(
            stage.kind,
            StreamStageKind::Map { .. } | StreamStageKind::Where { .. }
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
            | StreamStageKind::Fold { input, .. } => input,
            _ => continue,
        };
        if uses[inp.index()] == 1 && !is_output[inp.index()] {
            next[inp.index()] = Some(stage.id);
        }
    }
    next
}

struct ChainBuildState {
    stage_ids: Vec<StreamStageId>,
    steps: Vec<FusedChainStep>,
    terminal_fold: Option<FusedTerminalFold>,
    active_may_fail: Option<StreamEffect>,
    seen_pure_fallible: bool,
    seen_non_pair_injective: bool,
}

fn is_non_default_may_fail(effect: StreamEffect) -> bool {
    matches!(
        effect,
        StreamEffect::MayFailPure { failure_tag } if failure_tag != STREAM_DEFAULT_OVERFLOW_ATOM
    )
}

fn stage_op_can_fail(kind: &StreamStageKind) -> bool {
    match kind {
        StreamStageKind::Map { op, .. } => op.can_fail_stage(),
        StreamStageKind::Where { pred, .. } => pred.can_fail(),
        StreamStageKind::Fold { op, .. } => op.can_fail(),
        _ => false,
    }
}

fn collect_maximal_chain(
    plan: &StreamPlan,
    single_next: &[Option<StreamStageId>],
    visited: &[bool],
    head: &StreamStage,
) -> Option<CollectedChain> {
    let chain_input = match head.kind {
        StreamStageKind::Map { input, .. } | StreamStageKind::Where { input, .. } => input,
        _ => return None,
    };
    let mut state = ChainBuildState {
        stage_ids: Vec::new(),
        steps: Vec::new(),
        terminal_fold: None,
        active_may_fail: None,
        seen_pure_fallible: false,
        seen_non_pair_injective: false,
    };

    let mut cur = head.id;
    while state.stage_ids.len() < MAX_FUSED_CHAIN_STEPS && !visited[cur.index()] {
        let st = &plan.stages[cur.index()];
        if !try_append_chain_stage(head, st, &mut state) {
            break;
        }
        if state.terminal_fold.is_some() || state.seen_non_pair_injective {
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
        combined_effect: state.active_may_fail.unwrap_or(StreamEffect::Pure),
    })
}

fn try_append_chain_stage(
    head: &StreamStage,
    st: &StreamStage,
    state: &mut ChainBuildState,
) -> bool {
    if state.seen_non_pair_injective
        || st.region_id != head.region_id
        || st.scope != head.scope
        || st.order != head.order
        || st.effect.is_impure()
    {
        return false;
    }
    let op_can_fail = stage_op_can_fail(&st.kind);
    if st.effect.may_fail() {
        if state.active_may_fail.is_some()
            || (is_non_default_may_fail(st.effect) && state.seen_pure_fallible)
        {
            return false;
        }
    } else if op_can_fail && state.active_may_fail.is_some_and(is_non_default_may_fail) {
        return false;
    }
    match st.kind {
        StreamStageKind::Map { op, .. } => {
            if !op.is_pair_injective() {
                state.seen_non_pair_injective = true;
            }
            state.steps.push(FusedChainStep::Map {
                op,
                effect: st.effect,
            });
        }
        StreamStageKind::Where { pred, .. } => {
            state.steps.push(FusedChainStep::Where {
                pred,
                effect: st.effect,
            });
        }
        StreamStageKind::Fold { op, .. } => {
            state.terminal_fold = Some(FusedTerminalFold {
                op,
                effect: st.effect,
            });
        }
        _ => return false,
    }
    if st.effect.may_fail() {
        state.active_may_fail = Some(st.effect);
    } else if op_can_fail {
        state.seen_pure_fallible = true;
    }
    state.stage_ids.push(st.id);
    true
}

fn output_mask(plan: &StreamPlan) -> Vec<bool> {
    let mut mask = vec![false; plan.stages.len()];
    for out in &plan.outputs {
        mask[out.index()] = true;
    }
    mask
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
