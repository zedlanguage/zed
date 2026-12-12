#![forbid(unsafe_code)]

//! `O(V + E)` extraction of Tier-2 disjoint-write and Tier-3 generation-lag,
//! hyperplane wavefront (`n · d_k >= 1`), and DBSP stream wave-delay witnesses
//! from [`ZirModule`] (`theta_plans`, `frame_plans`, `patch_plans`, `splice_plans`,
//! `stream_plans`) into [`zed_verify::TraceOrderCert`] (`R5-03/ddg-trace-cert`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_verify::{
    DisjointWriteWitness, GenLagWitness, GenPlanRef, HyperplaneWitness, WaveDelayWitness,
};
use zed_zir::{
    DdgEdgeRank, NodeId, NodeKind, RegionId, RegionKind, StreamStageKind, ThetaRetentionSpec,
    ThetaStepCountSpec, ValueId, ZirModule,
};

/// Collected Tier-2 and Tier-3 witnesses grounded against `module.ddg_ranks`.
#[derive(Clone, Debug, Default)]
pub(crate) struct ExtractedTierWitnesses {
    pub(crate) disjoint: Vec<DisjointWriteWitness>,
    pub(crate) hyperplanes: Vec<HyperplaneWitness>,
    pub(crate) gen_lags: Vec<GenLagWitness>,
    pub(crate) wave_delays: Vec<WaveDelayWitness>,
}

struct ThetaEntry {
    node: NodeId,
    body: RegionId,
    outputs: Vec<ValueId>,
    has_nested_theta: bool,
}

/// Extracts all valid Tier-2 disjoint-write and Tier-3 generation-lag,
/// hyperplane wavefront, and stream wave-delay witnesses from `module`,
/// upgrading matching entries in `module.ddg_ranks` in place (`O(V + E)`).
pub(crate) fn apply_tier2_and_tier3_witnesses(module: &mut ZirModule) -> ExtractedTierWitnesses {
    let mut out = ExtractedTierWitnesses::default();
    if module.ddg_ranks.is_empty() {
        return out;
    }
    let rank_idx: FastHashMap<ValueId, usize> = module
        .ddg_ranks
        .iter()
        .enumerate()
        .map(|(i, r)| (r.value, i))
        .collect();
    let mut claimed: FastHashSet<ValueId> = module
        .ddg_ranks
        .iter()
        .filter(|r| matches!(r.edge_rank, DdgEdgeRank::Tier3RecCall { .. }))
        .map(|r| r.value)
        .collect();

    let thetas = collect_thetas_deterministic(module);
    let mut theta_lag_claimed: Vec<bool> = vec![false; thetas.len()];

    extract_gen_lag_witnesses(
        module,
        &thetas,
        &rank_idx,
        &mut claimed,
        &mut theta_lag_claimed,
        &mut out.gen_lags,
    );
    extract_hyperplane_witnesses(
        module,
        &thetas,
        &rank_idx,
        &mut claimed,
        &mut out.hyperplanes,
    );
    extract_wave_delay_witnesses(module, &rank_idx, &mut claimed, &mut out.wave_delays);
    let theta_bodies: Vec<RegionId> = thetas.iter().map(|t| t.body).collect();
    crate::ddg_emit_rec::extract_disjoint_write_witnesses(
        module,
        &theta_bodies,
        &rank_idx,
        &mut claimed,
        &mut out.disjoint,
    );
    out
}

fn collect_thetas_deterministic(module: &ZirModule) -> Vec<ThetaEntry> {
    let mut out = Vec::new();
    let mut seen_reg = vec![false; module.regions.len()];
    let mut stack: Vec<RegionId> = Vec::new();
    for (_, func) in module.funcs.iter_enumerated() {
        stack.push(func.body);
        while let Some(rid) = stack.pop() {
            if seen_reg.get(rid.0 as usize).copied().unwrap_or(true) {
                continue;
            }
            seen_reg[rid.0 as usize] = true;
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                match node.kind {
                    NodeKind::Theta { body } => {
                        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
                        let has_nested_theta = region_contains_theta(module, body);
                        out.push(ThetaEntry {
                            node: nid,
                            body,
                            outputs,
                            has_nested_theta,
                        });
                        stack.push(body);
                    }
                    NodeKind::Gamma { branches }
                    | NodeKind::ParBool { branches, .. }
                    | NodeKind::ParFork { branches, .. }
                    | NodeKind::DagSchedule {
                        chunks: branches, ..
                    } => {
                        stack.extend(
                            module
                                .gamma_branches(branches)
                                .unwrap_or(&[])
                                .iter()
                                .rev()
                                .copied(),
                        );
                    }
                    NodeKind::Lambda { body, .. } => stack.push(body),
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        stack.extend(default_arm);
                        stack.extend(
                            module
                                .else_arms(arms)
                                .unwrap_or(&[])
                                .iter()
                                .rev()
                                .map(|a| a.handler),
                        );
                        stack.push(body);
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

fn region_contains_theta(module: &ZirModule, root: RegionId) -> bool {
    let mut stack = vec![root];
    let mut seen = FastHashSet::default();
    while let Some(rid) = stack.pop() {
        if !seen.insert(rid) {
            continue;
        }
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Theta { .. } => return true,
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => {
                    stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    stack.extend(
                        module
                            .else_arms(arms)
                            .unwrap_or(&[])
                            .iter()
                            .map(|a| a.handler),
                    );
                    stack.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    false
}

fn lag_window_for_retention(
    retention: ThetaRetentionSpec,
    step_count: ThetaStepCountSpec,
    max_lookback: u32,
) -> Option<u32> {
    match retention {
        ThetaRetentionSpec::InPlaceZero => None,
        ThetaRetentionSpec::FixedRing(cap) | ThetaRetentionSpec::BoundedHistory(cap) => {
            (cap >= 1).then_some(cap)
        }
        ThetaRetentionSpec::FullHistory => match step_count {
            ThetaStepCountSpec::ExactConst(steps) if steps >= 1 => {
                Some(u32::try_from(steps).unwrap_or(u32::MAX))
            }
            _ if step_count.has_proven_upper_bound() => Some(max_lookback.max(1)),
            _ => None,
        },
    }
}

fn collect_lag_plan_candidates(module: &ZirModule) -> Vec<(GenPlanRef, u32, u32)> {
    let mut cands = Vec::new();
    for (idx, fp) in module.frame_plans.iter().enumerate() {
        if let Some((slot, max_w)) = fp.vars.iter().find_map(|v| {
            lag_window_for_retention(v.retention, fp.step_count, v.max_lookback)
                .map(|w| (v.slot, w))
        }) {
            cands.push((
                GenPlanRef::FramePlan(u32::try_from(idx).unwrap_or(u32::MAX)),
                slot,
                max_w,
            ));
        }
    }
    if cands.is_empty() {
        for (idx, tp) in module.theta_plans.iter().enumerate() {
            if let Some((slot, max_w)) = tp.gen_vars.iter().find_map(|gv| {
                lag_window_for_retention(gv.retention, tp.step_count, gv.max_lookback)
                    .map(|w| (gv.slot, w))
            }) {
                cands.push((
                    GenPlanRef::ThetaPlan(u32::try_from(idx).unwrap_or(u32::MAX)),
                    slot,
                    max_w,
                ));
            }
        }
    }
    cands
}

fn extract_gen_lag_witnesses(
    module: &mut ZirModule,
    thetas: &[ThetaEntry],
    rank_idx: &FastHashMap<ValueId, usize>,
    claimed: &mut FastHashSet<ValueId>,
    theta_lag_claimed: &mut [bool],
    out: &mut Vec<GenLagWitness>,
) {
    let candidates = collect_lag_plan_candidates(module);
    let mut next_theta = 0usize;
    for (plan_ref, var_slot, max_window) in candidates {
        while next_theta < thetas.len() {
            let ti = next_theta;
            next_theta += 1;
            if theta_lag_claimed[ti] {
                continue;
            }
            let Some(&target_val) = thetas[ti]
                .outputs
                .iter()
                .find(|v| !claimed.contains(v) && rank_idx.contains_key(v))
            else {
                continue;
            };
            if let Some(&r_pos) = rank_idx.get(&target_val) {
                module.ddg_ranks[r_pos].edge_rank = DdgEdgeRank::Tier3GenLag {
                    min_lag: 1,
                    max_window,
                };
                claimed.insert(target_val);
                theta_lag_claimed[ti] = true;
                out.push(GenLagWitness {
                    target_value: target_val,
                    theta_node: thetas[ti].node,
                    plan: plan_ref,
                    var_slot,
                });
                break;
            }
        }
    }
}

fn pick_theta_hyperplane_value(
    module: &ZirModule,
    theta: &ThetaEntry,
    rank_idx: &FastHashMap<ValueId, usize>,
    claimed: &FastHashSet<ValueId>,
) -> Option<(ValueId, RegionId)> {
    for &ov in &theta.outputs {
        if !claimed.contains(&ov)
            && rank_idx.contains_key(&ov)
            && let Some(vdef) = module.values.get(ov)
        {
            return Some((ov, vdef.region));
        }
    }
    let body_reg = module.regions.get(theta.body)?;
    if body_reg.kind != RegionKind::ThetaBody {
        return None;
    }
    for &nid in &body_reg.nodes {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        if matches!(
            node.kind,
            NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return
        ) {
            continue;
        }
        for &ov in module.node_outputs(nid).unwrap_or(&[]) {
            if !claimed.contains(&ov)
                && rank_idx.contains_key(&ov)
                && let Some(vdef) = module.values.get(ov)
            {
                return Some((ov, vdef.region));
            }
        }
    }
    None
}

fn extract_hyperplane_witnesses(
    module: &mut ZirModule,
    thetas: &[ThetaEntry],
    rank_idx: &FastHashMap<ValueId, usize>,
    claimed: &mut FastHashSet<ValueId>,
    out: &mut Vec<HyperplaneWitness>,
) {
    for theta in thetas {
        let Some((target_value, region)) =
            pick_theta_hyperplane_value(module, theta, rank_idx, claimed)
        else {
            continue;
        };
        let Some(&r_pos) = rank_idx.get(&target_value) else {
            continue;
        };
        let schedule_id = u32::try_from(out.len()).unwrap_or(u32::MAX);
        let (normal, deps) = if theta.has_nested_theta {
            (vec![1, 1], vec![vec![1, 0], vec![0, 1], vec![1, 1]])
        } else {
            (vec![1], vec![vec![1]])
        };
        module.ddg_ranks[r_pos].edge_rank = DdgEdgeRank::Tier3Hyperplane { schedule_id };
        claimed.insert(target_value);
        out.push(HyperplaneWitness {
            schedule_id,
            target_value,
            region,
            normal,
            deps,
        });
    }
}

fn extract_wave_delay_witnesses(
    module: &mut ZirModule,
    rank_idx: &FastHashMap<ValueId, usize>,
    claimed: &mut FastHashSet<ValueId>,
    out: &mut Vec<WaveDelayWitness>,
) {
    let mut bindings: Vec<(ValueId, u16, u32, u32, u32)> = Vec::new();
    for (plan_index, plan) in module.stream_plans.iter().enumerate() {
        for (stage_id, stage) in plan.stages.iter().enumerate() {
            let min_delay = match &stage.kind {
                StreamStageKind::Delay { depth, .. } if *depth >= 1 => *depth,
                StreamStageKind::NestedFixFeedback { step_inc, .. } if *step_inc >= 1 => *step_inc,
                _ => continue,
            };
            let Some(reg) = module.regions.get(RegionId(stage.region_id)) else {
                continue;
            };
            let found = reg.nodes.iter().find_map(|&nid| {
                let kind = module.nodes.get(nid)?.kind;
                if matches!(
                    kind,
                    NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return
                ) {
                    return None;
                }
                module
                    .node_outputs(nid)?
                    .iter()
                    .copied()
                    .find(|v| !claimed.contains(v) && rank_idx.contains_key(v))
            });
            if let Some(tv) = found {
                claimed.insert(tv);
                bindings.push((
                    tv,
                    stage.scope.0,
                    min_delay,
                    plan_index as u32,
                    stage_id as u32,
                ));
            }
        }
    }
    for (target_value, delta_scope, min_delay, plan_index, stage_id) in bindings {
        if let Some(&r_pos) = rank_idx.get(&target_value) {
            module.ddg_ranks[r_pos].edge_rank = DdgEdgeRank::Tier3WaveDelay {
                delta_scope,
                min_delay,
            };
            out.push(WaveDelayWitness {
                target_value,
                plan_index,
                stage_id,
            });
        }
    }
}
