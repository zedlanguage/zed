//! Dead closure capture pruning, dead specialized-helper closure-parameter
//! pruning, and dead `Lambda`/factory elimination for [`crate::closure_defunc`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_ds::Id;
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::closure_defunc::ClosureDefuncStats;
use crate::closure_defunc::clone::{push_child_regions, push_value_pool};
use crate::closure_defunc::plan::{FactoryInfo, HelperSpecPlan};
use crate::closure_defunc::prune_helpers::prune_helper_unused_fn_params;

/// Iteratively prunes unused closure captures, unused specialized-helper
/// closure params, unused `Gamma`/`Theta` slots, dead `NodeKind::Lambda`
/// allocations, and dead pure factory calls.
pub(crate) fn prune_dead_closures(
    module: &mut ZirModule,
    factories: &BTreeMap<FuncId, FactoryInfo>,
    helper_specs: &BTreeMap<FuncId, HelperSpecPlan>,
    in_crypto: &[bool],
    stats: &mut ClosureDefuncStats,
) {
    for _ in 0..8 {
        let uses = count_value_uses(module);
        let mut changed = prune_helper_unused_fn_params(module, helper_specs, &uses);
        let region_count = module.regions.len();
        for r_idx in 0..region_count {
            let rid = RegionId(r_idx as u32);
            if *in_crypto.get(r_idx).unwrap_or(&true) {
                continue;
            }
            changed |= prune_region_dead_nodes(module, rid, factories, &uses, stats);
        }
        if !changed {
            break;
        }
    }
}

fn count_value_uses(module: &ZirModule) -> Vec<u32> {
    let mut uses = vec![0u32; module.values.len()];
    let mut visited = vec![false; module.regions.len()];
    let mut stack: Vec<RegionId> = module
        .funcs
        .iter_enumerated()
        .map(|(_, f)| f.body)
        .collect();
    let mut children = Vec::new();

    while let Some(rid) = stack.pop() {
        let ridx = rid.index();
        if ridx >= visited.len() || visited[ridx] {
            continue;
        }
        visited[ridx] = true;
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &rv in &reg.results {
            let _ = uses.get_mut(rv.index()).map(|c| *c = c.saturating_add(1));
        }
        for &nid in &reg.nodes {
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                let _ = uses.get_mut(iv.index()).map(|c| *c = c.saturating_add(1));
            }
            if let Some(node) = module.nodes.get(nid) {
                children.clear();
                push_child_regions(module, node.kind, &mut children);
                stack.extend_from_slice(&children);
            }
        }
    }
    uses
}

fn prune_region_dead_nodes(
    module: &mut ZirModule,
    rid: RegionId,
    factories: &BTreeMap<FuncId, FactoryInfo>,
    uses: &[u32],
    stats: &mut ClosureDefuncStats,
) -> bool {
    let Some(nodes) = module.regions.get(rid).map(|r| r.nodes.clone()) else {
        return false;
    };
    let mut changed = false;
    let mut keep_nodes = Vec::with_capacity(nodes.len());

    for nid in nodes {
        let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        match kind {
            NodeKind::Lambda {
                body, param_count, ..
            } => {
                let out_uses = single_output_uses(module, nid, uses);
                if out_uses == 0 {
                    stats.lambdas_eliminated += 1;
                    changed = true;
                    continue;
                }
                changed |= prune_lambda_captures(module, nid, body, param_count as usize, uses);
                keep_nodes.push(nid);
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } if factories.contains_key(&fid) => {
                let out_uses = single_output_uses(module, nid, uses);
                if out_uses == 0 {
                    stats.factories_eliminated += 1;
                    changed = true;
                    continue;
                }
                keep_nodes.push(nid);
            }
            NodeKind::Theta { body } => {
                changed |= prune_theta_unused_invariant(module, nid, body, uses);
                keep_nodes.push(nid);
            }
            NodeKind::Gamma { branches } => {
                changed |= prune_gamma_unused_slots(module, nid, branches, uses);
                keep_nodes.push(nid);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                changed |= prune_else_unused_inputs(module, nid, body, arms, default_arm, uses);
                keep_nodes.push(nid);
            }
            _ => keep_nodes.push(nid),
        }
    }

    let _ = module.regions.get_mut(rid).map(|r| r.nodes = keep_nodes);
    changed
}

fn single_output_uses(module: &ZirModule, nid: NodeId, uses: &[u32]) -> u32 {
    module
        .node_outputs(nid)
        .and_then(|o| o.first())
        .and_then(|v| uses.get(v.index()).copied())
        .unwrap_or(1)
}

pub(crate) fn reindex_region_params(module: &mut ZirModule, rid: RegionId) {
    let params = module
        .regions
        .get(rid)
        .map(|r| r.params.clone())
        .unwrap_or_default();
    for (idx, pvid) in params.into_iter().enumerate() {
        if let Some(def) = module.values.get_mut(pvid) {
            def.origin = ValueOrigin::RegionParam {
                region: rid,
                index: idx as u32,
            };
        }
    }
}

fn reindex_node_outputs(module: &mut ZirModule, nid: NodeId, new_outs: &[ValueId]) {
    let out_span = push_value_pool(module, new_outs);
    let _ = module.nodes.get_mut(nid).map(|n| n.outputs = out_span);
    for (idx, &ovid) in new_outs.iter().enumerate() {
        if let Some(def) = module.values.get_mut(ovid) {
            def.origin = ValueOrigin::NodeOutput {
                node: nid,
                index: idx as u32,
            };
        }
    }
}

fn prune_lambda_captures(
    module: &mut ZirModule,
    nid: NodeId,
    body: RegionId,
    param_count: usize,
    uses: &[u32],
) -> bool {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let Some(body_params) = module.regions.get(body).map(|r| r.params.clone()) else {
        return false;
    };
    let mut keep_in = Vec::with_capacity(inputs.len());
    let mut keep_params = body_params[..param_count.min(body_params.len())].to_vec();
    let mut pruned = false;

    for (i, &in_v) in inputs.iter().enumerate() {
        let Some(&pvid) = body_params.get(param_count + i) else {
            keep_in.push(in_v);
            continue;
        };
        let is_fn_ty = module
            .edge_fact(in_v)
            .is_some_and(|f| matches!(f.ty, zed_zir::ZirType::Function { .. }));
        if is_fn_ty && uses.get(pvid.index()).copied().unwrap_or(1) == 0 {
            pruned = true;
        } else {
            keep_in.push(in_v);
            keep_params.push(pvid);
        }
    }
    if !pruned {
        return false;
    }
    let in_span = push_value_pool(module, &keep_in);
    let _ = module.nodes.get_mut(nid).map(|n| n.inputs = in_span);
    let _ = module.regions.get_mut(body).map(|r| r.params = keep_params);
    reindex_region_params(module, body);
    true
}

fn prune_theta_unused_invariant(
    module: &mut ZirModule,
    nid: NodeId,
    body: RegionId,
    uses: &[u32],
) -> bool {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some((b_params, b_results)) = module
        .regions
        .get(body)
        .map(|r| (r.params.clone(), r.results.clone()))
    else {
        return false;
    };
    if b_results.len() != inputs.len() + 1 || outputs.len() != inputs.len() {
        return false;
    }
    let mut keep_in = Vec::with_capacity(inputs.len());
    let mut keep_out = Vec::with_capacity(outputs.len());
    let mut keep_params = Vec::with_capacity(b_params.len());
    let mut keep_results = vec![b_results[0]];
    let mut pruned = false;

    for i in 0..inputs.len() {
        let in_v = inputs[i];
        let out_v = outputs[i];
        let p_v = b_params[i];
        let r_v = b_results[i + 1];
        let is_fn_ty = module
            .edge_fact(in_v)
            .is_some_and(|f| matches!(f.ty, zed_zir::ZirType::Function { .. }));
        let inv_only_self = r_v == p_v && uses.get(p_v.index()).copied().unwrap_or(2) == 1;
        let out_dead = uses.get(out_v.index()).copied().unwrap_or(1) == 0;
        if is_fn_ty && inv_only_self && out_dead {
            pruned = true;
        } else {
            keep_in.push(in_v);
            keep_out.push(out_v);
            keep_params.push(p_v);
            keep_results.push(r_v);
        }
    }
    if !pruned {
        return false;
    }
    let in_span = push_value_pool(module, &keep_in);
    let _ = module.nodes.get_mut(nid).map(|n| n.inputs = in_span);
    reindex_node_outputs(module, nid, &keep_out);
    let _ = module.regions.get_mut(body).map(|r| {
        r.params = keep_params;
        r.results = keep_results;
    });
    reindex_region_params(module, body);
    true
}

fn prune_gamma_unused_slots(
    module: &mut ZirModule,
    nid: NodeId,
    branches: zed_zir::IdSpan,
    uses: &[u32],
) -> bool {
    let br_ids = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
    if br_ids.is_empty() {
        return false;
    }
    let mut changed = prune_gamma_unused_inputs(module, nid, &br_ids, uses);
    changed |= prune_gamma_unused_outputs(module, nid, &br_ids, uses);
    changed
}

fn prune_gamma_unused_inputs(
    module: &mut ZirModule,
    nid: NodeId,
    br_ids: &[RegionId],
    uses: &[u32],
) -> bool {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    if inputs.len() <= 1 {
        return false;
    }
    let fwd_len = inputs.len() - 1;
    let mut keep_mask = vec![true; fwd_len];
    let mut pruned = false;
    for i in 0..fwd_len {
        let in_v = inputs[1 + i];
        let is_fn_ty = module
            .edge_fact(in_v)
            .is_some_and(|f| matches!(f.ty, zed_zir::ZirType::Function { .. }));
        let all_unused = br_ids.iter().all(|&br| {
            module
                .regions
                .get(br)
                .and_then(|r| r.params.get(i))
                .is_some_and(|pv| uses.get(pv.index()).copied().unwrap_or(1) == 0)
        });
        if is_fn_ty && all_unused {
            keep_mask[i] = false;
            pruned = true;
        }
    }
    if !pruned {
        return false;
    }
    let mut keep_in = vec![inputs[0]];
    for (i, &keep) in keep_mask.iter().enumerate() {
        if keep {
            keep_in.push(inputs[1 + i]);
        }
    }
    let in_span = push_value_pool(module, &keep_in);
    let _ = module.nodes.get_mut(nid).map(|n| n.inputs = in_span);
    for &br in br_ids {
        if let Some(reg) = module.regions.get_mut(br) {
            let mut kp = Vec::with_capacity(reg.params.len());
            for (i, &p) in reg.params.iter().enumerate() {
                if keep_mask.get(i).copied().unwrap_or(true) {
                    kp.push(p);
                }
            }
            reg.params = kp;
        }
        reindex_region_params(module, br);
    }
    true
}

fn prune_gamma_unused_outputs(
    module: &mut ZirModule,
    nid: NodeId,
    br_ids: &[RegionId],
    uses: &[u32],
) -> bool {
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    if outputs.len() <= 1 {
        return false;
    }
    let mut keep_mask = vec![true; outputs.len()];
    let mut pruned = false;
    for (j, &ov) in outputs.iter().enumerate() {
        let is_fn_ty = module
            .edge_fact(ov)
            .is_some_and(|f| matches!(f.ty, zed_zir::ZirType::Function { .. }));
        if is_fn_ty && uses.get(ov.index()).copied().unwrap_or(1) == 0 {
            keep_mask[j] = false;
            pruned = true;
        }
    }
    if !pruned || keep_mask.iter().all(|&k| !k) {
        return false;
    }
    let keep_outs: Vec<ValueId> = outputs
        .iter()
        .enumerate()
        .filter_map(|(j, &v)| keep_mask[j].then_some(v))
        .collect();
    reindex_node_outputs(module, nid, &keep_outs);
    for &br in br_ids {
        if let Some(reg) = module.regions.get_mut(br) {
            let mut kr = Vec::with_capacity(reg.results.len());
            for (j, &r) in reg.results.iter().enumerate() {
                if keep_mask.get(j).copied().unwrap_or(true) {
                    kr.push(r);
                }
            }
            reg.results = kr;
        }
    }
    true
}

fn prune_else_unused_inputs(
    module: &mut ZirModule,
    nid: NodeId,
    body: RegionId,
    arms: zed_zir::IdSpan,
    default_arm: Option<RegionId>,
    uses: &[u32],
) -> bool {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    if inputs.is_empty() {
        return false;
    }
    let mut children = vec![body];
    for arm in module.else_arms(arms).unwrap_or(&[]) {
        children.push(arm.handler);
    }
    if let Some(def_r) = default_arm {
        children.push(def_r);
    }
    let mut keep_mask = vec![true; inputs.len()];
    let mut pruned = false;
    for (i, &in_v) in inputs.iter().enumerate() {
        let is_fn_ty = module
            .edge_fact(in_v)
            .is_some_and(|f| matches!(f.ty, zed_zir::ZirType::Function { .. }));
        let all_unused = children.iter().all(|&cr| {
            let offset = usize::from(cr != body);
            module
                .regions
                .get(cr)
                .and_then(|r| r.params.get(offset + i))
                .is_some_and(|pv| uses.get(pv.index()).copied().unwrap_or(1) == 0)
        });
        if is_fn_ty && all_unused {
            keep_mask[i] = false;
            pruned = true;
        }
    }
    if !pruned {
        return false;
    }
    let keep_in: Vec<ValueId> = inputs
        .iter()
        .enumerate()
        .filter_map(|(i, &v)| keep_mask[i].then_some(v))
        .collect();
    let in_span = push_value_pool(module, &keep_in);
    let _ = module.nodes.get_mut(nid).map(|n| n.inputs = in_span);
    for cr in children {
        let offset = usize::from(cr != body);
        if let Some(reg) = module.regions.get_mut(cr) {
            let mut kp = Vec::with_capacity(reg.params.len());
            for (i, &p) in reg.params.iter().enumerate() {
                if i < offset || keep_mask.get(i - offset).copied().unwrap_or(true) {
                    kp.push(p);
                }
            }
            reg.params = kp;
        }
        reindex_region_params(module, cr);
    }
    true
}
