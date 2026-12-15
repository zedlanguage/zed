//! Backward dataflow slicer and projected-`Gamma` step cloner for counted
//! stream consumers in [`super::hoist`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;
use zed_zir::{
    IdSpan, Node, NodeId, NodeKind, Region, RegionId, RegionKind, ValueId, ValueOrigin, ZirModule,
};

use crate::inline_small_clone::{alloc_value_pub, push_child_regions};

use super::clone::{
    clone_single_node_full, collect_subtree_regions, push_value_slice, sanitize_cloned_fact,
};
use super::hoist::{ConsumerAccSlot, CountedStreamConsumer, ProjectedGammaPlan, RegionSlicePlan};

#[derive(Clone, Copy)]
pub(super) struct SliceCtx<'a> {
    pub(super) elem_vals: &'a [ValueId],
    pub(super) j_param: ValueId,
    pub(super) disallowed: &'a FastHashSet<ValueId>,
    pub(super) cons_subtree: &'a FastHashSet<RegionId>,
    pub(super) dead_guard_regs: [RegionId; 2],
}

#[expect(
    clippy::too_many_arguments,
    reason = "recursive backward dataflow slicer projects Gamma outputs/params and validates pure step cone"
)]
pub(super) fn build_region_slice_plan(
    module: &ZirModule,
    rid: RegionId,
    targets: &[ValueId],
    ctx: SliceCtx<'_>,
    depth: usize,
    uses_idx: &mut bool,
    captured_outer: &mut Vec<ValueId>,
    parent_captures: &mut Vec<ValueId>,
) -> Option<RegionSlicePlan> {
    if depth > 5 {
        return None;
    }
    let reg = module.regions.get(rid)?;
    let mut needed: FastHashSet<ValueId> = targets.iter().copied().collect();
    let mut live_nodes: FastHashSet<NodeId> = FastHashSet::default();
    let mut gammas: FastHashMap<NodeId, ProjectedGammaPlan> = FastHashMap::default();

    for &nid in reg.nodes.iter().rev() {
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        let keep_outputs: Vec<usize> = outs
            .iter()
            .enumerate()
            .filter_map(|(oi, ov)| {
                (needed.contains(ov) && !ctx.elem_vals.contains(ov)).then_some(oi)
            })
            .collect();
        if keep_outputs.is_empty() {
            continue;
        }
        live_nodes.insert(nid);
        if let NodeKind::Gamma { branches } = module.nodes.get(nid)?.kind {
            let plan = build_projected_gamma_plan(
                module,
                nid,
                branches,
                keep_outputs,
                ctx,
                depth,
                uses_idx,
                captured_outer,
                &mut needed,
            )?;
            gammas.insert(nid, plan);
        } else {
            inspect_nested_node_captures(module, nid, ctx, uses_idx, captured_outer, &mut needed)?;
            needed.extend(module.node_inputs(nid).unwrap_or(&[]).iter().copied());
        }
    }
    let used_param_indices = classify_needed_slice_values(
        module,
        rid,
        &reg.params,
        needed,
        ctx,
        uses_idx,
        captured_outer,
        parent_captures,
    )?;
    Some(RegionSlicePlan {
        live_nodes,
        gammas,
        used_param_indices,
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "classifies live backward-sliced values into params, outer captures, and aliases"
)]
fn classify_needed_slice_values(
    module: &ZirModule,
    rid: RegionId,
    reg_params: &[ValueId],
    needed: FastHashSet<ValueId>,
    ctx: SliceCtx<'_>,
    uses_idx: &mut bool,
    captured_outer: &mut Vec<ValueId>,
    parent_captures: &mut Vec<ValueId>,
) -> Option<Vec<usize>> {
    let mut used_param_indices = Vec::new();
    for v in needed {
        if ctx.elem_vals.contains(&v) {
            continue;
        }
        if ctx.disallowed.contains(&v) {
            return None;
        }
        if v == ctx.j_param {
            *uses_idx = true;
        }
        if let Some(pi) = reg_params.iter().position(|&p| p == v) {
            used_param_indices.push(pi);
        }
        let def_r = module.values.get(v)?.region;
        if ctx.dead_guard_regs.contains(&def_r) {
            return None;
        }
        if !ctx.cons_subtree.contains(&def_r) {
            if !captured_outer.contains(&v) {
                captured_outer.push(v);
            }
        } else if def_r != rid {
            parent_captures.push(v);
        }
    }
    used_param_indices.sort_unstable();
    Some(used_param_indices)
}

#[expect(
    clippy::too_many_arguments,
    reason = "projects Gamma branch slices and collects live forwarded inputs"
)]
fn build_projected_gamma_plan(
    module: &ZirModule,
    nid: NodeId,
    branches: IdSpan,
    keep_outputs: Vec<usize>,
    ctx: SliceCtx<'_>,
    depth: usize,
    uses_idx: &mut bool,
    captured_outer: &mut Vec<ValueId>,
    needed: &mut FastHashSet<ValueId>,
) -> Option<ProjectedGammaPlan> {
    let brs = module.gamma_branches(branches)?;
    let gins = module.node_inputs(nid)?;
    let mut keep_fwd_set: FastHashSet<usize> = FastHashSet::default();
    let mut branch_plans = Vec::with_capacity(brs.len());
    for &br in brs {
        let breg = module.regions.get(br)?;
        let br_targets: Vec<ValueId> = keep_outputs
            .iter()
            .filter_map(|&oi| breg.results.get(oi).copied())
            .collect();
        if br_targets.len() != keep_outputs.len() {
            return None;
        }
        let mut child_caps = Vec::new();
        let bp = build_region_slice_plan(
            module,
            br,
            &br_targets,
            ctx,
            depth + 1,
            uses_idx,
            captured_outer,
            &mut child_caps,
        )?;
        for &fi in &bp.used_param_indices {
            keep_fwd_set.insert(fi);
        }
        for cv in child_caps {
            needed.insert(cv);
        }
        branch_plans.push(bp);
    }
    let mut keep_fwds: Vec<usize> = keep_fwd_set.into_iter().collect();
    keep_fwds.sort_unstable();
    needed.insert(*gins.first()?);
    for &fi in &keep_fwds {
        needed.insert(*gins.get(1 + fi)?);
    }
    Some(ProjectedGammaPlan {
        keep_outputs,
        keep_fwds,
        branch_plans,
    })
}

fn inspect_nested_node_captures(
    module: &ZirModule,
    nid: NodeId,
    ctx: SliceCtx<'_>,
    uses_idx: &mut bool,
    captured_outer: &mut Vec<ValueId>,
    needed: &mut FastHashSet<ValueId>,
) -> Option<()> {
    let mut seeds = Vec::new();
    push_child_regions(module, module.nodes.get(nid)?.kind, &mut seeds);
    if seeds.is_empty() {
        return Some(());
    }
    let mut nested = FastHashSet::default();
    for s in seeds {
        nested.extend(collect_subtree_regions(module, s));
    }
    for &crid in &nested {
        let creg = module.regions.get(crid)?;
        for &v in creg.results.iter().chain(
            creg.nodes
                .iter()
                .flat_map(|&cn| module.node_inputs(cn).unwrap_or(&[])),
        ) {
            if ctx.elem_vals.contains(&v) {
                needed.insert(v);
                continue;
            }
            if ctx.disallowed.contains(&v) {
                return None;
            }
            if v == ctx.j_param {
                *uses_idx = true;
            }
            let def_r = module.values.get(v)?.region;
            if ctx.dead_guard_regs.contains(&def_r) {
                return None;
            }
            if !nested.contains(&def_r) {
                if ctx.cons_subtree.contains(&def_r) {
                    needed.insert(v);
                } else if !captured_outer.contains(&v) {
                    captured_outer.push(v);
                }
            }
        }
    }
    Some(())
}

/// Clones the live backward slice of `cons.cons_body` into `dst_rid` at an
/// `ArrayPush` site, binding element reads to `yielded_elem` and accumulators
/// to `cur_accs`.
pub(super) fn clone_consumer_step_slice(
    module: &mut ZirModule,
    dst_rid: RegionId,
    cons: &CountedStreamConsumer,
    yielded_elem: ValueId,
    cur_accs: &[ValueId],
    cur_stream_idx: Option<ValueId>,
) -> Option<(Vec<NodeId>, Vec<ValueId>)> {
    let mut val_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for &ev in &cons.elem_vals {
        val_map.insert(ev, yielded_elem);
    }
    for (slot, &ca) in cons.acc_slots.iter().zip(cur_accs.iter()) {
        val_map.insert(slot.body_param, ca);
    }
    if let Some(iv) = cur_stream_idx {
        val_map.insert(cons.j_param, iv);
    }
    for &(inv_p, outer_v) in &cons.invariant_param_map {
        val_map.insert(inv_p, outer_v);
    }
    let targets: Vec<ValueId> = cons.acc_slots.iter().map(|s| s.body_next).collect();
    clone_sliced_region_nodes(
        module,
        cons.cons_body,
        dst_rid,
        &cons.slice_plan,
        &targets,
        &mut val_map,
    )
}

fn clone_sliced_region_nodes(
    module: &mut ZirModule,
    src_rid: RegionId,
    dst_rid: RegionId,
    plan: &RegionSlicePlan,
    target_results: &[ValueId],
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> Option<(Vec<NodeId>, Vec<ValueId>)> {
    let src_nodes = module.regions.get(src_rid)?.nodes.clone();
    let mut created = Vec::new();
    for src_nid in src_nodes {
        if !plan.live_nodes.contains(&src_nid) {
            continue;
        }
        if let Some(gplan) = plan.gammas.get(&src_nid) {
            created.push(clone_projected_gamma(
                module, src_nid, dst_rid, gplan, val_map,
            )?);
        } else {
            created.push(clone_single_node_full(module, src_nid, dst_rid, val_map)?);
        }
    }
    let mapped_res: Vec<ValueId> = target_results
        .iter()
        .map(|v| val_map.get(v).copied().unwrap_or(*v))
        .collect();
    Some((created, mapped_res))
}

fn clone_projected_gamma_branch(
    module: &mut ZirModule,
    src_br: RegionId,
    gplan: &ProjectedGammaPlan,
    br_plan: &RegionSlicePlan,
    val_map: &FastHashMap<ValueId, ValueId>,
) -> Option<RegionId> {
    let (b_params, b_res) = {
        let r = module.regions.get(src_br)?;
        (r.params.clone(), r.results.clone())
    };
    let new_br = module.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let mut local_map = val_map.clone();
    let mut new_params = Vec::with_capacity(gplan.keep_fwds.len());
    for (pos, &fi) in gplan.keep_fwds.iter().enumerate() {
        let old_p = *b_params.get(fi)?;
        let fact = sanitize_cloned_fact(module.edge_fact(old_p));
        let name = module.values.get(old_p).and_then(|d| d.name);
        let fresh_p = alloc_value_pub(
            module,
            new_br,
            ValueOrigin::RegionParam {
                region: new_br,
                index: u32::try_from(pos).unwrap_or(0),
            },
            name,
            fact,
        );
        local_map.insert(old_p, fresh_p);
        new_params.push(fresh_p);
    }
    let br_targets: Vec<ValueId> = gplan
        .keep_outputs
        .iter()
        .filter_map(|&oi| b_res.get(oi).copied())
        .collect();
    let (nodes, results) =
        clone_sliced_region_nodes(module, src_br, new_br, br_plan, &br_targets, &mut local_map)?;
    if let Some(r) = module.regions.get_mut(new_br) {
        r.params = new_params;
        r.nodes = nodes;
        r.results = results;
    }
    Some(new_br)
}

pub(super) fn clone_projected_gamma(
    module: &mut ZirModule,
    src_nid: NodeId,
    dst_rid: RegionId,
    gplan: &ProjectedGammaPlan,
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> Option<NodeId> {
    let NodeKind::Gamma { branches } = module.nodes.get(src_nid)?.kind else {
        return None;
    };
    let span = module.node_span(src_nid).unwrap_or_else(Span::synthetic);
    let src_brs: Vec<RegionId> = module.gamma_branches(branches)?.to_vec();
    let src_ins: Vec<ValueId> = module.node_inputs(src_nid)?.to_vec();
    let src_outs: Vec<ValueId> = module.node_outputs(src_nid)?.to_vec();

    let mut mapped_ins = Vec::with_capacity(1 + gplan.keep_fwds.len());
    mapped_ins.push(val_map.get(&src_ins[0]).copied().unwrap_or(src_ins[0]));
    for &fi in &gplan.keep_fwds {
        let fv = *src_ins.get(1 + fi)?;
        mapped_ins.push(val_map.get(&fv).copied().unwrap_or(fv));
    }
    let mut new_brs = Vec::with_capacity(src_brs.len());
    for (&src_br, br_plan) in src_brs.iter().zip(gplan.branch_plans.iter()) {
        new_brs.push(clone_projected_gamma_branch(
            module, src_br, gplan, br_plan, val_map,
        )?);
    }
    let br_start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    module.region_pool.extend_from_slice(&new_brs);
    let in_span = push_value_slice(module, &mapped_ins);
    let new_nid = module.nodes.push(Node {
        region: dst_rid,
        kind: NodeKind::Gamma {
            branches: IdSpan::new(br_start, u32::try_from(new_brs.len()).unwrap_or(0)),
        },
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);

    let mut new_outs = Vec::with_capacity(gplan.keep_outputs.len());
    for (pos, &oi) in gplan.keep_outputs.iter().enumerate() {
        let old_out = *src_outs.get(oi)?;
        let fact = sanitize_cloned_fact(module.edge_fact(old_out));
        let name = module.values.get(old_out).and_then(|d| d.name);
        let fresh_out = alloc_value_pub(
            module,
            dst_rid,
            ValueOrigin::NodeOutput {
                node: new_nid,
                index: u32::try_from(pos).unwrap_or(0),
            },
            name,
            fact,
        );
        val_map.insert(old_out, fresh_out);
        new_outs.push(fresh_out);
    }
    let out_span = push_value_slice(module, &new_outs);
    if let Some(n) = module.nodes.get_mut(new_nid) {
        n.outputs = out_span;
    }
    Some(new_nid)
}

pub(super) fn slice_with_internal_state_closure(
    module: &ZirModule,
    cons_body: RegionId,
    breg: &zed_zir::Region,
    mutated_internal: &FastHashMap<usize, ValueId>,
    ctx: SliceCtx<'_>,
    acc_slots: &mut Vec<ConsumerAccSlot>,
) -> Option<(RegionSlicePlan, bool, Vec<ValueId>)> {
    let mut promoted: FastHashSet<usize> = FastHashSet::default();
    loop {
        let targets: Vec<ValueId> = acc_slots.iter().map(|s| s.body_next).collect();
        let (mut uses_idx, mut captured_outer, mut parent_caps) = (false, Vec::new(), Vec::new());
        let plan = build_region_slice_plan(
            module,
            cons_body,
            &targets,
            ctx,
            0,
            &mut uses_idx,
            &mut captured_outer,
            &mut parent_caps,
        )?;
        let mut added = false;
        for &slot_idx in &plan.used_param_indices {
            if let Some(&init_val) = mutated_internal.get(&slot_idx)
                && promoted.insert(slot_idx)
            {
                let body_param = breg.params[slot_idx];
                acc_slots.push(ConsumerAccSlot {
                    init_val,
                    body_param,
                    body_next: breg.results[1 + slot_idx],
                    caller_out: None,
                    fact: sanitize_cloned_fact(module.edge_fact(body_param)),
                });
                added = true;
            }
        }
        if !added {
            return Some((plan, uses_idx, captured_outer));
        }
    }
}
