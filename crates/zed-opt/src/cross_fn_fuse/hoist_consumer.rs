//! Counted `0..mid.len` stream-consumer body matcher backing [`super::hoist`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use super::clone::{collect_subtree_regions, const_i64_of, sanitize_cloned_fact};
use super::hoist::{
    ConsumerAccSlot, CountedStreamConsumer, find_sole_theta_only, region_has_only_consts,
    subtree_is_pure_no_load_param, subtree_may_fail,
};
use super::hoist_range::{
    elem_type_cannot_trigger_else, equal_init_vals, match_consumer_pre_guard,
    verify_mid_inside_cons_body,
};
use super::hoist_slice::{SliceCtx, slice_with_internal_state_closure};

struct ConsumerGuardHeader<'a> {
    cand_nid: NodeId,
    pre_len_node: NodeId,
    pre_cmp_node: NodeId,
    len_pre: ValueId,
    g_fwd: &'a [ValueId],
    g_outs: &'a [ValueId],
    br_zero: RegionId,
    br_run: RegionId,
    cons_theta: NodeId,
    cons_body: RegionId,
}

struct InvariantSlotSummary {
    mid_aliases: FastHashSet<ValueId>,
    len_aliases: FastHashSet<ValueId>,
    invariant_param_map: Vec<(ValueId, ValueId)>,
    mutated_internal: FastHashMap<usize, ValueId>,
    disallowed_mutated: Vec<ValueId>,
}

pub(super) fn match_counted_stream_consumer(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    rid: RegionId,
    mid: ValueId,
    cand_nid: NodeId,
    pure_funcs: &[bool],
) -> Option<CountedStreamConsumer> {
    let NodeKind::Gamma { branches } = module.nodes.get(cand_nid)?.kind else {
        return None;
    };
    let brs = module.gamma_branches(branches)?;
    let g_ins = module.node_inputs(cand_nid)?;
    let g_outs = module.node_outputs(cand_nid)?;
    let &[br_zero, br_run] = brs else { return None };
    let (pre_len_node, pre_cmp_node, len_pre) =
        match_consumer_pre_guard(module, rid, mid, *g_ins.first()?)?;
    let (cons_theta, cons_body) = find_sole_theta_only(module, br_run)?;
    if !region_has_only_consts(module, br_zero)
        || !subtree_is_pure_no_load_param(module, cons_body, pure_funcs)
    {
        return None;
    }
    let hdr = ConsumerGuardHeader {
        cand_nid,
        pre_len_node,
        pre_cmp_node,
        len_pre,
        g_fwd: &g_ins[1..],
        g_outs,
        br_zero,
        br_run,
        cons_theta,
        cons_body,
    };
    extract_consumer_from_theta(module, uses, mid, &hdr)
}

fn extract_consumer_from_theta(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    mid: ValueId,
    hdr: &ConsumerGuardHeader<'_>,
) -> Option<CountedStreamConsumer> {
    let (zreg, rreg, breg) = (
        module.regions.get(hdr.br_zero)?,
        module.regions.get(hdr.br_run)?,
        module.regions.get(hdr.cons_body)?,
    );
    let (t_ins, t_outs) = (
        module.node_inputs(hdr.cons_theta)?,
        module.node_outputs(hdr.cons_theta)?,
    );
    if t_ins.len() < 2 || breg.params.len() != t_ins.len() || breg.results.len() != 1 + t_ins.len()
    {
        return None;
    }
    let res_br = |reg: &zed_zir::Region, v: ValueId| -> ValueId {
        reg.params
            .iter()
            .position(|&p| p == v)
            .and_then(|fi| hdr.g_fwd.get(fi).copied())
            .unwrap_or(v)
    };
    if const_i64_of(module, res_br(rreg, t_ins[0])) != Some(0) {
        return None;
    }
    let (mut acc_slots, mut live_t_slots) = (Vec::new(), FastHashSet::default());
    for (g_slot, &g_out) in hdr.g_outs.iter().enumerate() {
        if uses.get(&g_out).copied().unwrap_or(0) == 0 {
            continue;
        }
        let init_z = res_br(zreg, *zreg.results.get(g_slot)?);
        let rv = *rreg.results.get(g_slot)?;
        let t_slot = t_outs.iter().position(|&o| o == rv)?;
        let dead_init = module
            .values
            .get(init_z)
            .is_none_or(|d| d.region == hdr.br_zero || d.region == hdr.br_run);
        if t_slot == 0
            || !live_t_slots.insert(t_slot)
            || dead_init
            || !equal_init_vals(module, init_z, res_br(rreg, t_ins[t_slot]))
        {
            return None;
        }
        acc_slots.push(ConsumerAccSlot {
            init_val: init_z,
            body_param: breg.params[t_slot],
            body_next: breg.results[1 + t_slot],
            caller_out: Some(g_out),
            fact: sanitize_cloned_fact(module.edge_fact(breg.params[t_slot])),
        });
    }
    (!acc_slots.is_empty())
        .then(|| build_consumer_body_plan(module, mid, hdr, rreg, &live_t_slots, acc_slots))
        .flatten()
}

fn slot_is_loop_invariant(
    module: &ZirModule,
    rid: RegionId,
    param_v: ValueId,
    next_v: ValueId,
    depth: usize,
) -> bool {
    if param_v == next_v || depth >= 4 {
        return param_v == next_v;
    }
    let Some(ValueOrigin::NodeOutput { node: gn, index }) =
        module.values.get(next_v).map(|d| d.origin)
    else {
        return false;
    };
    let Some(NodeKind::Gamma { branches }) = module
        .nodes
        .get(gn)
        .filter(|n| n.region == rid)
        .map(|n| n.kind)
    else {
        return false;
    };
    let (Some(brs), Some(gins)) = (module.gamma_branches(branches), module.node_inputs(gn)) else {
        return false;
    };
    let Some(fi) = gins
        .get(1..)
        .and_then(|f| f.iter().position(|&v| v == param_v))
    else {
        return false;
    };
    !brs.is_empty()
        && brs.iter().all(|&br| {
            module.regions.get(br).is_some_and(|r| {
                r.params
                    .get(fi)
                    .zip(r.results.get(index as usize))
                    .is_some_and(|(&bp, &res)| {
                        slot_is_loop_invariant(module, br, bp, res, depth + 1)
                    })
            })
        })
}

fn classify_theta_invariant_slots(
    module: &ZirModule,
    mid: ValueId,
    hdr: &ConsumerGuardHeader<'_>,
    rreg: &zed_zir::Region,
    breg: &zed_zir::Region,
    live_t_slots: &FastHashSet<usize>,
) -> Option<InvariantSlotSummary> {
    let t_ins = module.node_inputs(hdr.cons_theta)?;
    let mut mid_aliases: FastHashSet<ValueId> = [mid].into_iter().collect();
    let mut len_aliases: FastHashSet<ValueId> = [hdr.len_pre].into_iter().collect();
    let mut invariant_param_map = Vec::new();
    let mut mutated_internal: FastHashMap<usize, ValueId> = FastHashMap::default();
    let mut disallowed_mutated = Vec::new();
    for s in 1..t_ins.len() {
        if live_t_slots.contains(&s) {
            continue;
        }
        let outer_v = rreg
            .params
            .iter()
            .position(|&p| p == t_ins[s])
            .and_then(|fi| hdr.g_fwd.get(fi).copied())
            .unwrap_or(t_ins[s]);
        let body_param = breg.params[s];
        let is_invariant =
            slot_is_loop_invariant(module, hdr.cons_body, body_param, breg.results[1 + s], 0);
        if outer_v == mid || outer_v == hdr.len_pre {
            if !is_invariant {
                return None;
            }
            let target = if outer_v == mid {
                &mut mid_aliases
            } else {
                &mut len_aliases
            };
            target.insert(body_param);
        } else if matches!(module.values.get(outer_v)?.region, r if r == hdr.br_run || r == hdr.br_zero)
        {
            disallowed_mutated.push(body_param);
        } else if is_invariant {
            invariant_param_map.push((body_param, outer_v));
        } else {
            mutated_internal.insert(s, outer_v);
        }
    }
    Some(InvariantSlotSummary {
        mid_aliases,
        len_aliases,
        invariant_param_map,
        mutated_internal,
        disallowed_mutated,
    })
}

fn build_consumer_body_plan(
    module: &ZirModule,
    mid: ValueId,
    hdr: &ConsumerGuardHeader<'_>,
    rreg: &zed_zir::Region,
    live_t_slots: &FastHashSet<usize>,
    mut acc_slots: Vec<ConsumerAccSlot>,
) -> Option<CountedStreamConsumer> {
    let breg = module.regions.get(hdr.cons_body)?;
    let j_param = breg.params[0];
    let inv = classify_theta_invariant_slots(module, mid, hdr, rreg, breg, live_t_slots)?;
    if !verify_step_one_lt_len(
        module,
        hdr.cons_body,
        j_param,
        &inv.mid_aliases,
        &inv.len_aliases,
        (breg.results[0], breg.results[1]),
        0,
    ) {
        return None;
    }
    let (elem_vals, allowed_mid_nodes) =
        collect_body_elem_reads(module, hdr.cons_body, mid, j_param, &inv.mid_aliases)?;
    if !verify_mid_inside_cons_body(module, hdr.cons_body, &inv.mid_aliases, &allowed_mid_nodes) {
        return None;
    }
    let cons_subtree: FastHashSet<RegionId> = collect_subtree_regions(module, hdr.cons_body)
        .into_iter()
        .collect();
    let mut disallowed = inv.mid_aliases;
    disallowed.extend(inv.len_aliases.into_iter().chain(inv.disallowed_mutated));
    let (slice_plan, uses_idx, captured_outer_vals) = slice_with_internal_state_closure(
        module,
        hdr.cons_body,
        breg,
        &inv.mutated_internal,
        SliceCtx {
            elem_vals: &elem_vals,
            j_param,
            disallowed: &disallowed,
            cons_subtree: &cons_subtree,
            dead_guard_regs: [hdr.br_zero, hdr.br_run],
        },
        &mut acc_slots,
    )?;
    let may_fail = subtree_may_fail(
        module,
        hdr.cons_body,
        Some(&allowed_mid_nodes),
        Some(&slice_plan.live_nodes),
    );
    Some(CountedStreamConsumer {
        outer_node: hdr.cand_nid,
        pre_len_node: hdr.pre_len_node,
        pre_cmp_node: hdr.pre_cmp_node,
        cons_body: hdr.cons_body,
        j_param,
        uses_idx,
        elem_vals,
        invariant_param_map: inv.invariant_param_map,
        acc_slots,
        slice_plan,
        captured_outer_vals,
        may_fail,
    })
}

pub(super) fn verify_step_one_lt_len(
    module: &ZirModule,
    rid: RegionId,
    j_val: ValueId,
    mid_aliases: &FastHashSet<ValueId>,
    len_aliases: &FastHashSet<ValueId>,
    (cont_val, next_j_val): (ValueId, ValueId),
    depth: usize,
) -> bool {
    if depth > 4 {
        return false;
    }
    let is_j_plus_1 = |v: ValueId| -> bool {
        let Some(ValueOrigin::NodeOutput { node, index: 0 }) =
            module.values.get(v).map(|d| d.origin)
        else {
            return false;
        };
        let ins = module.node_inputs(node).unwrap_or(&[]);
        module.nodes.get(node).map(|n| (n.region, n.kind))
            == Some((rid, NodeKind::Prim(PrimOp::Add)))
            && ins.len() == 2
            && ((ins[0] == j_val && const_i64_of(module, ins[1]) == Some(1))
                || (ins[1] == j_val && const_i64_of(module, ins[0]) == Some(1)))
    };
    let is_valid_len = |v: ValueId| -> bool {
        len_aliases.contains(&v)
            || module.values.get(v).is_some_and(|d| match d.origin {
                ValueOrigin::NodeOutput { node, index: 0 } => {
                    module.nodes.get(node).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::ArrayLen))
                        && module
                            .node_inputs(node)
                            .is_some_and(|i| i.len() == 1 && mid_aliases.contains(&i[0]))
                }
                _ => false,
            })
    };
    if is_j_plus_1(next_j_val)
        && let Some(ValueOrigin::NodeOutput { node: cn, index: 0 }) =
            module.values.get(cont_val).map(|d| d.origin)
        && module.nodes.get(cn).map(|n| (n.region, n.kind))
            == Some((rid, NodeKind::Prim(PrimOp::Lt)))
        && let Some([lhs, rhs]) = module
            .node_inputs(cn)
            .and_then(|i| <[ValueId; 2]>::try_from(i).ok())
        && is_j_plus_1(lhs)
        && is_valid_len(rhs)
    {
        return true;
    }
    verify_gamma_step_lt(
        module,
        rid,
        j_val,
        mid_aliases,
        len_aliases,
        (cont_val, next_j_val),
        depth,
        is_valid_len,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "verifies step-by-1 termination across both branches of a where-filter Gamma"
)]
fn verify_gamma_step_lt(
    module: &ZirModule,
    rid: RegionId,
    j_val: ValueId,
    mid_aliases: &FastHashSet<ValueId>,
    len_aliases: &FastHashSet<ValueId>,
    (cont_val, next_j_val): (ValueId, ValueId),
    depth: usize,
    is_valid_len: impl Fn(ValueId) -> bool,
) -> bool {
    let Some(ValueOrigin::NodeOutput {
        node: gn0,
        index: 0,
    }) = module.values.get(cont_val).map(|d| d.origin)
    else {
        return false;
    };
    if module.values.get(next_j_val).map(|d| d.origin)
        != Some(ValueOrigin::NodeOutput {
            node: gn0,
            index: 1,
        })
        || module.nodes.get(gn0).map(|n| n.region) != Some(rid)
    {
        return false;
    }
    let Some(NodeKind::Gamma { branches }) = module.nodes.get(gn0).map(|n| n.kind) else {
        return false;
    };
    let (Some(brs), Some(gins)) = (module.gamma_branches(branches), module.node_inputs(gn0)) else {
        return false;
    };
    let Some(fwd_j) = gins
        .get(1..)
        .and_then(|f| f.iter().position(|&v| v == j_val))
    else {
        return false;
    };
    brs.len() == 2
        && brs.iter().all(|&br| {
            let Some(breg) = module.regions.get(br) else {
                return false;
            };
            let mut sub_mid = mid_aliases.clone();
            let mut sub_len = len_aliases.clone();
            for (fi, &fv) in gins.iter().skip(1).enumerate() {
                if let Some(&bp) = breg.params.get(fi) {
                    if mid_aliases.contains(&fv) {
                        sub_mid.insert(bp);
                    }
                    if is_valid_len(fv) {
                        sub_len.insert(bp);
                    }
                }
            }
            breg.params.get(fwd_j).is_some_and(|&bj| {
                breg.results.len() >= 2
                    && verify_step_one_lt_len(
                        module,
                        br,
                        bj,
                        &sub_mid,
                        &sub_len,
                        (breg.results[0], breg.results[1]),
                        depth + 1,
                    )
            })
        })
}

pub(super) fn collect_body_elem_reads(
    module: &ZirModule,
    cons_body: RegionId,
    mid: ValueId,
    j_param: ValueId,
    mid_aliases: &FastHashSet<ValueId>,
) -> Option<(Vec<ValueId>, FastHashSet<NodeId>)> {
    let reg = module.regions.get(cons_body)?;
    let mut elem_vals = Vec::new();
    let mut allowed_nodes: FastHashSet<NodeId> = FastHashSet::default();
    for &nid in &reg.nodes {
        match module.nodes.get(nid)?.kind {
            NodeKind::Prim(PrimOp::ArrayGet) => {
                let ins = module.node_inputs(nid)?;
                if ins.len() == 2 && mid_aliases.contains(&ins[0]) && ins[1] == j_param {
                    elem_vals.push(*module.node_outputs(nid)?.first()?);
                    allowed_nodes.insert(nid);
                }
            }
            NodeKind::ElseHandle {
                body: eb,
                arms,
                default_arm,
            } if module.node_inputs(nid).unwrap_or(&[]).is_empty()
                && elem_type_cannot_trigger_else(module, mid, arms, default_arm) =>
            {
                let ereg = module.regions.get(eb)?;
                if ereg.params.is_empty()
                    && let &[res_v] = ereg.results.as_slice()
                    && let ValueOrigin::NodeOutput {
                        node: ag_nid,
                        index: 0,
                    } = module.values.get(res_v)?.origin
                    && ereg.nodes.iter().all(|&n| {
                        n == ag_nid
                            || matches!(module.nodes.get(n).map(|x| x.kind), Some(NodeKind::Return))
                    })
                    && module.nodes.get(ag_nid)?.kind == NodeKind::Prim(PrimOp::ArrayGet)
                    && let Some([a, i]) = module
                        .node_inputs(ag_nid)
                        .and_then(|s| <[ValueId; 2]>::try_from(s).ok())
                    && mid_aliases.contains(&a)
                    && i == j_param
                {
                    elem_vals.push(*module.node_outputs(nid)?.first()?);
                    allowed_nodes.insert(nid);
                    allowed_nodes.insert(ag_nid);
                }
            }
            _ => {}
        }
    }
    Some((elem_vals, allowed_nodes))
}
