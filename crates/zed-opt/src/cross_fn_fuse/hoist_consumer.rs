//! Counted `0..mid.len` stream-consumer body matcher backing [`super::hoist`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use super::clone::{collect_subtree_regions, const_i64_of, sanitize_cloned_fact};
use super::hoist::{
    ConsumerAccSlot, CountedStreamConsumer, find_sole_theta_only, region_has_only_consts,
    subtree_is_pure_no_load_param,
};
use super::hoist_range::{
    elem_type_cannot_trigger_else, equal_init_vals, match_consumer_pre_guard,
    verify_mid_inside_cons_body,
};
use super::hoist_slice::build_region_slice_plan;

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
    if brs.len() != 2 || g_ins.is_empty() {
        return None;
    }
    let (pre_len_node, pre_cmp_node, len_pre) =
        match_consumer_pre_guard(module, rid, mid, g_ins[0])?;
    let (br_zero, br_run) = (brs[0], brs[1]);
    if !region_has_only_consts(module, br_zero) {
        return None;
    }
    let (cons_theta, cons_body) = find_sole_theta_only(module, br_run)?;
    if !subtree_is_pure_no_load_param(module, cons_body, pure_funcs) {
        return None;
    }
    extract_consumer_from_theta(
        module,
        uses,
        mid,
        (cand_nid, pre_len_node, pre_cmp_node, len_pre),
        (&g_ins[1..], g_outs, br_zero, br_run),
        (cons_theta, cons_body),
    )
}

fn extract_consumer_from_theta(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    mid: ValueId,
    (cand_nid, pre_len_node, pre_cmp_node, len_pre): (NodeId, NodeId, NodeId, ValueId),
    (g_fwd, g_outs, br_zero, br_run): (&[ValueId], &[ValueId], RegionId, RegionId),
    (cons_theta, cons_body): (NodeId, RegionId),
) -> Option<CountedStreamConsumer> {
    let (zreg, rreg, breg) = (
        module.regions.get(br_zero)?,
        module.regions.get(br_run)?,
        module.regions.get(cons_body)?,
    );
    let (t_ins, t_outs) = (
        module.node_inputs(cons_theta)?,
        module.node_outputs(cons_theta)?,
    );
    if t_ins.len() < 2 || breg.params.len() != t_ins.len() || breg.results.len() != 1 + t_ins.len()
    {
        return None;
    }
    let res_br = |reg: &zed_zir::Region, v: ValueId| -> ValueId {
        reg.params
            .iter()
            .position(|&p| p == v)
            .and_then(|fi| g_fwd.get(fi).copied())
            .unwrap_or(v)
    };
    if const_i64_of(module, res_br(rreg, t_ins[0])) != Some(0) {
        return None;
    }
    let j_param = breg.params[0];
    let mut acc_slots = Vec::new();
    let mut live_t_slots: FastHashSet<usize> = FastHashSet::default();
    for (g_slot, &g_out) in g_outs.iter().enumerate() {
        if uses.get(&g_out).copied().unwrap_or(0) == 0 {
            continue;
        }
        let init_z = res_br(zreg, *zreg.results.get(g_slot)?);
        let rv = *rreg.results.get(g_slot)?;
        let t_slot = t_outs.iter().position(|&o| o == rv)?;
        if t_slot == 0
            || !live_t_slots.insert(t_slot)
            || !equal_init_vals(module, init_z, res_br(rreg, t_ins[t_slot]))
        {
            return None;
        }
        acc_slots.push(ConsumerAccSlot {
            init_val: init_z,
            body_param: breg.params[t_slot],
            body_next: breg.results[1 + t_slot],
            caller_out: g_out,
            fact: sanitize_cloned_fact(module.edge_fact(breg.params[t_slot])),
        });
    }
    if acc_slots.is_empty() {
        return None;
    }
    build_consumer_body_plan(
        module,
        uses,
        mid,
        (cand_nid, pre_len_node, pre_cmp_node, len_pre),
        (g_fwd, g_outs, rreg, t_ins, t_outs, cons_body, j_param),
        &live_t_slots,
        acc_slots,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "classifies non-accumulator Theta state slots into mid aliases, len aliases, and invariants"
)]
fn classify_theta_invariant_slots(
    uses: &FastHashMap<ValueId, u32>,
    mid: ValueId,
    len_pre: ValueId,
    g_fwd: &[ValueId],
    g_outs: &[ValueId],
    rreg: &zed_zir::Region,
    (t_ins, t_outs, body_params): (&[ValueId], &[ValueId], &[ValueId]),
    live_t_slots: &FastHashSet<usize>,
) -> Option<(
    FastHashSet<ValueId>,
    FastHashSet<ValueId>,
    Vec<(ValueId, ValueId)>,
)> {
    let mut mid_aliases: FastHashSet<ValueId> = [mid].into_iter().collect();
    let mut len_aliases: FastHashSet<ValueId> = [len_pre].into_iter().collect();
    let mut invariant_param_map = Vec::new();
    for s in 1..t_ins.len() {
        if live_t_slots.contains(&s) {
            continue;
        }
        let tout_live = uses.get(&t_outs[s]).copied().unwrap_or(0) > 0
            && rreg.results.iter().enumerate().any(|(gi, &rv)| {
                rv == t_outs[s] && uses.get(&g_outs[gi]).copied().unwrap_or(0) > 0
            });
        if tout_live {
            return None;
        }
        let outer_v = rreg
            .params
            .iter()
            .position(|&p| p == t_ins[s])
            .and_then(|fi| g_fwd.get(fi).copied())
            .unwrap_or(t_ins[s]);
        if outer_v == mid {
            mid_aliases.insert(body_params[s]);
        } else if outer_v == len_pre {
            len_aliases.insert(body_params[s]);
        } else {
            invariant_param_map.push((body_params[s], outer_v));
        }
    }
    Some((mid_aliases, len_aliases, invariant_param_map))
}

#[expect(
    clippy::too_many_arguments,
    reason = "consumer body planner classifies invariant params, step bounds, element reads, and slice plan"
)]
fn build_consumer_body_plan(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    mid: ValueId,
    (cand_nid, pre_len_node, pre_cmp_node, len_pre): (NodeId, NodeId, NodeId, ValueId),
    (g_fwd, g_outs, rreg, t_ins, t_outs, cons_body, j_param): (
        &[ValueId],
        &[ValueId],
        &zed_zir::Region,
        &[ValueId],
        &[ValueId],
        RegionId,
        ValueId,
    ),
    live_t_slots: &FastHashSet<usize>,
    acc_slots: Vec<ConsumerAccSlot>,
) -> Option<CountedStreamConsumer> {
    let breg = module.regions.get(cons_body)?;
    let (mid_aliases, len_aliases, invariant_param_map) = classify_theta_invariant_slots(
        uses,
        mid,
        len_pre,
        g_fwd,
        g_outs,
        rreg,
        (t_ins, t_outs, &breg.params),
        live_t_slots,
    )?;
    if !verify_step_one_lt_len(
        module,
        cons_body,
        j_param,
        &mid_aliases,
        &len_aliases,
        (breg.results[0], breg.results[1]),
        0,
    ) {
        return None;
    }
    let (elem_vals, allowed_mid_nodes) =
        collect_body_elem_reads(module, cons_body, mid, j_param, &mid_aliases)?;
    if !verify_mid_inside_cons_body(module, cons_body, &mid_aliases, &allowed_mid_nodes) {
        return None;
    }
    let cons_subtree: FastHashSet<RegionId> = collect_subtree_regions(module, cons_body)
        .into_iter()
        .collect();
    let mut disallowed = mid_aliases;
    disallowed.extend(len_aliases);
    let targets: Vec<ValueId> = acc_slots.iter().map(|s| s.body_next).collect();
    let (mut uses_idx, mut captured_outer_vals, mut parent_caps) = (false, Vec::new(), Vec::new());
    let slice_plan = build_region_slice_plan(
        module,
        cons_body,
        &targets,
        (&elem_vals, j_param, &disallowed, &cons_subtree),
        0,
        &mut uses_idx,
        &mut captured_outer_vals,
        &mut parent_caps,
    )?;
    Some(CountedStreamConsumer {
        outer_node: cand_nid,
        pre_len_node,
        pre_cmp_node,
        cons_body,
        j_param,
        uses_idx,
        elem_vals,
        invariant_param_map,
        acc_slots,
        slice_plan,
        captured_outer_vals,
    })
}

fn verify_step_one_lt_len(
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
    let (
        Some(ValueOrigin::NodeOutput {
            node: gn0,
            index: 0,
        }),
        Some(ValueOrigin::NodeOutput {
            node: gn1,
            index: 1,
        }),
    ) = (
        module.values.get(cont_val).map(|d| d.origin),
        module.values.get(next_j_val).map(|d| d.origin),
    )
    else {
        return false;
    };
    if gn0 != gn1 || module.nodes.get(gn0).map(|n| n.region) != Some(rid) {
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

fn collect_body_elem_reads(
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
                    allowed_nodes.insert(ag_nid);
                }
            }
            _ => {}
        }
    }
    Some((elem_vals, allowed_nodes))
}
