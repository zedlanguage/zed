//! Per-region [`HostGroup`] assembly, unified slot-schema computation, and
//! [`ContifyPlan`] / [`ContifyStats`] construction.

use std::collections::BTreeMap;

use zed_ds::{DenseMap, Id};

use crate::contify::{
    CallableId, ContifyDecision, ContifyPlan, ContifySkipReason, ContifyStats, HostGroup,
    HostGroupKind, LambdaInfo, PlannedContify, TailCallSite, idx_u32, join_zir_types, rid_idx,
    widen_with_sentinel,
};
use crate::contify_dom::SccSummary;
use crate::contify_flow::{FlowAnalysis, ValFlow};
use crate::error::ZirError;
use crate::facts::EdgeFact;
use crate::ir::{ApplyTarget, NodeId, NodeKind, RegionId, ZirModule};

struct HostGroupBundle {
    member_group: Vec<Option<(u32, u32)>>,
    region_host_group: DenseMap<RegionId, u32>,
    groups: Vec<HostGroup>,
}

pub(crate) fn compute_single_call_sites(
    flow: &FlowAnalysis,
    scc: &SccSummary,
    skip_reason: &[Option<ContifySkipReason>],
) -> Vec<Option<NodeId>> {
    let mut single_call_site = vec![None; flow.lambdas.len()];
    for call in &flow.tail_calls {
        let t = call.target as usize;
        if skip_reason[t].is_none() && !scc.in_cycle[t] && scc.total_calls[t] == 1 {
            single_call_site[t] = Some(call.apply_node);
        }
    }
    single_call_site
}

pub(crate) struct HostEntries {
    pub(crate) entries: Vec<(RegionId, Vec<u32>)>,
    pub(crate) member_group: Vec<Option<(u32, u32)>>,
    pub(crate) region_host: DenseMap<RegionId, u32>,
}

pub(crate) fn collect_host_entries(
    region_count: usize,
    lambda_count: usize,
    scc: &SccSummary,
    place_regions: &[Option<RegionId>],
) -> HostEntries {
    let mut by_host: BTreeMap<RegionId, Vec<u32>> = BTreeMap::new();
    for (c_idx, members) in scc.components.iter().enumerate() {
        let is_single = members.len() == 1
            && !scc.in_cycle[members[0] as usize]
            && scc.total_calls[members[0] as usize] == 1;
        if !is_single && let Some(host) = place_regions[c_idx] {
            by_host.entry(host).or_default().extend_from_slice(members);
        }
    }
    let mut host_entries: Vec<(RegionId, Vec<u32>)> = by_host.into_iter().collect();
    let mut member_group = vec![None; lambda_count];
    let mut region_host = DenseMap::with_capacity(region_count);
    for (g_idx, (host_region, members)) in host_entries.iter_mut().enumerate() {
        members.sort_unstable();
        let gid = u32::try_from(g_idx).unwrap_or(u32::MAX);
        for (st_idx, &m) in members.iter().enumerate() {
            member_group[m as usize] = Some((gid, u32::try_from(st_idx).unwrap_or(u32::MAX)));
        }
        region_host.insert(*host_region, gid);
    }
    HostEntries {
        entries: host_entries,
        member_group,
        region_host,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "computes loop, single-entry, and direct-exit shape for one candidate host group"
)]
pub(crate) fn group_control_shape(
    module: &ZirModule,
    flow: &FlowAnalysis,
    scc: &SccSummary,
    single_call_site: &[Option<NodeId>],
    member_group: &[Option<(u32, u32)>],
    has_internal_edge: bool,
    ext_calls: &[TailCallSite],
    id: u32,
    host_region: RegionId,
    members: &[u32],
) -> (HostGroupKind, Option<(NodeId, u32)>, bool) {
    let is_loop = has_internal_edge || members.iter().any(|&m| scc.in_cycle[m as usize]);
    let kind = if is_loop {
        HostGroupKind::ThetaLoop
    } else {
        HostGroupKind::GammaJoin
    };
    let single_entry = if is_loop
        && ext_calls.len() == 1
        && ext_calls[0].region == host_region
        && flow.hierarchy.tail_node[rid_idx(host_region)] == Some(ext_calls[0].apply_node)
    {
        let st = member_group[ext_calls[0].target as usize].map_or(0, |(_, s)| s);
        Some((ext_calls[0].apply_node, st))
    } else {
        None
    };
    let has_direct = single_entry.is_none()
        && region_has_direct_exit(
            module,
            flow,
            host_region,
            id,
            member_group,
            single_call_site,
        );
    (kind, single_entry, has_direct)
}

/// Builds the final [`PlannedContify`] with `O(V + E)` pre-bucketed host groups.
pub(crate) fn build_planned_contify(
    module: &ZirModule,
    flow: FlowAnalysis,
    skip_reason: &[Option<ContifySkipReason>],
    scc: &SccSummary,
    place_regions: &[Option<RegionId>],
) -> Result<PlannedContify, ZirError> {
    let real_param_slots = compute_real_param_slots(module, &flow, skip_reason);
    let single_call_site = compute_single_call_sites(&flow, scc, skip_reason);

    let bundle = build_all_host_groups(
        module,
        &flow,
        scc,
        &real_param_slots,
        &single_call_site,
        place_regions,
    )?;

    let (entries, stats) = assemble_plan_entries(
        &flow,
        skip_reason,
        scc,
        &single_call_site,
        &bundle.member_group,
        &bundle.groups,
    );
    let plan = ContifyPlan {
        entries,
        by_node: flow.lambda_by_node.clone(),
        scc_count: scc.components.len(),
        stats,
    };

    Ok(PlannedContify {
        plan,
        flow,
        real_param_slots,
        member_group: bundle.member_group,
        region_host_group: bundle.region_host_group,
        groups: bundle.groups,
    })
}

fn build_all_host_groups(
    module: &ZirModule,
    flow: &FlowAnalysis,
    scc: &SccSummary,
    real_param_slots: &[Vec<usize>],
    single_call_site: &[Option<NodeId>],
    place_regions: &[Option<RegionId>],
) -> Result<HostGroupBundle, ZirError> {
    let collected =
        collect_host_entries(module.regions.len(), flow.lambdas.len(), scc, place_regions);
    let (host_entries, member_group, region_host_group) = (
        collected.entries,
        collected.member_group,
        collected.region_host,
    );

    let (group_has_internal, group_ext_calls) =
        bucket_group_edges(&flow.tail_calls, &member_group, host_entries.len());

    let mut groups = Vec::with_capacity(host_entries.len());
    for (g_idx, (host_region, members)) in host_entries.into_iter().enumerate() {
        let gid = idx_u32(g_idx, "host groups")?;
        groups.push(build_host_group(
            module,
            flow,
            scc,
            real_param_slots,
            single_call_site,
            &member_group,
            group_has_internal[g_idx],
            &group_ext_calls[g_idx],
            gid,
            host_region,
            members,
        ));
    }
    Ok(HostGroupBundle {
        member_group,
        region_host_group,
        groups,
    })
}

pub(crate) fn bucket_group_edges(
    tail_calls: &[TailCallSite],
    member_group: &[Option<(u32, u32)>],
    g_count: usize,
) -> (Vec<bool>, Vec<Vec<TailCallSite>>) {
    let mut has_internal = vec![false; g_count];
    let mut ext_calls: Vec<Vec<TailCallSite>> = vec![Vec::new(); g_count];
    for &call in tail_calls {
        let Some((t_gid, _)) = member_group[call.target as usize] else {
            continue;
        };
        let same_group = matches!(
            call.caller,
            CallableId::Lambda(c)
                if matches!(member_group[c as usize], Some((c_gid, _)) if c_gid == t_gid)
        );
        if same_group {
            has_internal[t_gid as usize] = true;
        } else {
            ext_calls[t_gid as usize].push(call);
        }
    }
    (has_internal, ext_calls)
}

pub(crate) fn compute_real_param_slots(
    module: &ZirModule,
    flow: &FlowAnalysis,
    skip_reason: &[Option<ContifySkipReason>],
) -> Vec<Vec<usize>> {
    let mut out = Vec::with_capacity(flow.lambdas.len());
    for lam in &flow.lambdas {
        let mut slots = Vec::new();
        if let Some(body) = module.regions.get(lam.body) {
            for (k, &p_vid) in body
                .params
                .iter()
                .take(lam.param_count as usize)
                .enumerate()
            {
                let is_const_contified = matches!(
                    flow.val_flow[p_vid.index()],
                    ValFlow::Lambda(c) if skip_reason[c as usize].is_none()
                );
                if !is_const_contified {
                    slots.push(k);
                }
            }
        }
        out.push(slots);
    }
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "host group construction bundles module, flow, SCC, pre-bucketed edges, and placement"
)]
fn build_host_group(
    module: &ZirModule,
    flow: &FlowAnalysis,
    scc: &SccSummary,
    real_param_slots: &[Vec<usize>],
    single_call_site: &[Option<NodeId>],
    member_group: &[Option<(u32, u32)>],
    has_internal_edge: bool,
    ext_calls: &[TailCallSite],
    id: u32,
    host_region: RegionId,
    members: Vec<u32>,
) -> HostGroup {
    let (kind, single_entry, has_direct_exit) = group_control_shape(
        module,
        flow,
        scc,
        single_call_site,
        member_group,
        has_internal_edge,
        ext_calls,
        id,
        host_region,
        &members,
    );
    let need_sentinels = kind == HostGroupKind::ThetaLoop || has_direct_exit;
    let slot_facts = build_slot_facts(
        module,
        &flow.lambdas,
        real_param_slots,
        &members,
        need_sentinels,
    );

    HostGroup {
        host_region,
        kind,
        members,
        slot_facts,
        single_entry,
        has_direct_exit,
    }
}

fn build_slot_facts(
    module: &ZirModule,
    lambdas: &[LambdaInfo],
    real_param_slots: &[Vec<usize>],
    members: &[u32],
    widen_sentinel: bool,
) -> Vec<EdgeFact> {
    let max_slots = members
        .iter()
        .map(|&m| real_param_slots[m as usize].len())
        .max()
        .unwrap_or(0);
    let mut facts = Vec::with_capacity(max_slots);
    for slot in 0..max_slots {
        let mut combined: Option<EdgeFact> = None;
        let mut all_present = true;
        for &m in members {
            let lam = &lambdas[m as usize];
            let Some(&orig_p) = real_param_slots[m as usize].get(slot) else {
                all_present = false;
                continue;
            };
            let f = module
                .regions
                .get(lam.body)
                .and_then(|r| r.params.get(orig_p))
                .and_then(|&v| module.edge_fact(v))
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            combined = Some(merge_edge_facts(combined, f));
        }
        facts.push(finalize_fact(
            combined.unwrap_or_else(EdgeFact::unknown),
            widen_sentinel || !all_present,
        ));
    }
    facts
}

fn merge_edge_facts(prev: Option<EdgeFact>, next: EdgeFact) -> EdgeFact {
    match prev {
        None => next,
        Some(p) if p.ty == next.ty => EdgeFact::typed(p.ty),
        Some(p) => EdgeFact::typed(join_zir_types(&p.ty, &next.ty)),
    }
}

fn finalize_fact(base: EdgeFact, widen: bool) -> EdgeFact {
    if !widen {
        return base;
    }
    EdgeFact::typed(widen_with_sentinel(&base.ty))
}

fn region_has_direct_exit(
    module: &ZirModule,
    flow: &FlowAnalysis,
    root_region: RegionId,
    group_id: u32,
    member_group: &[Option<(u32, u32)>],
    single_call_site: &[Option<NodeId>],
) -> bool {
    let mut stack = vec![root_region];
    while let Some(rid) = stack.pop() {
        let Some(tail_nid) = flow.hierarchy.tail_node[rid_idx(rid)] else {
            return true;
        };
        let Some(node) = module.nodes.get(tail_nid) else {
            return true;
        };
        match node.kind {
            NodeKind::Gamma { branches } => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    stack.push(br);
                }
            }
            NodeKind::ElseHandle { .. } => return true,
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } => {
                let callee = module
                    .node_inputs(tail_nid)
                    .and_then(|ins| ins.first().copied());
                let Some(ValFlow::Lambda(t)) = callee.map(|v| flow.val_flow[v.index()]) else {
                    return true;
                };
                if matches!(member_group[t as usize], Some((gid, _)) if gid == group_id) {
                    continue;
                }
                if single_call_site[t as usize] == Some(tail_nid) {
                    stack.push(flow.lambdas[t as usize].body);
                } else {
                    return true;
                }
            }
            _ => return true,
        }
    }
    false
}

fn assemble_plan_entries(
    flow: &FlowAnalysis,
    skip_reason: &[Option<ContifySkipReason>],
    scc: &SccSummary,
    single_call_site: &[Option<NodeId>],
    member_group: &[Option<(u32, u32)>],
    groups: &[HostGroup],
) -> (Vec<(NodeId, ContifyDecision)>, ContifyStats) {
    let mut entries = Vec::with_capacity(flow.lambdas.len());
    let mut stats = ContifyStats {
        lambdas_inspected: flow.lambdas.len(),
        theta_loops_created: groups
            .iter()
            .filter(|g| g.kind == HostGroupKind::ThetaLoop)
            .count(),
        ..ContifyStats::default()
    };

    for (idx, lam) in flow.lambdas.iter().enumerate() {
        let decision = if let Some(reason) = skip_reason[idx] {
            stats.lambdas_kept += 1;
            ContifyDecision::Kept(reason)
        } else if let Some(site) = single_call_site[idx] {
            stats.lambdas_contified += 1;
            stats.single_call_inlined += 1;
            ContifyDecision::SingleCall { call_site: site }
        } else {
            let (gid, state_index) = member_group[idx].unwrap_or((0, 0));
            let group = &groups[gid as usize];
            stats.lambdas_contified += 1;
            if scc.in_cycle[idx] {
                stats.recursive_lambdas_lowered += 1;
                ContifyDecision::LoopScc {
                    host_region: group.host_region,
                    scc_id: scc.scc_of[idx],
                    state_index,
                }
            } else {
                stats.join_points_lowered += 1;
                ContifyDecision::JoinPoint {
                    host_region: group.host_region,
                }
            }
        };
        entries.push((lam.node, decision));
    }

    stats.tail_calls_eliminated = flow
        .tail_calls
        .iter()
        .filter(|c| skip_reason[c.target as usize].is_none())
        .count();

    (entries, stats)
}
