//! Fluet-Weeks dominator contification analysis, closing fixed-point refinement,
//! Tarjan SCC decomposition, and lexical placement validation.

use zed_ds::{DenseMap, DiGraphBuilder, Dominators, Id, NodeId as DsNodeId, tarjan_scc};

use crate::contify::{
    CallableId, ContifyPlan, ContifySkipReason, ContifyStats, HostGroupKind, PlannedContify,
    TailCallSite, check_group_state_slots, idx_u32, rid_idx,
};
use crate::contify_flow::{FlowAnalysis, ValFlow};
use crate::contify_plan::{
    bucket_group_edges, build_planned_contify, collect_host_entries, compute_real_param_slots,
    compute_single_call_sites, group_control_shape,
};
use crate::error::ZirError;
use crate::ir::{ApplyTarget, NodeKind, RegionId, ValueOrigin, ZirModule};
use crate::validate_ports::state_graph::type_has_state;

/// Tarjan SCC decomposition summary over the contified tail-call graph.
pub(crate) struct SccSummary {
    pub(crate) scc_of: Vec<u32>,
    pub(crate) components: Vec<Vec<u32>>,
    pub(crate) in_cycle: Vec<bool>,
    pub(crate) total_calls: Vec<usize>,
}

/// Computes the complete dominator-based contification plan for `module`.
pub(crate) fn plan_contification(
    module: &ZirModule,
    flow: FlowAnalysis,
) -> Result<PlannedContify, ZirError> {
    if flow.lambdas.is_empty() {
        return Ok(empty_plan(module, flow));
    }

    let mut skip_reason = flow.skip_reason.clone();
    mark_unknown_callee_args_escaped(module, &flow, &mut skip_reason);
    loop {
        apply_fluet_weeks_dominators(module, &flow, &mut skip_reason)?;
        let after_dom = skip_reason.iter().filter(|r| r.is_some()).count();
        propagate_closing_refinement(module, &flow, &mut skip_reason);
        let (scc_info, place_regions) = compute_sccs_and_places(&flow, &mut skip_reason)?;
        let scope_rejected =
            validate_group_scopes(module, &flow, &scc_info, &place_regions, &mut skip_reason);
        let state_rejected =
            reject_unsafe_state_groups(module, &flow, &scc_info, &place_regions, &mut skip_reason);
        if !scope_rejected
            && !state_rejected
            && skip_reason.iter().filter(|r| r.is_some()).count() == after_dom
        {
            return build_planned_contify(module, flow, &skip_reason, &scc_info, &place_regions);
        }
    }
}

fn empty_plan(module: &ZirModule, flow: FlowAnalysis) -> PlannedContify {
    PlannedContify {
        plan: ContifyPlan {
            entries: Vec::new(),
            by_node: DenseMap::with_capacity(module.nodes.len()),
            scc_count: 0,
            stats: ContifyStats::default(),
        },
        flow,
        real_param_slots: Vec::new(),
        member_group: Vec::new(),
        region_host_group: DenseMap::with_capacity(module.regions.len()),
        groups: Vec::new(),
    }
}

fn mark_unknown_callee_args_escaped(
    module: &ZirModule,
    flow: &FlowAnalysis,
    skip_reason: &mut [Option<ContifySkipReason>],
) {
    for (nid, node) in module.nodes.iter_enumerated() {
        if !matches!(
            node.kind,
            NodeKind::Apply {
                target: ApplyTarget::Indirect
            }
        ) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let Some(&callee) = inputs.first() else {
            continue;
        };
        if !matches!(flow.val_flow[callee.index()], ValFlow::Lambda(_)) {
            for &arg in &inputs[1..] {
                if let ValFlow::Lambda(a_idx) = flow.val_flow[arg.index()]
                    && skip_reason[a_idx as usize].is_none()
                {
                    skip_reason[a_idx as usize] = Some(ContifySkipReason::Escapes);
                }
            }
        }
    }
}

/// Builds the Fluet-Weeks continuation graph `G_cont` (ICFP 2001, §3.3) and runs
/// Cooper-Harvey-Kennedy dominators via [`zed_ds::Dominators`].
fn apply_fluet_weeks_dominators(
    module: &ZirModule,
    flow: &FlowAnalysis,
    skip_reason: &mut [Option<ContifySkipReason>],
) -> Result<(), ZirError> {
    let f_count = module.funcs.len();
    let l_count = flow.lambdas.len();
    let root = DsNodeId(0);
    let func_v = |f: usize| DsNodeId(u32::try_from(1 + f).unwrap_or(u32::MAX));
    let lam_v = |l: usize| DsNodeId(u32::try_from(1 + f_count + l).unwrap_or(u32::MAX));

    let mut gb = DiGraphBuilder::with_nodes(1 + f_count + l_count);
    for f in 0..f_count {
        gb.add_edge(root, func_v(f));
    }
    for (l, reason) in skip_reason.iter().enumerate() {
        if reason.is_some() {
            gb.add_edge(root, lam_v(l));
        }
    }
    for call in &flow.tail_calls {
        let src = match call.caller {
            CallableId::Func(fid) => func_v(fid.index()),
            CallableId::Lambda(c) => lam_v(c as usize),
        };
        gb.add_edge(src, lam_v(call.target as usize));
    }

    let Ok(dom) = Dominators::compute(&gb.build(), root) else {
        return Err(ZirError::CapacityOverflow {
            what: "contification dominators",
        });
    };
    let anchor_of = compute_root_anchors(&dom, root, 1 + f_count + l_count);

    for (l, lam) in flow.lambdas.iter().enumerate() {
        if skip_reason[l].is_some() {
            continue;
        }
        let v = lam_v(l);
        let Some(anchor) = anchor_of[v.index()] else {
            skip_reason[l] = Some(ContifySkipReason::Uncalled);
            continue;
        };
        if anchor == v {
            skip_reason[l] = Some(ContifySkipReason::MultipleContinuations);
            continue;
        }
        let a_raw = anchor.index();
        let host_body = if a_raw <= f_count {
            module
                .funcs
                .get(crate::FuncId(idx_u32(a_raw - 1, "funcs")?))
                .map(|f| f.body)
        } else {
            flow.lambdas.get(a_raw - 1 - f_count).map(|h| h.body)
        };
        if host_body.is_none_or(|hr| !flow.hierarchy.dominates(hr, lam.owner_region)) {
            skip_reason[l] = Some(ContifySkipReason::ScopeConflict);
        }
    }
    Ok(())
}

/// Computes the child directly below `root` dominating each reachable vertex in `O(V)`.
fn compute_root_anchors(dom: &Dominators, root: DsNodeId, total_v: usize) -> Vec<Option<DsNodeId>> {
    let mut anchor_of = vec![None; total_v];
    let mut stack: Vec<(DsNodeId, DsNodeId)> = Vec::new();
    for &child in dom.dom_children(root) {
        anchor_of[child.index()] = Some(child);
        stack.push((child, child));
    }
    while let Some((u, anc)) = stack.pop() {
        for &c in dom.dom_children(u) {
            anchor_of[c.index()] = Some(anc);
            stack.push((c, anc));
        }
    }
    anchor_of
}

/// Monotone `O(V + E)` closing refinement: if lambda `u` is kept as a closure, any
/// lambda captured by `u`, passed as an argument to `u`, or tail-called by `u`
/// from outside `u`'s lexical body cannot be contified.
fn propagate_closing_refinement(
    module: &ZirModule,
    flow: &FlowAnalysis,
    skip_reason: &mut [Option<ContifySkipReason>],
) {
    let l_count = flow.lambdas.len();
    let mut deps: Vec<Vec<(u32, ContifySkipReason)>> = vec![Vec::new(); l_count];

    for lam in &flow.lambdas {
        for &cap in module.node_inputs(lam.node).unwrap_or(&[]) {
            if let ValFlow::Lambda(c) = flow.val_flow[cap.index()] {
                deps[lam.idx as usize].push((c, ContifySkipReason::Escapes));
            }
        }
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        if !matches!(
            node.kind,
            NodeKind::Apply {
                target: ApplyTarget::Indirect
            }
        ) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        if let Some(&callee) = inputs.first()
            && let ValFlow::Lambda(t) = flow.val_flow[callee.index()]
        {
            for &arg in &inputs[1..] {
                if let ValFlow::Lambda(a) = flow.val_flow[arg.index()] {
                    deps[t as usize].push((a, ContifySkipReason::Escapes));
                }
            }
        }
    }
    for call in &flow.tail_calls {
        if let CallableId::Lambda(c) = call.caller {
            let caller_body = flow.lambdas[c as usize].body;
            let target_owner = flow.lambdas[call.target as usize].owner_region;
            if !flow.hierarchy.dominates(caller_body, target_owner) {
                deps[c as usize].push((call.target, ContifySkipReason::MultipleContinuations));
            }
        }
    }

    let mut queue: Vec<u32> = skip_reason
        .iter()
        .enumerate()
        .filter_map(|(i, r)| r.map(|_| u32::try_from(i).unwrap_or(u32::MAX)))
        .collect();
    while let Some(u) = queue.pop() {
        for &(v, reason) in &deps[u as usize] {
            if skip_reason[v as usize].is_none() {
                skip_reason[v as usize] = Some(reason);
                queue.push(v);
            }
        }
    }
}

fn compute_sccs_and_places(
    flow: &FlowAnalysis,
    skip_reason: &mut [Option<ContifySkipReason>],
) -> Result<(SccSummary, Vec<Option<RegionId>>), ZirError> {
    let l_count = flow.lambdas.len();
    let mut gb = DiGraphBuilder::with_nodes(l_count);
    let mut total_calls = vec![0usize; l_count];

    for call in &flow.tail_calls {
        if skip_reason[call.target as usize].is_some() {
            continue;
        }
        total_calls[call.target as usize] += 1;
        if let CallableId::Lambda(c) = call.caller
            && skip_reason[c as usize].is_none()
        {
            gb.add_edge(DsNodeId(c), DsNodeId(call.target));
        }
    }

    let graph = gb.build();
    let scc_res = tarjan_scc(&graph);
    let mut components: Vec<Vec<u32>> = Vec::new();
    let mut scc_of = vec![u32::MAX; l_count];
    let mut in_cycle = vec![false; l_count];

    for raw_comp in scc_res.components {
        let mut members: Vec<u32> = raw_comp
            .into_iter()
            .map(|n| n.0)
            .filter(|&l| skip_reason[l as usize].is_none())
            .collect();
        if members.is_empty() {
            continue;
        }
        members.sort_unstable();
        let comp_id = idx_u32(components.len(), "contify sccs")?;
        let cyclic = members.len() > 1
            || graph
                .successors(DsNodeId(members[0]))
                .contains(&DsNodeId(members[0]));
        for &m in &members {
            scc_of[m as usize] = comp_id;
            in_cycle[m as usize] = cyclic;
        }
        components.push(members);
    }

    let mut place_regions: Vec<Option<RegionId>> = vec![None; components.len()];
    for call in &flow.tail_calls {
        let comp_id = scc_of[call.target as usize];
        if comp_id == u32::MAX {
            continue;
        }
        if matches!(call.caller, CallableId::Lambda(c) if scc_of[c as usize] == comp_id) {
            continue;
        }
        let slot = &mut place_regions[comp_id as usize];
        *slot = Some(match *slot {
            None => call.region,
            Some(prev) => flow.hierarchy.lca(prev, call.region).unwrap_or(prev),
        });
    }

    Ok((
        SccSummary {
            scc_of,
            components,
            in_cycle,
            total_calls,
        },
        place_regions,
    ))
}

fn validate_group_scopes(
    module: &ZirModule,
    flow: &FlowAnalysis,
    scc: &SccSummary,
    place_regions: &[Option<RegionId>],
    skip_reason: &mut [Option<ContifySkipReason>],
) -> bool {
    let mut rejected_any = false;
    for (c_idx, members) in scc.components.iter().enumerate() {
        let needs_tail_node = members.len() > 1
            || scc.in_cycle[members[0] as usize]
            || scc.total_calls[members[0] as usize] >= 2;
        let ok = place_regions[c_idx].is_some_and(|place| {
            (!needs_tail_node || flow.hierarchy.tail_node[rid_idx(place)].is_some())
                && captures_dominate_place(module, flow, members, place, skip_reason)
        });
        if !ok {
            for &m in members {
                skip_reason[m as usize] = Some(ContifySkipReason::ScopeConflict);
            }
            rejected_any = true;
        }
    }
    rejected_any
}

fn captures_dominate_place(
    module: &ZirModule,
    flow: &FlowAnalysis,
    members: &[u32],
    place: RegionId,
    skip_reason: &[Option<ContifySkipReason>],
) -> bool {
    let tail = flow.hierarchy.tail_node[rid_idx(place)];
    let check_val = |v: crate::ValueId| -> bool {
        if let ValFlow::Lambda(c) = flow.val_flow[v.index()]
            && skip_reason[c as usize].is_none()
        {
            return true;
        }
        let Some(def) = module.values.get(v) else {
            return true;
        };
        let is_tail_def = def.region == place
            && matches!(def.origin, ValueOrigin::NodeOutput { node, .. } if Some(node) == tail);
        flow.hierarchy.dominates(def.region, place) && !is_tail_def
    };
    for &m in members {
        let lam = &flow.lambdas[m as usize];
        if !module
            .node_inputs(lam.node)
            .unwrap_or(&[])
            .iter()
            .copied()
            .all(check_val)
        {
            return false;
        }
        let outer = flow
            .liveness
            .region(lam.body)
            .map_or(&[][..], |r| r.outer_live_in.as_slice());
        if !outer.iter().copied().all(check_val) {
            return false;
        }
    }
    true
}

fn reject_unsafe_state_groups(
    module: &ZirModule,
    flow: &FlowAnalysis,
    scc: &SccSummary,
    place_regions: &[Option<RegionId>],
    skip_reason: &mut [Option<ContifySkipReason>],
) -> bool {
    let mod_has_state = module
        .nodes
        .as_slice()
        .iter()
        .any(|n| matches!(n.kind, NodeKind::PortCall { .. }))
        || module.edge_facts.iter().any(|f| type_has_state(&f.ty));
    if !mod_has_state {
        return false;
    }
    let real_slots = compute_real_param_slots(module, flow, skip_reason);
    let single_site = compute_single_call_sites(flow, scc, skip_reason);
    let collected =
        collect_host_entries(module.regions.len(), flow.lambdas.len(), scc, place_regions);
    let (host_entries, member_group, region_host) = (
        collected.entries,
        collected.member_group,
        collected.region_host,
    );
    let (has_internal, ext_calls) =
        bucket_group_edges(&flow.tail_calls, &member_group, host_entries.len());
    let mut group_calls: Vec<Vec<TailCallSite>> = vec![Vec::new(); host_entries.len()];
    for &call in &flow.tail_calls {
        if let Some((t_gid, _)) = member_group[call.target as usize] {
            group_calls[t_gid as usize].push(call);
        }
    }
    let mut needs_sent = vec![false; host_entries.len()];
    let mut carries_state = vec![false; host_entries.len()];
    let mut bad = vec![false; host_entries.len()];
    for (g_idx, &(host_region, ref members)) in host_entries.iter().enumerate() {
        let gid = u32::try_from(g_idx).unwrap_or(u32::MAX);
        let (kind, _, has_direct) = group_control_shape(
            module,
            flow,
            scc,
            &single_site,
            &member_group,
            has_internal[g_idx],
            &ext_calls[g_idx],
            gid,
            host_region,
            members,
        );
        needs_sent[g_idx] = kind == HostGroupKind::ThetaLoop || has_direct;
        let (conflict, has_st) = check_group_state_slots(
            module,
            &flow.lambdas,
            &real_slots,
            host_region,
            members,
            &group_calls[g_idx],
            needs_sent[g_idx],
        );
        bad[g_idx] = conflict;
        carries_state[g_idx] = !conflict && has_st;
    }
    let mut rejected_any = false;
    for (g_idx, &(host_region, ref members)) in host_entries.iter().enumerate() {
        let anc_bad = needs_sent[g_idx]
            && ancestor_carries_state(flow, host_region, &region_host, &carries_state);
        if bad[g_idx] || anc_bad {
            for &m in members {
                skip_reason[m as usize] = Some(ContifySkipReason::ScopeConflict);
            }
            rejected_any = true;
        }
    }
    rejected_any
}

fn ancestor_carries_state(
    flow: &FlowAnalysis,
    host_region: RegionId,
    region_host: &DenseMap<RegionId, u32>,
    carries_state: &[bool],
) -> bool {
    let mut cur = flow.hierarchy.parent_region[rid_idx(host_region)];
    while let Some(r) = cur {
        if let Some(&gid) = region_host.get(r)
            && carries_state[gid as usize]
        {
            return true;
        }
        cur = flow.hierarchy.parent_region[rid_idx(r)];
    }
    false
}
