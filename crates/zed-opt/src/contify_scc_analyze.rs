//! Strictly `O(V + E)` iterative Tarjan SCC discovery and eligibility analysis
//! for Mutual Tail-Call SCC Contification (`Wave O2-A`).

#![forbid(unsafe_code)]

use zed_ds::{BitSet, DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};
use zed_hash::FastHashSet;
use zed_verify::ContifySccKind;
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule,
};

use crate::contify_scc::{ContifySccConfig, DEFAULT_MAX_SCC_SLOTS};
use crate::contify_scc_slots::{
    build_shared_slots, clean_slot_fact, detect_deterministic_chain, map_result_state_slots,
    unify_result_facts,
};

/// Analyzed, eligible mutually tail-recursive SCC ready for lowering.
#[derive(Clone, Debug)]
pub(crate) struct SccPlan {
    pub(crate) kind: ContifySccKind,
    /// Ordered SCC members (`len >= 2`). For `DeterministicChain`, `members[0]` is
    /// the branching header and `members[1] -> ... -> members[k-1] -> members[0]`
    /// are unconditional single-tail-call links.
    pub(crate) members: Vec<FuncId>,
    /// Primary entry function (`members[0]`).
    pub(crate) entry_func: FuncId,
    /// Shared parameter slot facts (`StateMachine`) or `members[0]` param facts (`DeterministicChain`).
    pub(crate) shared_slots: Vec<EdgeFact>,
    /// For each member `i` and parameter `p`, the index into `shared_slots`.
    pub(crate) param_slots: Vec<Vec<usize>>,
    /// Result edge facts shared across all members (`len == result_count`).
    pub(crate) result_facts: Vec<EdgeFact>,
}

/// Tail-position call summary for one top-level function.
pub(crate) struct FuncTailInfo {
    pub(crate) tail_callees: Vec<FuncId>,
    pub(crate) has_tail_gamma: bool,
    pub(crate) has_base_return: bool,
    pub(crate) has_unsupported_node: bool,
    pub(crate) node_count: usize,
    pub(crate) all_direct_callees: Vec<FuncId>,
}

/// Discovers all eligible mutually tail-recursive SCCs in `module` in `O(V + E)` time.
pub(crate) fn analyze_contify_sccs(module: &ZirModule, cfg: &ContifySccConfig) -> Vec<SccPlan> {
    let n_funcs = module.funcs.len();
    if n_funcs < 2 || has_blocking_module_tables(module) {
        return Vec::new();
    }

    let infos: Vec<FuncTailInfo> = (0..n_funcs)
        .map(|i| analyze_func(module, FuncId(u32::try_from(i).unwrap_or(u32::MAX))))
        .collect();
    let escaped_in_lambda = collect_lambda_called_funcs(module);
    let protected = collect_protected_funcs(module);

    let mut gb = DiGraphBuilder::with_nodes(n_funcs);
    for (i, info) in infos.iter().enumerate() {
        let mut seen = FastHashSet::default();
        for &callee in &info.tail_callees {
            if seen.insert(callee) {
                gb.add_edge(
                    DsNodeId(u32::try_from(i).unwrap_or(u32::MAX)),
                    DsNodeId(callee.0),
                );
            }
        }
    }

    let sccs = tarjan_scc(&gb.build());
    let mut plans = Vec::new();
    for comp in sccs.components {
        if comp.len() < 2 {
            continue;
        }
        let mut members: Vec<FuncId> = comp.into_iter().map(|n| FuncId(n.0)).collect();
        members.sort_by_key(|f| f.0);
        if let Some(plan) =
            evaluate_scc(module, &infos, &escaped_in_lambda, &protected, members, cfg)
        {
            let has_extra_tables = !module.cpu_tiers.is_empty();
            if !has_extra_tables || plan.kind == ContifySccKind::DeterministicChain {
                plans.push(plan);
            }
        }
    }
    plans
}

fn has_blocking_module_tables(m: &ZirModule) -> bool {
    !m.patch_plans.is_empty()
        || !m.splice_plans.is_empty()
        || !m.stream_plans.is_empty()
        || m.has_par_fork_plans()
        || !m.ddg_ranks.is_empty()
        || !m.keypaths.is_empty()
        || !m.remaps.is_empty()
        || !m.tier_variants.is_empty()
}

fn collect_protected_funcs(module: &ZirModule) -> BitSet {
    let mut bs = BitSet::with_capacity(module.funcs.len());
    for &f in &module.cryptosafe_funcs {
        bs.insert(f.index());
    }
    for &f in &module.memoized_funcs {
        bs.insert(f.index());
    }
    for tag in &module.intrinsics {
        bs.insert(tag.func.index());
    }
    for exp in &module.c_exports {
        bs.insert(exp.func.index());
    }
    for imp in &module.foreign_imports {
        bs.insert(imp.func.index());
    }
    for tag in &module.linalg_tags {
        bs.insert(tag.func.index());
    }
    for ad in &module.ad_sites {
        bs.insert(ad.func.index());
    }
    bs
}

fn collect_lambda_called_funcs(module: &ZirModule) -> BitSet {
    let mut escaped = BitSet::with_capacity(module.funcs.len());
    let mut stack: Vec<(RegionId, bool)> = Vec::new();
    for (_, fdef) in module.funcs.iter_enumerated() {
        stack.push((fdef.body, false));
    }
    while let Some((rid, in_lambda)) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Lambda { body, .. } => stack.push((body, true)),
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } if in_lambda => {
                    escaped.insert(callee.index());
                }
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => {
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        stack.push((br, in_lambda));
                    }
                }
                NodeKind::Theta { body } => stack.push((body, in_lambda)),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push((body, in_lambda));
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push((arm.handler, in_lambda));
                    }
                    if let Some(d) = default_arm {
                        stack.push((d, in_lambda));
                    }
                }
                _ => {}
            }
        }
    }
    escaped
}

fn analyze_func(module: &ZirModule, fid: FuncId) -> FuncTailInfo {
    let mut info = FuncTailInfo {
        tail_callees: Vec::new(),
        has_tail_gamma: false,
        has_base_return: false,
        has_unsupported_node: false,
        node_count: 0,
        all_direct_callees: Vec::new(),
    };
    let Some(fdef) = module.funcs.get(fid) else {
        info.has_unsupported_node = true;
        return info;
    };

    // Walk all regions owned by `fid` to count nodes, collect all direct callees, and check ops.
    let mut all_stack = vec![fdef.body];
    while let Some(rid) = all_stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        info.node_count += reg.nodes.len();
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(c),
                } => info.all_direct_callees.push(c),
                NodeKind::Gamma { branches } => {
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        all_stack.push(br);
                    }
                }
                NodeKind::Theta { body } => all_stack.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    all_stack.push(body);
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        all_stack.push(arm.handler);
                    }
                    if let Some(d) = default_arm {
                        all_stack.push(d);
                    }
                }
                NodeKind::PortCall { .. }
                | NodeKind::ParFork { .. }
                | NodeKind::DagSchedule { .. }
                | NodeKind::ParBool { .. }
                | NodeKind::Lambda { .. } => {
                    info.has_unsupported_node = true;
                }
                _ => {}
            }
        }
    }

    collect_tail_region_info(module, fdef.body, &mut info);
    info
}

fn collect_tail_region_info(module: &ZirModule, root: RegionId, info: &mut FuncTailInfo) {
    let mut tail_stack = vec![root];
    while let Some(rid) = tail_stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        match find_strict_tail_node(module, rid) {
            Some(tail_nid) => match module.nodes.get(tail_nid).map(|n| n.kind) {
                Some(NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                }) => info.tail_callees.push(callee),
                Some(NodeKind::Gamma { branches }) => {
                    info.has_tail_gamma = true;
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        tail_stack.push(br);
                    }
                }
                Some(NodeKind::ElseHandle {
                    arms, default_arm, ..
                }) => {
                    // `body` runs inside the handler frame (not tail position; intra-SCC calls in
                    // `body` fail closed via `all_intra != tail_intra`). Handler arms run after
                    // catching the failure atom and are true tail positions.
                    info.has_tail_gamma = true;
                    info.has_base_return = true;
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        tail_stack.push(arm.handler);
                    }
                    if let Some(d) = default_arm {
                        tail_stack.push(d);
                    }
                }
                _ => {}
            },
            None => {
                if !reg.results.is_empty() {
                    info.has_base_return = true;
                }
            }
        }
    }
}

/// Returns the producing `NodeId` if `rid.results` are exclusively the outputs of a single
/// `Apply(Direct)`, `Gamma`, or `ElseHandle` node in `rid` with no other uses in `rid`
/// (except `Return`).
pub(crate) fn find_strict_tail_node(module: &ZirModule, rid: RegionId) -> Option<NodeId> {
    let reg = module.regions.get(rid)?;
    let first = *reg.results.first()?;
    let def = module.values.get(first)?;
    if def.region != rid {
        return None;
    }
    let ValueOrigin::NodeOutput { node, .. } = def.origin else {
        return None;
    };
    let n = module.nodes.get(node)?;
    if !matches!(
        n.kind,
        NodeKind::Apply {
            target: ApplyTarget::Direct(_)
        } | NodeKind::Gamma { .. }
            | NodeKind::ElseHandle { .. }
    ) {
        return None;
    }
    let outs = module.node_outputs(node)?;
    if outs != reg.results.as_slice() {
        return None;
    }
    // Ensure no other non-Return node in `rid` consumes any output of `node`.
    for &other_nid in &reg.nodes {
        if other_nid == node {
            continue;
        }
        let Some(other) = module.nodes.get(other_nid) else {
            continue;
        };
        if matches!(other.kind, NodeKind::Return) {
            continue;
        }
        if node_or_children_use_any(module, other_nid, outs) {
            return None;
        }
    }
    Some(node)
}

fn node_or_children_use_any(module: &ZirModule, root_nid: NodeId, targets: &[ValueId]) -> bool {
    if module
        .node_inputs(root_nid)
        .is_some_and(|ins| ins.iter().any(|iv| targets.contains(iv)))
    {
        return true;
    }
    let mut work = Vec::new();
    if let Some(n) = module.nodes.get(root_nid) {
        crate::slp_vec::push_child_regions(module, n.kind, &mut work);
    }
    while let Some(crid) = work.pop() {
        let Some(creg) = module.regions.get(crid) else {
            continue;
        };
        if creg.results.iter().any(|rv| targets.contains(rv)) {
            return true;
        }
        for &cnid in &creg.nodes {
            if module
                .node_inputs(cnid)
                .is_some_and(|ins| ins.iter().any(|iv| targets.contains(iv)))
            {
                return true;
            }
            if let Some(cn) = module.nodes.get(cnid) {
                crate::slp_vec::push_child_regions(module, cn.kind, &mut work);
            }
        }
    }
    false
}

fn evaluate_scc(
    module: &ZirModule,
    infos: &[FuncTailInfo],
    escaped: &BitSet,
    protected: &BitSet,
    members: Vec<FuncId>,
    cfg: &ContifySccConfig,
) -> Option<SccPlan> {
    let member_set: FastHashSet<FuncId> = members.iter().copied().collect();
    let result_count = validate_scc_members(
        module,
        infos,
        escaped,
        protected,
        &members,
        &member_set,
        cfg,
    )?;
    let res_facts = unify_result_facts(module, &members, result_count)?;

    // Check deterministic chain fast-path: `k - 1` members are unconditional single-tail-call
    // links forming `m_1 -> m_2 -> ... -> m_{k-1} -> m_0`, and `m_0` only tail-calls `m_1`
    // (or `m_0` itself).
    if let Some(ordered) = detect_deterministic_chain(infos, &members, &member_set) {
        let m0 = ordered[0];
        let m0_reg = module.regions.get(module.funcs.get(m0)?.body)?;
        if m0_reg.params.len() > DEFAULT_MAX_SCC_SLOTS {
            return None;
        }
        let shared_slots: Vec<EdgeFact> = m0_reg
            .params
            .iter()
            .map(|&pv| clean_slot_fact(module.edge_fact(pv)))
            .collect();
        let param_slots = vec![(0..shared_slots.len()).collect()];
        let _ = map_result_state_slots(&shared_slots, &param_slots, &res_facts)?;
        return Some(SccPlan {
            kind: ContifySccKind::DeterministicChain,
            members: ordered,
            entry_func: m0,
            shared_slots,
            param_slots,
            result_facts: res_facts,
        });
    }

    // General state-machine path: build edge-coalesced shared typed parameter slots.
    let (shared_slots, param_slots) = build_shared_slots(module, &members)?;
    let _ = map_result_state_slots(&shared_slots, &param_slots, &res_facts)?;
    let entry_func = members[0];
    Some(SccPlan {
        kind: ContifySccKind::StateMachine,
        members,
        entry_func,
        shared_slots,
        param_slots,
        result_facts: res_facts,
    })
}

fn validate_scc_members(
    module: &ZirModule,
    infos: &[FuncTailInfo],
    escaped: &BitSet,
    protected: &BitSet,
    members: &[FuncId],
    member_set: &FastHashSet<FuncId>,
    cfg: &ContifySccConfig,
) -> Option<usize> {
    let mut total_nodes = 0usize;
    let mut result_count: Option<usize> = None;
    for &fid in members {
        if protected.contains(fid.index()) || escaped.contains(fid.index()) {
            return None;
        }
        let info = &infos[fid.index()];
        total_nodes += info.node_count;
        if info.has_unsupported_node || total_nodes > cfg.max_scc_nodes {
            return None;
        }
        let tail_intra = info
            .tail_callees
            .iter()
            .filter(|c| member_set.contains(c))
            .count();
        let all_intra = info
            .all_direct_callees
            .iter()
            .filter(|c| member_set.contains(c))
            .count();
        if all_intra != tail_intra {
            return None;
        }
        let reg = module.regions.get(module.funcs.get(fid)?.body)?;
        if reg.results.is_empty() {
            return None;
        }
        match result_count {
            None => result_count = Some(reg.results.len()),
            Some(rc) if rc != reg.results.len() => return None,
            _ => {}
        }
    }
    result_count
}

#[cfg(test)]
#[path = "contify_scc_analyze_tests.rs"]
mod tests;
