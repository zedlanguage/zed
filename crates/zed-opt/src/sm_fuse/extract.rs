//! Producer and consumer state-machine automaton extraction from ZIR loops.
//!
//! Recognizes both bare `Theta` loops and surface-Zed guarded `while` loops
//! (`Gamma(init_cond, [br_zero, br_run { Theta }])`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_zir::{ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::inline_small_clone::push_child_regions;

/// Extracted producer state machine (`ProducerAutomaton`).
#[derive(Clone, Debug)]
pub(crate) struct ProducerAutomaton {
    /// Outer loop node in enclosing region (`Theta` or guard `Gamma`).
    pub outer_node: NodeId,
    /// Optional guard `Gamma` predicate when `outer_node` is a guarded `while`.
    pub guard_pred: Option<ValueId>,
    /// `Theta` body region.
    pub body_region: RegionId,
    /// Index of the intermediate collection slot among `Theta` inputs/outputs.
    pub coll_slot: usize,
    /// Produced intermediate collection value (output of `outer_node`).
    pub mid_value: ValueId,
    /// Number of pure producer state slots (excluding `coll_slot`).
    pub state_arity: u32,
    /// `true` iff the producer body is proved pure and failure-free (total).
    pub proved_total: bool,
    /// Resolved outer initial values aligned with `theta_node` inputs.
    pub init_values: Vec<ValueId>,
    /// Mapping from guard-Gamma `br_run` params to outer `Gamma` input values.
    pub gamma_param_map: Vec<(ValueId, ValueId)>,
}

/// Extracted consumer early-exit predicate structure.
#[derive(Clone, Debug)]
pub(crate) struct EarlyExitSpec {
    /// Value inside `cons_body` (or `alive_region`) that is `true` while consumer remains alive.
    pub alive_next: ValueId,
    /// Optional pure branch region computing `alive_next` (from short-circuit `Gamma` RHS).
    pub alive_region: Option<(RegionId, Vec<ValueId>)>,
    /// Optional initial alive predicate before consumer loop (defaults to `true`).
    pub init_alive: Option<ValueId>,
    /// Optional pure branch region computing `init_alive` (from outer guard `Gamma` RHS).
    pub init_alive_region: Option<(RegionId, Vec<ValueId>)>,
    /// Nodes solely computing the bounds check + conjunction for `cont_B`.
    pub cont_only_nodes: FastHashSet<NodeId>,
}

/// Extracted consumer state machine (`ConsumerAutomaton`).
#[derive(Clone, Debug)]
pub(crate) struct ConsumerAutomaton {
    /// Outer loop node in enclosing region (`Theta` or guard `Gamma`).
    pub outer_node: NodeId,
    /// Underlying `Theta` node.
    pub theta_node: NodeId,
    /// `Theta` body region.
    pub body_region: RegionId,
    /// `ArrayLen(mid)` node(s) feeding the consumer bounds check.
    pub len_nodes: Vec<NodeId>,
    /// Index slot (`0, 1, 2, ...`) in consumer `Theta` inputs/outputs.
    pub idx_slot: usize,
    /// Whether `idx` param is used by non-indexing body ops (requires keeping `idx_B`).
    pub idx_used_in_body: bool,
    /// All `ArrayGet(mid, idx_param)` nodes in `cons_body`.
    pub item_get_nodes: FastHashSet<NodeId>,
    /// Nodes updating `idx_next = idx + 1` (skipped if `!idx_used_in_body`).
    pub idx_inc_node: NodeId,
    /// Optional early-exit continuation predicate.
    pub early_exit: Option<EarlyExitSpec>,
    /// Number of consumer state slots (excluding `idx_slot` when not needed).
    pub state_arity: u32,
    /// Mapping from `outer_node` output index to `theta_node` output index.
    pub outer_to_theta_out: Vec<usize>,
    /// Initial values returned when consumer runs 0 iterations (aligned with `theta_node` inputs).
    pub init_values: Vec<ValueId>,
    /// Mapping from guard-Gamma `br_run` params to outer `Gamma` input values.
    pub gamma_param_map: Vec<(ValueId, ValueId)>,
}

/// Checks if a function or loop subtree violates `@cryptosafe`, `@memoized`,
/// `PortCall`, or parallel isolation boundaries.
pub(crate) fn violates_isolation(module: &ZirModule, fid: FuncId, loop_nid: NodeId) -> bool {
    if module.is_cryptosafe_func(fid) || module.is_memoized_func(fid) {
        return true;
    }
    for rid in collect_subtree_regions(module, loop_nid) {
        for reg in module.regions.get(rid).into_iter() {
            for n in reg.nodes.iter().filter_map(|&nid| module.nodes.get(nid)) {
                if matches!(
                    n.kind,
                    NodeKind::PortCall { .. }
                        | NodeKind::ParFork { .. }
                        | NodeKind::ParBool { .. }
                        | NodeKind::DagSchedule { .. }
                ) {
                    return true;
                }
            }
        }
    }
    false
}

/// Collects all regions nested inside `nid` (BFS/DFS).
pub(crate) fn collect_subtree_regions(module: &ZirModule, nid: NodeId) -> Vec<RegionId> {
    let mut stack = Vec::new();
    let _ = module
        .nodes
        .get(nid)
        .map(|node| push_child_regions(module, node.kind, &mut stack));
    let mut out = Vec::new();
    while let Some(rid) = stack.pop() {
        out.push(rid);
        let _ = module.regions.get(rid).map(|reg| {
            for n in reg.nodes.iter().filter_map(|&c| module.nodes.get(c)) {
                push_child_regions(module, n.kind, &mut stack);
            }
        });
    }
    out
}

/// Checks if `prod_nid`'s subtree is strictly total (pure, failure-free).
pub(crate) fn is_producer_strictly_total(module: &ZirModule, prod_nid: NodeId) -> bool {
    for rid in collect_subtree_regions(module, prod_nid) {
        for reg in module.regions.get(rid).into_iter() {
            for n in reg.nodes.iter().filter_map(|&nid| module.nodes.get(nid)) {
                if matches!(
                    n.kind,
                    NodeKind::PortCall { .. }
                        | NodeKind::ElseHandle { .. }
                        | NodeKind::Prim(PrimOp::AtomWrap(_) | PrimOp::Div | PrimOp::Mod)
                        | NodeKind::Apply { .. }
                ) {
                    return false;
                }
            }
        }
    }
    true
}

/// Unwrapped loop metadata for bare `Theta` or guarded `Gamma([br_zero, br_run { Theta }])`.
pub(crate) struct UnwrappedLoop {
    pub theta_node: NodeId,
    pub body_region: RegionId,
    pub guard_pred: Option<ValueId>,
    pub out_map: Vec<usize>,
    pub init_values: Vec<ValueId>,
    pub gamma_param_map: Vec<(ValueId, ValueId)>,
}

fn same_const_val(module: &ZirModule, a: ValueId, b: ValueId) -> bool {
    let (Some(na), Some(nb)) = (defining_node(module, a), defining_node(module, b)) else {
        return false;
    };
    match (
        module.nodes.get(na).map(|n| n.kind),
        module.nodes.get(nb).map(|n| n.kind),
    ) {
        (Some(NodeKind::Const(ca)), Some(NodeKind::Const(cb))) => {
            module.const_val(ca) == module.const_val(cb)
        }
        _ => false,
    }
}

fn resolve_gamma_param(v: ValueId, br_params: &[ValueId], gamma_ins: &[ValueId]) -> ValueId {
    if let Some(pos) = br_params.iter().position(|&p| p == v)
        && let Some(&outer) = gamma_ins.get(pos + 1)
    {
        return outer;
    }
    v
}

/// Unwraps a bare `Theta` or guarded `Gamma(pred, [br_zero, br_run { Theta }])`.
pub(crate) fn unwrap_loop_node(module: &ZirModule, outer_nid: NodeId) -> Option<UnwrappedLoop> {
    let node = module.nodes.get(outer_nid)?;
    match node.kind {
        NodeKind::Theta { body } => {
            let ins = module.node_inputs(outer_nid).unwrap_or(&[]).to_vec();
            let outs = module.node_outputs(outer_nid).unwrap_or(&[]);
            Some(UnwrappedLoop {
                theta_node: outer_nid,
                body_region: body,
                guard_pred: None,
                out_map: (0..outs.len()).collect(),
                init_values: ins,
                gamma_param_map: Vec::new(),
            })
        }
        NodeKind::Gamma { branches } => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            if brs.len() != 2 {
                return None;
            }
            let gamma_ins = module.node_inputs(outer_nid).unwrap_or(&[]);
            let pred = *gamma_ins.first()?;
            let (Some(br0), Some(br1)) = (module.regions.get(brs[0]), module.regions.get(brs[1]))
            else {
                return None;
            };
            if !br0.nodes.iter().all(|&n| {
                matches!(
                    module.nodes.get(n).map(|x| x.kind),
                    Some(NodeKind::Const(_))
                )
            }) {
                return None;
            }
            let mut thetas = br1.nodes.iter().copied().filter(|&n| {
                matches!(
                    module.nodes.get(n).map(|x| x.kind),
                    Some(NodeKind::Theta { .. })
                )
            });
            let theta_nid = thetas.next()?;
            if thetas.next().is_some() {
                return None;
            }
            let body = match module.nodes.get(theta_nid).map(|n| n.kind) {
                Some(NodeKind::Theta { body }) => body,
                _ => return None,
            };
            let theta_outs = module.node_outputs(theta_nid).unwrap_or(&[]);
            let theta_ins = module.node_inputs(theta_nid).unwrap_or(&[]);
            let init_values: Vec<ValueId> = theta_ins
                .iter()
                .map(|&v| resolve_gamma_param(v, &br1.params, gamma_ins))
                .collect();
            let mut map = Vec::with_capacity(br1.results.len());
            for (i, &r1) in br1.results.iter().enumerate() {
                let slot = theta_outs.iter().position(|&v| v == r1)?;
                let br0_v = resolve_gamma_param(br0.results[i], &br0.params, gamma_ins);
                if br0_v != init_values[slot] && !same_const_val(module, br0_v, init_values[slot]) {
                    return None;
                }
                map.push(slot);
            }
            let gamma_param_map: Vec<(ValueId, ValueId)> = br1
                .params
                .iter()
                .enumerate()
                .filter_map(|(i, &p)| gamma_ins.get(i + 1).map(|&outer| (p, outer)))
                .collect();
            Some(UnwrappedLoop {
                theta_node: theta_nid,
                body_region: body,
                guard_pred: Some(pred),
                out_map: map,
                init_values,
                gamma_param_map,
            })
        }
        _ => None,
    }
}

/// Attempts to extract a [`ProducerAutomaton`] from `outer_nid`.
pub(crate) fn extract_producer(
    module: &ZirModule,
    outer_nid: NodeId,
    max_emission_sites: usize,
) -> Option<ProducerAutomaton> {
    let uw = unwrap_loop_node(module, outer_nid)?;
    let (body_region, guard_pred) = (uw.body_region, uw.guard_pred);
    let theta_ins = &uw.init_values;
    let outer_outs = module.node_outputs(outer_nid).unwrap_or(&[]);
    let body = module.regions.get(body_region)?;
    if body.params.len() != theta_ins.len() || body.results.len() != theta_ins.len() + 1 {
        return None;
    }

    // Find a slot initialized by an empty ArrayMake() whose output is exposed by outer_node.
    let mut found: Option<(usize, NodeId, ValueId)> = None;
    for (outer_idx, &slot) in uw.out_map.iter().enumerate() {
        let Some(def_nid) = defining_node(module, theta_ins[slot]) else {
            continue;
        };
        let is_empty_arr = matches!(
            module.nodes.get(def_nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::ArrayMake))
        ) && module
            .node_inputs(def_nid)
            .is_some_and(|ins| ins.is_empty());
        if !is_empty_arr {
            continue;
        }
        if found.is_some() {
            return None; // Only single intermediate collection per producer for now.
        }
        found = Some((slot, def_nid, outer_outs[outer_idx]));
    }
    let (coll_slot, _empty_make_node, mid_value) = found?;

    // Verify all uses of the collection lineage inside body_region are ArrayPush or Gamma-result threading.
    let coll_param = body.params[coll_slot];
    let mut coll_vals = FastHashSet::default();
    coll_vals.insert(coll_param);
    let mut emission_sites = 0usize;
    if !validate_producer_region(
        module,
        body_region,
        &mut coll_vals,
        &mut emission_sites,
        max_emission_sites,
    ) {
        return None;
    }
    // The loop's coll_slot result must belong to coll_vals, and no other result may touch coll_vals.
    let coll_res = body.results[1 + coll_slot];
    if !coll_vals.contains(&coll_res) || emission_sites == 0 {
        return None;
    }
    for (idx, &rv) in body.results.iter().enumerate() {
        if idx != 1 + coll_slot && coll_vals.contains(&rv) {
            return None;
        }
    }

    let state_arity = theta_ins.len().saturating_sub(1) as u32;
    let proved_total = is_producer_strictly_total(module, outer_nid);
    Some(ProducerAutomaton {
        outer_node: outer_nid,
        guard_pred,
        body_region,
        coll_slot,
        mid_value,
        state_arity,
        proved_total,
        init_values: uw.init_values,
        gamma_param_map: uw.gamma_param_map,
    })
}

fn validate_producer_region(
    module: &ZirModule,
    rid: RegionId,
    coll_vals: &mut FastHashSet<ValueId>,
    emission_sites: &mut usize,
    max_sites: usize,
) -> bool {
    let Some(reg) = module.regions.get(rid) else {
        return false;
    };
    for (nid, node) in reg
        .nodes
        .iter()
        .filter_map(|&nid| module.nodes.get(nid).map(|n| (nid, n)))
    {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let touches_coll = ins.iter().any(|v| coll_vals.contains(v));
        match node.kind {
            NodeKind::Prim(PrimOp::ArrayPush) if touches_coll => {
                if ins.len() != 2 || !coll_vals.contains(&ins[0]) || coll_vals.contains(&ins[1]) {
                    return false;
                }
                *emission_sites += 1;
                if *emission_sites > max_sites {
                    return false;
                }
                let _ = module
                    .node_outputs(nid)
                    .and_then(|o| o.first())
                    .map(|&out| coll_vals.insert(out));
            }
            NodeKind::Gamma { branches } => {
                if touches_coll
                    || !validate_producer_gamma(
                        module,
                        nid,
                        branches,
                        coll_vals,
                        emission_sites,
                        max_sites,
                    )
                {
                    return false;
                }
            }
            NodeKind::Theta { .. } => {
                // Nested inner loops touching the collection are excluded in v1.
                if touches_coll {
                    return false;
                }
                for sub in collect_subtree_regions(module, nid) {
                    if let Some(sr) = module.regions.get(sub) {
                        for &sn in &sr.nodes {
                            if module
                                .node_inputs(sn)
                                .unwrap_or(&[])
                                .iter()
                                .any(|v| coll_vals.contains(v))
                            {
                                return false;
                            }
                        }
                    }
                }
            }
            _ => {
                if touches_coll {
                    return false;
                }
            }
        }
    }
    true
}

/// Returns the [`NodeId`] that defines `v`, if `v` is a `NodeOutput`.
pub(crate) fn defining_node(module: &ZirModule, v: ValueId) -> Option<NodeId> {
    match module.values.get(v)?.origin {
        zed_zir::ValueOrigin::NodeOutput { node, .. } => Some(node),
        zed_zir::ValueOrigin::RegionParam { .. } => None,
    }
}

/// Returns `true` iff `v` is a constant integer equal to `expected`.
pub(crate) fn is_const_int(module: &ZirModule, v: ValueId, expected: i64) -> bool {
    let Some(nid) = defining_node(module, v) else {
        return false;
    };
    let Some(NodeKind::Const(cid)) = module.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    matches!(module.consts.get(cid), Some(ConstVal::Int(i)) if i.to_i64() == Some(expected))
}

/// Returns `true` iff `v` is a constant boolean equal to `expected`.
pub(crate) fn is_const_bool(module: &ZirModule, v: ValueId, expected: bool) -> bool {
    let Some(nid) = defining_node(module, v) else {
        return false;
    };
    let Some(NodeKind::Const(cid)) = module.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    matches!(module.consts.get(cid), Some(ConstVal::Bool(b)) if *b == expected)
}

pub(crate) use super::extract_consumer::extract_consumer;

fn validate_producer_gamma(
    module: &ZirModule,
    nid: NodeId,
    branches: zed_zir::IdSpan,
    coll_vals: &mut FastHashSet<ValueId>,
    emission_sites: &mut usize,
    max_sites: usize,
) -> bool {
    let Some(brs) = module.gamma_branches(branches) else {
        return false;
    };
    for &br in brs {
        if !validate_producer_region(module, br, coll_vals, emission_sites, max_sites) {
            return false;
        }
    }
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    for (oi, &ov) in outs.iter().enumerate() {
        let is_c = |&br: &RegionId| {
            module
                .regions
                .get(br)
                .and_then(|r| r.results.get(oi))
                .is_some_and(|rv| coll_vals.contains(rv))
        };
        let any_coll = brs.iter().any(is_c);
        let all_coll = brs.iter().all(is_c);
        if any_coll != all_coll {
            return false;
        }
        if all_coll {
            coll_vals.insert(ov);
        }
    }
    true
}
