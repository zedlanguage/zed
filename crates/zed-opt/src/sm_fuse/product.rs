//! Product-automaton eligibility, budget enforcement, and inter-procedural
//! `consume(produce(input))` candidate discovery for Law M4.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::inline_small_clone::push_child_regions;

use super::SmFuseConfig;
use super::extract::{
    ConsumerAutomaton, ProducerAutomaton, collect_subtree_regions, extract_consumer,
    extract_producer, violates_isolation,
};

/// A validated intra-procedural producer-consumer pair ready for product synthesis.
#[derive(Clone, Debug)]
pub(crate) struct ProductCandidate {
    /// Owning function.
    pub func: FuncId,
    /// Enclosing region containing both `producer.outer_node` and `consumer.outer_node`.
    pub region: RegionId,
    /// Extracted producer state machine.
    pub producer: ProducerAutomaton,
    /// Extracted consumer state machine.
    pub consumer: ConsumerAutomaton,
    /// `true` iff consumer early exit may short-circuit the producer loop.
    pub early_exit_short_circuit: bool,
}

/// An inter-procedural `consume(produce(input))` call pair in `caller`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct InterProcCandidate {
    /// Caller function containing the pipeline.
    pub caller: FuncId,
    /// Enclosing region containing the calls.
    pub region: RegionId,
    /// Optional producer call node (`Apply { target: Direct(prod_fn) }`).
    pub prod_call: Option<(NodeId, FuncId)>,
    /// Optional consumer call node (`Apply { target: Direct(cons_fn) }`).
    pub cons_call: Option<(NodeId, FuncId)>,
}

/// Discovers the first eligible intra-procedural [`ProductCandidate`] in `fid`.
pub(crate) fn find_intra_proc_candidate(
    module: &ZirModule,
    fid: FuncId,
    cfg: &SmFuseConfig,
) -> Option<ProductCandidate> {
    if module.is_cryptosafe_func(fid) || module.is_memoized_func(fid) {
        return None;
    }
    let func = module.funcs.get(fid)?;
    let mut stack = vec![func.body];
    while let Some(rid) = stack.pop() {
        for reg in module.regions.get(rid).into_iter() {
            for (pi, &prod_nid) in reg.nodes.iter().enumerate() {
                let Some(producer) =
                    extract_producer(module, prod_nid, cfg.max_emission_sites_per_step)
                else {
                    continue;
                };
                if violates_isolation(module, fid, prod_nid) {
                    continue;
                }
                for &cons_nid in &reg.nodes[pi + 1..] {
                    let Some(consumer) = extract_consumer(module, cons_nid, producer.mid_value)
                    else {
                        continue;
                    };
                    if violates_isolation(module, fid, cons_nid) {
                        continue;
                    }
                    if intermediate_escapes(module, fid, producer.mid_value, &consumer) {
                        continue;
                    }
                    let total_state_vars = usize::try_from(producer.state_arity)
                        .unwrap_or(usize::MAX)
                        .saturating_add(usize::try_from(consumer.state_arity).unwrap_or(usize::MAX))
                        .saturating_add(usize::from(consumer.early_exit.is_some()));
                    if total_state_vars > cfg.max_product_state_vars {
                        continue;
                    }
                    // Check that producer has no intervening side effects or dependencies
                    // that depend on consumer (guaranteed since pi < ci in topo order),
                    // and consumer inputs (except mid/len) are available before producer.
                    if !consumer_inits_available_before_producer(
                        module, rid, pi, &producer, &consumer,
                    ) {
                        continue;
                    }
                    let early_exit_short_circuit =
                        consumer.early_exit.is_some() && producer.proved_total;
                    return Some(ProductCandidate {
                        func: fid,
                        region: rid,
                        producer,
                        consumer,
                        early_exit_short_circuit,
                    });
                }
            }
            for n in reg.nodes.iter().filter_map(|&nid| module.nodes.get(nid)) {
                push_child_regions(module, n.kind, &mut stack);
            }
        }
    }
    None
}

/// Verifies that every external value read by `consumer` (excluding `mid_value` and
/// `ArrayLen(mid)` guard nodes) is defined before `producer` in `rid` (or in an ancestor region).
fn consumer_inits_available_before_producer(
    module: &ZirModule,
    rid: RegionId,
    prod_pos: usize,
    producer: &ProducerAutomaton,
    consumer: &ConsumerAutomaton,
) -> bool {
    let Some(reg) = module.regions.get(rid) else {
        return false;
    };
    let mut forbidden_defs = FastHashSet::default();
    for &nid in &reg.nodes[prod_pos..] {
        if nid == consumer.outer_node
            || consumer.len_nodes.contains(&nid)
            || matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Const(_))
            )
        {
            continue;
        }
        for &out in module.node_outputs(nid).unwrap_or(&[]) {
            forbidden_defs.insert(out);
        }
    }
    for &v in &consumer.init_values {
        if forbidden_defs.contains(&v) {
            return false;
        }
    }
    let mut sub_regs = collect_subtree_regions(module, consumer.theta_node);
    sub_regs.push(consumer.body_region);
    let sub_set: FastHashSet<RegionId> = sub_regs.iter().copied().collect();
    for sreg in sub_regs.iter().filter_map(|&sr| module.regions.get(sr)) {
        for &nid in &sreg.nodes {
            for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                if inp == producer.mid_value {
                    continue;
                }
                if module.values.get(inp).is_some_and(|def| {
                    !sub_set.contains(&def.region) && forbidden_defs.contains(&inp)
                }) {
                    return false;
                }
            }
        }
    }
    true
}

/// Discovers an inter-procedural `consume(produce(input))` candidate in `caller`.
pub(crate) fn find_inter_proc_candidate(
    module: &ZirModule,
    caller: FuncId,
    cfg: &SmFuseConfig,
) -> Option<InterProcCandidate> {
    if module.is_cryptosafe_func(caller) || module.is_memoized_func(caller) {
        return None;
    }
    let func = module.funcs.get(caller)?;
    let mut stack = vec![func.body];
    while let Some(rid) = stack.pop() {
        for reg in module.regions.get(rid).into_iter() {
            if let Some(cand) = find_inter_proc_in_region(module, caller, rid, &reg.nodes, cfg) {
                return Some(cand);
            }
            for n in reg.nodes.iter().filter_map(|&nid| module.nodes.get(nid)) {
                push_child_regions(module, n.kind, &mut stack);
            }
        }
    }
    None
}

fn find_inter_proc_in_region(
    module: &ZirModule,
    caller: FuncId,
    rid: RegionId,
    nodes: &[NodeId],
    cfg: &SmFuseConfig,
) -> Option<InterProcCandidate> {
    for (pi, &prod_nid) in nodes.iter().enumerate() {
        let pnode = module.nodes.get(prod_nid)?;
        let prod_call = match pnode.kind {
            NodeKind::Apply {
                target: ApplyTarget::Direct(pf),
            } if pf != caller && callee_eligible(module, pf, cfg.max_callee_nodes) => {
                Some((prod_nid, pf))
            }
            _ => None,
        };
        let Some(&mid_val) = module.node_outputs(prod_nid).and_then(|o| o.first()) else {
            continue;
        };
        if !is_array_value(module, mid_val) {
            continue;
        }
        for &cons_nid in &nodes[pi + 1..] {
            let Some(cnode) = module.nodes.get(cons_nid) else {
                continue;
            };
            let cons_call = match cnode.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(cf),
                } if cf != caller && callee_eligible(module, cf, cfg.max_callee_nodes) => {
                    Some((cons_nid, cf))
                }
                _ => None,
            };
            if prod_call.is_none() && cons_call.is_none() {
                continue;
            }
            if !module
                .node_inputs(cons_nid)
                .unwrap_or(&[])
                .contains(&mid_val)
            {
                continue;
            }
            return Some(InterProcCandidate {
                caller,
                region: rid,
                prod_call,
                cons_call,
            });
        }
    }
    None
}

fn is_array_value(module: &ZirModule, v: ValueId) -> bool {
    module
        .edge_fact(v)
        .is_some_and(|f| matches!(f.ty, zed_zir::ZirType::Array(_)))
}

/// Checks if a callee function is small, non-recursive, and isolation-clean for inlining.
fn callee_eligible(module: &ZirModule, fid: FuncId, max_nodes: usize) -> bool {
    if module.is_cryptosafe_func(fid) || module.is_memoized_func(fid) {
        return false;
    }
    let Some(func) = module.funcs.get(fid) else {
        return false;
    };
    let mut stack = vec![func.body];
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        for reg in module.regions.get(rid).into_iter() {
            for n in reg.nodes.iter().filter_map(|&nid| module.nodes.get(nid)) {
                count += 1;
                if count > max_nodes {
                    return false;
                }
                match n.kind {
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(target_f),
                    } if target_f == fid => return false,
                    NodeKind::PortCall { .. }
                    | NodeKind::ParFork { .. }
                    | NodeKind::ParBool { .. }
                    | NodeKind::DagSchedule { .. } => return false,
                    _ => push_child_regions(module, n.kind, &mut stack),
                }
            }
        }
    }
    count > 0
}

/// Checks whether `mid_value` escapes outside `cons` inside function `fid`.
pub(crate) fn intermediate_escapes(
    module: &ZirModule,
    fid: FuncId,
    mid_value: ValueId,
    cons: &ConsumerAutomaton,
) -> bool {
    let Some(func) = module.funcs.get(fid) else {
        return true;
    };
    let cons_regions: FastHashSet<RegionId> = collect_subtree_regions(module, cons.outer_node)
        .into_iter()
        .collect();
    let mut allowed: FastHashSet<NodeId> = FastHashSet::default();
    allowed.insert(cons.outer_node);
    let mut users: FastHashMap<ValueId, Vec<NodeId>> = FastHashMap::default();
    let mut escaped_results: FastHashSet<ValueId> = FastHashSet::default();
    let mut stack = vec![func.body];
    while let Some(rid) = stack.pop() {
        let _ = module.regions.get(rid).map(|reg| {
            if !cons_regions.contains(&rid) {
                escaped_results.extend(&reg.results);
            }
            for &nid in &reg.nodes {
                if cons_regions.contains(&rid) {
                    allowed.insert(nid);
                }
                for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                    users.entry(inp).or_default().push(nid);
                }
                let _ = module
                    .nodes
                    .get(nid)
                    .map(|n| push_child_regions(module, n.kind, &mut stack));
            }
        });
    }
    if escaped_results.contains(&mid_value) {
        return true;
    }
    for &u in users.get(&mid_value).map_or(&[][..], Vec::as_slice) {
        if allowed.contains(&u) {
            continue;
        }
        let is_len = cons.len_nodes.contains(&u);
        if !is_len {
            return true;
        }
        for &lv in module.node_outputs(u).unwrap_or(&[]) {
            if escaped_results.contains(&lv) {
                return true;
            }
            for &lu in users.get(&lv).map_or(&[][..], Vec::as_slice) {
                if allowed.contains(&lu) {
                    continue;
                }
                // Allow guard comparison (and optional And/Gamma) feeding cons.outer_node only.
                if !feeds_only_allowed(module, lu, &allowed, &users, &escaped_results, 0) {
                    return true;
                }
            }
        }
    }
    false
}

fn feeds_only_allowed(
    module: &ZirModule,
    nid: NodeId,
    allowed: &FastHashSet<NodeId>,
    users: &FastHashMap<ValueId, Vec<NodeId>>,
    escaped_results: &FastHashSet<ValueId>,
    depth: u8,
) -> bool {
    if depth > 3 {
        return false;
    }
    let is_guard_op = matches!(
        module.nodes.get(nid).map(|n| n.kind),
        Some(
            NodeKind::Prim(
                PrimOp::Lt
                    | PrimOp::Gt
                    | PrimOp::Le
                    | PrimOp::Ge
                    | PrimOp::Eq
                    | PrimOp::Ne
                    | PrimOp::And
            ) | NodeKind::Gamma { .. }
        )
    );
    if !is_guard_op {
        return false;
    }
    module.node_outputs(nid).unwrap_or(&[]).iter().all(|v| {
        !escaped_results.contains(v)
            && users.get(v).is_some_and(|us| {
                us.iter().all(|u| {
                    allowed.contains(u)
                        || feeds_only_allowed(
                            module,
                            *u,
                            allowed,
                            users,
                            escaped_results,
                            depth + 1,
                        )
                })
            })
    })
}
