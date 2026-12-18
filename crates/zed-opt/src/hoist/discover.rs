//! Strictly iterative `O(V + E)` general `Theta` loop-invariant subgraph
//! discovery for multi-node pure chains, invariant lengths, row offsets, and
//! statically total `RecordGet`/`TupleGet` projections.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    NodeId, NodeKind, PrimOp, Purity, RegionId, RegionKind, ValueId, ZirModule, ZirType,
    validate_module,
};

use super::model::{HoistDirective, HoistError, HoistKind, HoistOutcome, HoistPlan};
use super::pass::hoist_invariant_subgraphs;
use super::region::{
    RegionTree, build_region_tree, build_theta_invariant_param_map, compute_region_topo_orders,
    is_node_fallible, region_dominates,
};

struct ThetaStep {
    body: RegionId,
    owner: NodeId,
    parent: RegionId,
    parent_depth: u16,
}

struct Candidate {
    node: NodeId,
    target_depth: u16,
    is_const: bool,
}

struct DiscoveryCtx<'a> {
    module: &'a ZirModule,
    tree: &'a RegionTree,
    inv_param_map: &'a FastHashMap<ValueId, ValueId>,
    non_zero: &'a FastHashSet<NodeId>,
    discharged: &'a FastHashSet<NodeId>,
    secret: &'a FastHashSet<NodeId>,
    impure: &'a FastHashSet<NodeId>,
}

/// Discovers all safe, zero-allocation loop-invariant pure subgraphs across
/// every non-`@cryptosafe` `Theta` loop in `module`, computing each node's
/// shallowest legal target depth in strictly iterative `O(V + E)` time.
///
/// Covers multi-node pure arithmetic/boolean/bitwise chains, invariant
/// `ArrayLen`/`BytesLen`/`StrLen`/`MapLen`/`SetLen`/`RangeLen` queries,
/// nested-loop row offsets, statically total `RecordGet`/`TupleGet`
/// projections, and support `Const` nodes feeding hoisted chains.
///
/// # Errors
/// Returns [`HoistError::InvalidInputModule`] if `module` fails ZIR validation.
pub fn discover_theta_invariant_plan(
    module: &ZirModule,
    known_non_zero_trip_loops: &FastHashSet<NodeId>,
    discharged_fallible_nodes: &FastHashSet<NodeId>,
    secret_nodes: &FastHashSet<NodeId>,
    impure_nodes: &FastHashSet<NodeId>,
) -> Result<HoistPlan, HoistError> {
    validate_module(module)?;
    let tree = build_region_tree(module);
    let inv_param_map = build_theta_invariant_param_map(module);
    let region_orders = compute_region_topo_orders(module);
    let mut effective_region: Vec<RegionId> = module
        .values
        .iter_enumerated()
        .map(|(_, v)| v.region)
        .collect();

    let ctx = DiscoveryCtx {
        module,
        tree: &tree,
        inv_param_map: &inv_param_map,
        non_zero: known_non_zero_trip_loops,
        discharged: discharged_fallible_nodes,
        secret: secret_nodes,
        impure: impure_nodes,
    };

    let mut candidates: Vec<Candidate> = Vec::new();
    for &rid in &tree.preorder {
        if tree.loop_depth[rid.index()] == 0
            || tree.in_crypto[rid.index()]
            || tree.in_cond[rid.index()]
        {
            continue;
        }
        let chain = theta_ancestor_chain(module, rid, &tree);
        if chain.is_empty() {
            continue;
        }
        for &nid in &region_orders[rid.index()] {
            if let Some((target_depth, target_region, is_const)) =
                evaluate_candidate(&ctx, nid, &chain, &effective_region)
            {
                for &out_v in module.node_outputs(nid).unwrap_or(&[]) {
                    effective_region[out_v.index()] = target_region;
                }
                candidates.push(Candidate {
                    node: nid,
                    target_depth,
                    is_const,
                });
            }
        }
    }

    let directives = prune_unused_const_candidates(module, &candidates, &inv_param_map);
    Ok(HoistPlan {
        directives,
        known_non_zero_trip_loops: known_non_zero_trip_loops.clone(),
        discharged_fallible_nodes: discharged_fallible_nodes.clone(),
        secret_nodes: secret_nodes.clone(),
        impure_nodes: impure_nodes.clone(),
    })
}

/// Discovers and hoists all safe, zero-allocation loop-invariant pure
/// subgraphs out of `Theta` loops, returning both the validated
/// [`HoistOutcome`] and the synthesized [`HoistPlan`] (ready for
/// [`crate::hoist::build_hoist_cert`]).
///
/// # Errors
/// Returns [`HoistError`] if input or post-hoist ZIR validation fails.
pub fn hoist_theta_invariants(
    module: &ZirModule,
    known_non_zero_trip_loops: &FastHashSet<NodeId>,
    discharged_fallible_nodes: &FastHashSet<NodeId>,
    secret_nodes: &FastHashSet<NodeId>,
    impure_nodes: &FastHashSet<NodeId>,
) -> Result<(HoistOutcome, HoistPlan), HoistError> {
    let plan = discover_theta_invariant_plan(
        module,
        known_non_zero_trip_loops,
        discharged_fallible_nodes,
        secret_nodes,
        impure_nodes,
    )?;
    let outcome = hoist_invariant_subgraphs(module, &plan)?;
    Ok((outcome, plan))
}

fn theta_ancestor_chain(module: &ZirModule, start: RegionId, tree: &RegionTree) -> Vec<ThetaStep> {
    let mut chain = Vec::new();
    let mut cur = start;
    while module
        .regions
        .get(cur)
        .is_some_and(|r| r.kind == RegionKind::ThetaBody)
    {
        let (Some(owner), Some(parent)) = (
            tree.owner_node[cur.index()],
            tree.parent_region[cur.index()],
        ) else {
            break;
        };
        chain.push(ThetaStep {
            body: cur,
            owner,
            parent,
            parent_depth: tree.loop_depth[parent.index()],
        });
        cur = parent;
    }
    chain
}

fn evaluate_candidate(
    ctx: &DiscoveryCtx<'_>,
    nid: NodeId,
    chain: &[ThetaStep],
    effective_region: &[RegionId],
) -> Option<(u16, RegionId, bool)> {
    let node = ctx.module.nodes.get(nid)?;
    if ctx.secret.contains(&nid) || ctx.impure.contains(&nid) {
        return None;
    }
    let outputs = ctx.module.node_outputs(nid).unwrap_or(&[]);
    if outputs.is_empty() || outputs_impure_or_state(ctx.module, outputs) {
        return None;
    }
    let is_const = match node.kind {
        NodeKind::Const(_) => true,
        NodeKind::Prim(op) if is_zero_alloc_hoistable_prim(op) => false,
        _ => return None,
    };

    let mut max_steps = trap_safe_step_limit(ctx, nid, node.kind, outputs, chain);
    if max_steps == 0 {
        return None;
    }

    for &inp in ctx.module.node_inputs(nid).unwrap_or(&[]) {
        max_steps = max_steps.min(input_hoist_steps(
            ctx,
            inp,
            chain,
            max_steps,
            effective_region,
        ));
        if max_steps == 0 {
            return None;
        }
    }

    let target = &chain[max_steps - 1];
    Some((target.parent_depth, target.parent, is_const))
}

fn outputs_impure_or_state(module: &ZirModule, outputs: &[ValueId]) -> bool {
    outputs.iter().any(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity != Purity::Pure || matches!(f.ty, ZirType::State(_)))
    })
}

fn trap_safe_step_limit(
    ctx: &DiscoveryCtx<'_>,
    nid: NodeId,
    kind: NodeKind,
    outputs: &[ValueId],
    chain: &[ThetaStep],
) -> usize {
    let out_admits_atom = outputs.iter().any(|&v| {
        ctx.module
            .edge_fact(v)
            .is_some_and(|f| crate::laws::guards::type_admits_atom(&f.ty))
    });
    let fallible = (is_node_fallible(ctx.module, nid, kind) || out_admits_atom)
        && !ctx.discharged.contains(&nid);
    if !fallible {
        return chain.len();
    }
    chain
        .iter()
        .take_while(|step| ctx.non_zero.contains(&step.owner))
        .count()
}

fn input_hoist_steps(
    ctx: &DiscoveryCtx<'_>,
    inp: ValueId,
    chain: &[ThetaStep],
    limit: usize,
    effective_region: &[RegionId],
) -> usize {
    let mut cur = inp;
    let mut step = 0usize;
    while step < limit {
        let def_reg = effective_region[cur.index()];
        if def_reg != chain[step].body {
            if region_dominates(def_reg, chain[step].parent, ctx.tree) {
                step += 1;
                continue;
            }
            break;
        }
        let Some(&outer) = ctx.inv_param_map.get(&cur) else {
            break;
        };
        cur = outer;
        step += 1;
    }
    step
}

fn prune_unused_const_candidates(
    module: &ZirModule,
    candidates: &[Candidate],
    inv_param_map: &FastHashMap<ValueId, ValueId>,
) -> Vec<HoistDirective> {
    let mut val_to_const_idx: FastHashMap<ValueId, usize> = FastHashMap::default();
    for (idx, cand) in candidates.iter().enumerate() {
        if cand.is_const {
            for &out_v in module.node_outputs(cand.node).unwrap_or(&[]) {
                val_to_const_idx.insert(out_v, idx);
            }
        }
    }
    let mut keep = vec![false; candidates.len()];
    for idx in (0..candidates.len()).rev() {
        if !candidates[idx].is_const {
            keep[idx] = true;
        }
        if keep[idx] {
            for &inp in module.node_inputs(candidates[idx].node).unwrap_or(&[]) {
                let mut cur = inp;
                loop {
                    if let Some(&ci) = val_to_const_idx.get(&cur) {
                        keep[ci] = true;
                    }
                    let Some(&outer) = inv_param_map.get(&cur) else {
                        break;
                    };
                    cur = outer;
                }
            }
        }
    }
    candidates
        .iter()
        .enumerate()
        .filter_map(|(idx, cand)| {
            keep[idx].then_some(HoistDirective {
                node: cand.node,
                kind: HoistKind::LoopInvariant {
                    target_depth: cand.target_depth,
                    lazy_guarded: false,
                },
            })
        })
        .collect()
}

const fn is_zero_alloc_hoistable_prim(op: PrimOp) -> bool {
    use PrimOp as P;
    matches!(
        op,
        P::Add
            | P::Sub
            | P::Mul
            | P::Div
            | P::Mod
            | P::Neg
            | P::Abs
            | P::Eq
            | P::Ne
            | P::Lt
            | P::Le
            | P::Gt
            | P::Ge
            | P::And
            | P::Or
            | P::Not
            | P::Xor
            | P::BitAnd
            | P::BitOr
            | P::BitXor
            | P::BitNot
            | P::TupleGet(_)
            | P::RecordGet(_)
            | P::ArrayLen
            | P::BytesLen
            | P::StrLen
            | P::StrByteLen
            | P::MapLen
            | P::MapContains
            | P::SetLen
            | P::SetContains
            | P::RangeLen
            | P::RangeContains
            | P::AtomIs(_)
            | P::IsAnyAtom
            | P::CastToF64
            | P::CastToF32
            | P::TargetHasIntrinsic(_)
    )
}

#[cfg(test)]
#[path = "discover_tests.rs"]
mod tests;
