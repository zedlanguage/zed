//! Strictly iterative `O(V + E)` trap-safe RVSDG hoisting implementation.

#![forbid(unsafe_code)]

use std::collections::hash_map::Entry;

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    IdSpan, NodeId, NodeKind, Purity, RegionId, RegionKind, ValueId, ZirModule, ZirType,
    validate_module,
};

use super::model::{
    HoistDirective, HoistError, HoistKind, HoistOutcome, HoistPlan, HoistRefusal,
    HoistRefusalReason, HoistReport, HoistWitness,
};
use super::region::{
    RegionTree, build_region_tree, build_theta_invariant_param_map, compute_hoist_digest,
    compute_region_topo_orders, is_node_fallible, region_dominates,
};

/// Runs strictly iterative `O(V + E)` soft-reactive hoisting over `module` according
/// to `plan`, independently re-verifying purity, `@cryptosafe`/`#secret` ceilings,
/// trap safety, and loop-invariance before moving any node.
pub fn hoist_invariant_subgraphs(
    module: &ZirModule,
    plan: &HoistPlan,
) -> Result<HoistOutcome, HoistError> {
    validate_module(module)?;
    let mut out = module.clone();
    let tree = build_region_tree(&out);
    let inv_param_map = build_theta_invariant_param_map(&out);
    let region_orders = compute_region_topo_orders(&out);

    let (directives_by_node, mut refusals) = index_directives(&out, plan);
    let mut witnesses: Vec<HoistWitness> = Vec::new();
    let mut lazy_guarded_nodes: Vec<NodeId> = Vec::new();
    let mut hoisted_init_once = 0usize;
    let mut hoisted_loop_invariant = 0usize;

    let mut removed_from_orig = vec![false; out.nodes.len()];
    let mut hoist_before: FastHashMap<NodeId, Vec<NodeId>> = FastHashMap::default();

    for &rid in &tree.preorder {
        for &nid in &region_orders[rid.index()] {
            let (Some(&dir), Some(&node)) = (directives_by_node.get(&nid), out.nodes.get(nid))
            else {
                continue;
            };
            match evaluate_and_apply_hoist(
                &mut out,
                dir,
                node.kind,
                rid,
                &tree,
                &inv_param_map,
                plan,
                &mut removed_from_orig,
                &mut hoist_before,
            )? {
                SingleOutcome::Hoisted(w) => {
                    match w.kind {
                        HoistKind::InitOnce => hoisted_init_once += 1,
                        HoistKind::LoopInvariant { .. } => hoisted_loop_invariant += 1,
                    }
                    witnesses.push(w);
                }
                SingleOutcome::LazyGuarded => lazy_guarded_nodes.push(nid),
                SingleOutcome::Refused(reason) => refusals.push(HoistRefusal { node: nid, reason }),
            }
        }
    }

    if !hoist_before.is_empty() {
        rebuild_region_node_lists(&mut out, &removed_from_orig, &hoist_before);
    }

    validate_module(&out).map_err(HoistError::PostHoistValidationFailed)?;
    let hoist_digest = compute_hoist_digest(&witnesses, &lazy_guarded_nodes, &refusals);
    let refused_unsafe_count = refusals.len();
    Ok(HoistOutcome {
        module: out,
        report: HoistReport {
            witnesses,
            refusals,
            lazy_guarded_nodes,
            hoisted_init_once,
            hoisted_loop_invariant,
            refused_unsafe_count,
            hoist_digest,
        },
    })
}

enum SingleOutcome {
    Hoisted(HoistWitness),
    LazyGuarded,
    Refused(HoistRefusalReason),
}

fn index_directives(
    module: &ZirModule,
    plan: &HoistPlan,
) -> (FastHashMap<NodeId, HoistDirective>, Vec<HoistRefusal>) {
    let mut map = FastHashMap::default();
    let mut refusals = Vec::new();
    for &dir in &plan.directives {
        if dir.node.index() >= module.nodes.len() {
            refusals.push(HoistRefusal {
                node: dir.node,
                reason: HoistRefusalReason::NodeOutOfBounds,
            });
            continue;
        }
        match map.entry(dir.node) {
            Entry::Vacant(slot) => {
                slot.insert(dir);
            }
            Entry::Occupied(_) => {
                refusals.push(HoistRefusal {
                    node: dir.node,
                    reason: HoistRefusalReason::DuplicateDirective,
                });
            }
        }
    }
    (map, refusals)
}

#[expect(
    clippy::too_many_arguments,
    reason = "independently checks safety, trap-safety, and invariance before splicing one node"
)]
fn evaluate_and_apply_hoist(
    out: &mut ZirModule,
    dir: HoistDirective,
    node_kind: NodeKind,
    from_region: RegionId,
    tree: &RegionTree,
    inv_param_map: &FastHashMap<ValueId, ValueId>,
    plan: &HoistPlan,
    removed_from_orig: &mut [bool],
    hoist_before: &mut FastHashMap<NodeId, Vec<NodeId>>,
) -> Result<SingleOutcome, HoistError> {
    let nid = dir.node;
    let from_depth = tree.loop_depth[from_region.index()];
    if from_depth == 0 {
        return Ok(SingleOutcome::Refused(HoistRefusalReason::NotInLoop));
    }
    let (target_depth, lazy_guarded) = match dir.kind {
        HoistKind::InitOnce => (0u16, false),
        HoistKind::LoopInvariant {
            target_depth,
            lazy_guarded,
        } => (target_depth, lazy_guarded),
    };
    if target_depth >= from_depth {
        return Ok(SingleOutcome::Refused(
            HoistRefusalReason::TargetDepthNotShallower,
        ));
    }
    if let Some(reason) = check_node_safety(out, nid, node_kind, from_region, tree, plan) {
        return Ok(SingleOutcome::Refused(reason));
    }
    let Some((target_region, anchor_theta, crossed_thetas, crossed_regions)) =
        find_hoist_target(out, from_region, target_depth, tree)
    else {
        return Ok(SingleOutcome::Refused(
            HoistRefusalReason::ConditionalRegion,
        ));
    };
    if let Some(trap_outcome) =
        check_trap_safety(out, nid, node_kind, lazy_guarded, &crossed_thetas, plan)
    {
        return Ok(trap_outcome);
    }

    let orig_inputs: Vec<ValueId> = out.node_inputs(nid).unwrap_or(&[]).to_vec();
    let Some((remapped, remap_count)) = remap_inputs_for_target(
        out,
        &orig_inputs,
        target_region,
        &crossed_regions,
        inv_param_map,
        tree,
    ) else {
        return Ok(SingleOutcome::Refused(
            HoistRefusalReason::LoopVariantDependency,
        ));
    };

    apply_hoist_splice(
        out,
        nid,
        target_region,
        anchor_theta,
        &remapped,
        removed_from_orig,
        hoist_before,
    )?;

    Ok(SingleOutcome::Hoisted(HoistWitness {
        node: nid,
        from_region,
        to_region: target_region,
        from_depth,
        to_depth: target_depth,
        kind: dir.kind,
        remapped_inputs: remap_count,
    }))
}

fn check_trap_safety(
    out: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    lazy_guarded: bool,
    crossed_thetas: &[NodeId],
    plan: &HoistPlan,
) -> Option<SingleOutcome> {
    let out_admits_atom = out.node_outputs(nid).unwrap_or(&[]).iter().any(|&v| {
        out.edge_fact(v)
            .is_some_and(|f| crate::laws::guards::type_admits_atom(&f.ty))
    });
    let fallible = (is_node_fallible(out, nid, kind) || out_admits_atom)
        && !plan.discharged_fallible_nodes.contains(&nid);
    if !fallible {
        return None;
    }
    let any_zero_trip = crossed_thetas
        .iter()
        .any(|t| !plan.known_non_zero_trip_loops.contains(t));
    if !any_zero_trip {
        return None;
    }
    if lazy_guarded {
        Some(SingleOutcome::LazyGuarded)
    } else {
        Some(SingleOutcome::Refused(
            HoistRefusalReason::FallibleInZeroTripLoop,
        ))
    }
}

fn check_node_safety(
    out: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    from_region: RegionId,
    tree: &RegionTree,
    plan: &HoistPlan,
) -> Option<HoistRefusalReason> {
    if plan.secret_nodes.contains(&nid) || tree.in_crypto[from_region.index()] {
        return Some(HoistRefusalReason::SecretOrCryptosafe);
    }
    let out_impure = out.node_outputs(nid).unwrap_or(&[]).iter().any(|&v| {
        out.edge_fact(v)
            .is_some_and(|f| f.purity != Purity::Pure || matches!(f.ty, ZirType::State(_)))
    });
    if matches!(kind, NodeKind::PortCall { .. }) || out_impure || plan.impure_nodes.contains(&nid) {
        return Some(HoistRefusalReason::ImpureNode);
    }
    if tree.in_cond[from_region.index()] {
        return Some(HoistRefusalReason::ConditionalRegion);
    }
    if !matches!(kind, NodeKind::Const(_) | NodeKind::Prim(_)) {
        return Some(HoistRefusalReason::UnsupportedNodeKind);
    }
    None
}

type HoistTarget = (RegionId, NodeId, Vec<NodeId>, FastHashSet<RegionId>);

fn find_hoist_target(
    module: &ZirModule,
    from_region: RegionId,
    target_depth: u16,
    tree: &RegionTree,
) -> Option<HoistTarget> {
    let mut cur = from_region;
    let mut crossed_thetas = Vec::new();
    let mut crossed_regions = FastHashSet::default();
    let mut last_anchor = None;

    while tree.loop_depth[cur.index()] > target_depth {
        if module.regions.get(cur)?.kind != RegionKind::ThetaBody {
            return None;
        }
        crossed_regions.insert(cur);
        let owner = tree.owner_node[cur.index()]?;
        let parent = tree.parent_region[cur.index()]?;
        crossed_thetas.push(owner);
        last_anchor = Some(owner);
        cur = parent;
    }
    Some((cur, last_anchor?, crossed_thetas, crossed_regions))
}

fn remap_inputs_for_target(
    out: &ZirModule,
    orig_inputs: &[ValueId],
    target_region: RegionId,
    crossed_regions: &FastHashSet<RegionId>,
    inv_param_map: &FastHashMap<ValueId, ValueId>,
    tree: &RegionTree,
) -> Option<(Vec<ValueId>, usize)> {
    let mut remapped = Vec::with_capacity(orig_inputs.len());
    let mut remap_count = 0usize;
    for &inp in orig_inputs {
        let mut cur = inp;
        while let Some(def) = out.values.get(cur) {
            if !crossed_regions.contains(&def.region) {
                break;
            }
            let &outer = inv_param_map.get(&cur)?;
            cur = outer;
        }
        let def_region = out.values.get(cur)?.region;
        if !region_dominates(def_region, target_region, tree) {
            return None;
        }
        if cur != inp {
            remap_count += 1;
        }
        remapped.push(cur);
    }
    Some((remapped, remap_count))
}

fn apply_hoist_splice(
    out: &mut ZirModule,
    nid: NodeId,
    target_region: RegionId,
    anchor_theta: NodeId,
    remapped_inputs: &[ValueId],
    removed_from_orig: &mut [bool],
    hoist_before: &mut FastHashMap<NodeId, Vec<NodeId>>,
) -> Result<(), HoistError> {
    let (Ok(start), Ok(len)) = (
        u32::try_from(out.value_pool.len()),
        u32::try_from(remapped_inputs.len()),
    ) else {
        return Err(HoistError::CapacityOverflow("value_pool"));
    };
    out.value_pool.extend_from_slice(remapped_inputs);

    let out_vids: Vec<ValueId> = out.node_outputs(nid).unwrap_or(&[]).to_vec();
    if let Some(node) = out.nodes.get_mut(nid) {
        node.region = target_region;
        node.inputs = IdSpan::new(start, len);
    }
    for vid in out_vids {
        if let Some(vdef) = out.values.get_mut(vid) {
            vdef.region = target_region;
        }
        if let Some(fact) = out.edge_facts.get_mut(vid.index())
            && fact.alias == zed_zir::AliasClass::Unique
        {
            fact.alias = zed_zir::AliasClass::Shared;
        }
    }
    removed_from_orig[nid.index()] = true;
    hoist_before.entry(anchor_theta).or_default().push(nid);
    Ok(())
}

fn rebuild_region_node_lists(
    out: &mut ZirModule,
    removed_from_orig: &[bool],
    hoist_before: &FastHashMap<NodeId, Vec<NodeId>>,
) {
    for (_, reg) in out.regions.iter_enumerated_mut() {
        let mut next = Vec::with_capacity(reg.nodes.len());
        for &nid in &reg.nodes {
            if let Some(lifted) = hoist_before.get(&nid) {
                next.extend_from_slice(lifted);
            }
            if !removed_from_orig[nid.index()] {
                next.push(nid);
            }
        }
        reg.nodes = next;
    }
}

/// Builds a canonical verifiable [`zed_verify::HoistCert`] binding `before` to
/// `outcome.module` using the recorded witnesses and trap-safety side-tables.
///
/// # Errors
/// Returns [`HoistError::InvalidInputModule`] or [`HoistError::PostHoistValidationFailed`]
/// if canonical α-hashing fails.
pub fn build_hoist_cert(
    before: &ZirModule,
    outcome: &HoistOutcome,
    plan: &HoistPlan,
    interner: &zed_intern::Interner,
) -> Result<zed_verify::HoistCert, HoistError> {
    let before_hash = zed_zir::alpha_hash_module(before, interner)?;
    let after_hash = zed_zir::alpha_hash_module(&outcome.module, interner)
        .map_err(HoistError::PostHoistValidationFailed)?;
    let steps: Vec<zed_verify::HoistStepCert> = outcome
        .report
        .witnesses
        .iter()
        .map(|w| zed_verify::HoistStepCert {
            node: w.node,
            from_region: w.from_region,
            to_region: w.to_region,
            from_depth: w.from_depth,
            to_depth: w.to_depth,
            kind: match w.kind {
                HoistKind::InitOnce => zed_verify::HoistStepKind::InitOnce,
                HoistKind::LoopInvariant {
                    target_depth,
                    lazy_guarded,
                } => zed_verify::HoistStepKind::LoopInvariant {
                    target_depth,
                    lazy_guarded,
                },
            },
            remapped_inputs: w.remapped_inputs,
        })
        .collect();
    let mut known_non_zero_trip_loops: Vec<NodeId> =
        plan.known_non_zero_trip_loops.iter().copied().collect();
    known_non_zero_trip_loops.sort_by_key(|n| n.0);
    let mut discharged_fallible_nodes: Vec<NodeId> =
        plan.discharged_fallible_nodes.iter().copied().collect();
    discharged_fallible_nodes.sort_by_key(|n| n.0);
    let cert_digest = zed_verify::compute_hoist_cert_digest(
        before_hash,
        after_hash,
        &steps,
        &known_non_zero_trip_loops,
        &discharged_fallible_nodes,
    );
    Ok(zed_verify::HoistCert {
        before_hash,
        after_hash,
        steps,
        known_non_zero_trip_loops,
        discharged_fallible_nodes,
        cert_digest,
    })
}

/// Discovers all pure, unconditionally total, non-`@cryptosafe` loop-invariant
/// `Const` and `Prim` nodes (including pure invariant `RecordMake`/`RecordWith`/
/// `TupleMake`/`ArrayMake`/`AtomWrap`/`BytesMake` allocations) in `O(V + E)` time.
#[must_use]
pub fn discover_pure_hoist_plan(module: &ZirModule) -> HoistPlan {
    let (tree, orders) = (
        build_region_tree(module),
        compute_region_topo_orders(module),
    );
    let mut directives = Vec::new();
    for &rid in &tree.preorder {
        let d = tree.loop_depth[rid.index()];
        if d == 0 || tree.in_cond[rid.index()] || tree.in_crypto[rid.index()] {
            continue;
        }
        let kind = HoistKind::LoopInvariant {
            target_depth: d - 1,
            lazy_guarded: false,
        };
        for &nid in &orders[rid.index()] {
            let ok = module.nodes.get(nid).is_some_and(|n| {
                matches!(n.kind, NodeKind::Const(_) | NodeKind::Prim(_))
                    && !is_node_fallible(module, nid, n.kind)
            }) && module.node_outputs(nid).unwrap_or(&[]).iter().all(|&v| {
                module.edge_fact(v).is_none_or(|f| {
                    f.purity == Purity::Pure && !crate::laws::guards::type_admits_atom(&f.ty)
                })
            });
            if ok {
                directives.push(HoistDirective { node: nid, kind });
            }
        }
    }
    HoistPlan {
        directives,
        ..HoistPlan::default()
    }
}

/// Automatically discovers and hoists pure, total, loop-invariant allocations and
/// constants out of `Theta` loops while preserving Perceus RC linearity and `@cryptosafe`.
///
/// # Errors
/// Returns [`HoistError`] if input or post-hoist ZIR validation fails.
pub fn hoist_pure_invariants(module: &ZirModule) -> Result<HoistOutcome, HoistError> {
    let plan = discover_pure_hoist_plan(module);
    hoist_invariant_subgraphs(module, &plan)
}
