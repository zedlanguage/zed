//! General pure `Theta` Loop-Invariant Code Motion (`Wave O8`, `O(V + E)`).
//!
//! Because every pure node in Zed's RVSDG (`ZirModule`) is referentially
//! transparent and effects are threaded via explicit linear port-state tokens,
//! pure, non-failing, non-allocating computations inside a `NodeKind::Theta`
//! body whose inputs are all loop-invariant can be hoisted cleanly out to the
//! enclosing region before the `Theta` and wired in as invariant `Theta`
//! inputs in strictly `O(V + E)` time.
//!
//! Strict soundness guards:
//! - Never hoists inside `@cryptosafe` functions or regions.
//! - Never hoists `PortCall`, `Apply`, `Lambda`, control nodes, or allocating ops.
//! - Never hoists `Div`/`Mod`/`Shl`/`Shr` unless `EdgeFact.domain` statically proves
//!   non-trapping operands (non-zero divisor, no signed overflow, shift in `0..=63`).
//! - Never hoists `TupleGet`/`RecordGet` unless the aggregate type statically proves
//!   the index/field exists.
//! - Never hoists `ArrayGet` or any other fallible operation, preserving `@fuel`
//!   accounting and exact trap order.

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, topo_sort};
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirError, ZirModule, ZirType,
    validate_module,
};

use crate::wave_o8_util::{
    alloc_value, collect_used_values_in_region_tree, compute_region_preorder_and_crypto,
    domain_i128_bounds_of, push_value_pool, rewrite_uses_map_in_region_tree,
};

/// Summary metrics returned by [`hoist_pure_theta_invariants`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ThetaLicmReport {
    /// Number of `Theta` loops inspected outside `@cryptosafe` regions.
    pub thetas_inspected: usize,
    /// Number of `Theta` loops skipped due to `@cryptosafe` constant-time rules.
    pub cryptosafe_skipped: usize,
    /// Number of loop-invariant pure nodes hoisted out of `Theta` bodies.
    pub nodes_hoisted: usize,
    /// Number of new invariant `Theta` input/output/body-param slots wired.
    pub invariant_slots_added: usize,
}

/// Hoists pure, non-failing, non-allocating loop-invariant nodes out of every
/// non-`@cryptosafe` `NodeKind::Theta` body into its enclosing region before
/// the `Theta`, wiring hoisted outputs in as invariant `Theta` inputs.
///
/// # Errors
/// Returns [`ZirError`] if the input module fails structural validation.
pub fn hoist_pure_theta_invariants(module: &mut ZirModule) -> Result<ThetaLicmReport, ZirError> {
    validate_module(module)?;
    let report = hoist_pure_theta_invariants_validated(module);
    if report.nodes_hoisted > 0 {
        validate_module(module)?;
    }
    Ok(report)
}

pub(crate) fn hoist_pure_theta_invariants_validated(module: &mut ZirModule) -> ThetaLicmReport {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut report = ThetaLicmReport::default();

    for &parent_rid in preorder.iter().rev() {
        let node_ids = module
            .regions
            .get(parent_rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        let mut rebuilt: Option<Vec<NodeId>> = None;
        for (idx, &theta_nid) in node_ids.iter().enumerate() {
            let hoisted = if let Some(NodeKind::Theta { body }) =
                module.nodes.get(theta_nid).map(|n| n.kind)
            {
                if in_crypto[parent_rid.index()] || in_crypto[body.index()] {
                    report.cryptosafe_skipped += 1;
                    Vec::new()
                } else if theta_contains_direct_apply(module, body) {
                    Vec::new()
                } else {
                    report.thetas_inspected += 1;
                    hoist_single_theta(module, parent_rid, theta_nid, body, &mut report)
                }
            } else {
                Vec::new()
            };
            if !hoisted.is_empty() {
                let out = rebuilt.get_or_insert_with(|| node_ids[..idx].to_vec());
                out.extend_from_slice(&hoisted);
            }
            if let Some(out) = &mut rebuilt {
                out.push(theta_nid);
            }
        }
        if let Some(new_nodes) = rebuilt
            && let Some(preg) = module.regions.get_mut(parent_rid)
        {
            preg.nodes = new_nodes;
        }
    }
    report
}

fn hoist_single_theta(
    module: &mut ZirModule,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    report: &mut ThetaLicmReport,
) -> Vec<NodeId> {
    let inv_param_to_outer = build_invariant_param_map(module, theta_nid, body_rid);
    let topo = compute_region_topo(module, body_rid);
    let hoisted = select_hoistable_nodes(module, body_rid, &topo, &inv_param_to_outer);
    if hoisted.is_empty() {
        return Vec::new();
    }
    let hoisted_set: FastHashSet<NodeId> = hoisted.iter().copied().collect();

    let mut hoisted_outputs: Vec<ValueId> = Vec::new();
    for &nid in &hoisted {
        for node in module.nodes.get_mut(nid).as_mut_slice() {
            node.region = parent_rid;
            for range in node
                .inputs
                .checked_range(module.value_pool.len())
                .as_slice()
            {
                for slot in &mut module.value_pool[range.clone()] {
                    if let Some(&outer_v) = inv_param_to_outer.get(slot) {
                        *slot = outer_v;
                    }
                }
            }
        }
        let outs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        for out_v in outs {
            for vdef in module.values.get_mut(out_v).as_mut_slice() {
                vdef.region = parent_rid;
            }
            hoisted_outputs.push(out_v);
        }
    }

    for breg in module.regions.get_mut(body_rid).as_mut_slice() {
        breg.nodes.retain(|n| !hoisted_set.contains(n));
    }
    report.nodes_hoisted += hoisted.len();

    wire_hoisted_theta_slots(
        module,
        parent_rid,
        theta_nid,
        body_rid,
        &hoisted_outputs,
        report,
    );
    hoisted
}

fn select_hoistable_nodes(
    module: &ZirModule,
    body_rid: RegionId,
    topo: &[NodeId],
    inv_param_to_outer: &FastHashMap<ValueId, ValueId>,
) -> Vec<NodeId> {
    let mut inv_vals: FastHashSet<ValueId> = inv_param_to_outer.keys().copied().collect();
    let mut const_in_body: FastHashSet<NodeId> = FastHashSet::default();
    let mut prim_candidates: Vec<NodeId> = Vec::new();
    let mut val_producer_const: FastHashMap<ValueId, NodeId> = FastHashMap::default();

    for &nid in topo {
        for node in module.nodes.get(nid).as_slice() {
            let inputs = module.node_inputs(nid).unwrap_or(&[]);
            let outputs = module.node_outputs(nid).unwrap_or(&[]);
            if outputs.is_empty() || !outputs_are_pure_non_state(module, outputs) {
                continue;
            }
            let all_inv = inputs.iter().all(|&inp| {
                inv_vals.contains(&inp)
                    || module.values.get(inp).is_some_and(|d| d.region != body_rid)
            });
            if !all_inv {
                continue;
            }
            if matches!(node.kind, NodeKind::Const(_)) {
                const_in_body.insert(nid);
                for &o in outputs {
                    inv_vals.insert(o);
                    val_producer_const.insert(o, nid);
                }
            } else if is_safe_licm_prim(module, node.kind, inputs) {
                prim_candidates.push(nid);
                for &o in outputs {
                    inv_vals.insert(o);
                }
            }
        }
    }

    if prim_candidates.is_empty() {
        return Vec::new();
    }
    let mut needed_consts: FastHashSet<NodeId> = FastHashSet::default();
    for &nid in &prim_candidates {
        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            if let Some(&cnid) = val_producer_const.get(&inp)
                && const_in_body.contains(&cnid)
            {
                needed_consts.insert(cnid);
            }
        }
    }
    let prim_set: FastHashSet<NodeId> = prim_candidates.into_iter().collect();
    topo.iter()
        .copied()
        .filter(|nid| prim_set.contains(nid) || needed_consts.contains(nid))
        .collect()
}

fn wire_hoisted_theta_slots(
    module: &mut ZirModule,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    hoisted_outputs: &[ValueId],
    report: &mut ThetaLicmReport,
) {
    let used_in_body = collect_used_values_in_region_tree(module, body_rid);
    let needed: Vec<ValueId> = hoisted_outputs
        .iter()
        .copied()
        .filter(|v| used_in_body.contains(v))
        .collect();
    if needed.is_empty() {
        return;
    }

    let mut theta_ins = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let mut theta_outs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();
    let mut rewrite_map: FastHashMap<ValueId, ValueId> =
        FastHashMap::with_capacity_and_hasher(needed.len(), Default::default());

    for out_v in needed {
        for fact in module.edge_fact(out_v).cloned().as_slice() {
            let slot = u32::try_from(theta_ins.len()).unwrap_or(u32::MAX);
            theta_ins.push(out_v);
            let theta_out_v = alloc_value(
                module,
                parent_rid,
                ValueOrigin::NodeOutput {
                    node: theta_nid,
                    index: slot,
                },
                fact.clone(),
            );
            theta_outs.push(theta_out_v);
            let body_param_v = alloc_value(
                module,
                body_rid,
                ValueOrigin::RegionParam {
                    region: body_rid,
                    index: slot,
                },
                fact.clone(),
            );
            for breg in module.regions.get_mut(body_rid).as_mut_slice() {
                breg.params.push(body_param_v);
                breg.results.push(body_param_v);
            }
            rewrite_map.insert(out_v, body_param_v);
            report.invariant_slots_added += 1;
        }
    }

    let in_span = push_value_pool(module, &theta_ins);
    let out_span = push_value_pool(module, &theta_outs);
    for tnode in module.nodes.get_mut(theta_nid).as_mut_slice() {
        tnode.inputs = in_span;
        tnode.outputs = out_span;
    }
    sync_return_node_inputs(module, body_rid);
    rewrite_uses_map_in_region_tree(module, body_rid, &rewrite_map);
}

fn sync_return_node_inputs(module: &mut ZirModule, rid: RegionId) {
    let mut nodes = Vec::new();
    let mut results = Vec::new();
    for reg in module.regions.get(rid).as_slice() {
        nodes = reg.nodes.clone();
        results = reg.results.clone();
    }
    for nid in nodes {
        if matches!(
            module.nodes.get(nid).map(|n| n.kind),
            Some(NodeKind::Return)
        ) {
            let span = push_value_pool(module, &results);
            for node in module.nodes.get_mut(nid).as_mut_slice() {
                node.inputs = span;
            }
        }
    }
}

fn build_invariant_param_map(
    module: &ZirModule,
    theta_nid: NodeId,
    body_rid: RegionId,
) -> FastHashMap<ValueId, ValueId> {
    let mut map = FastHashMap::default();
    let inputs = module.node_inputs(theta_nid).unwrap_or(&[]);
    for breg in module.regions.get(body_rid).as_slice() {
        for (slot, &pvid) in breg.params.iter().enumerate() {
            if breg.results.get(slot + 1).copied() == Some(pvid)
                && let Some(&outer_v) = inputs.get(slot)
            {
                map.insert(pvid, outer_v);
            }
        }
    }
    map
}

fn compute_region_topo(module: &ZirModule, rid: RegionId) -> Vec<NodeId> {
    let mut out = Vec::new();
    for reg in module.regions.get(rid).as_slice() {
        let mut local_pos: FastHashMap<NodeId, u32> = FastHashMap::default();
        for (i, &nid) in reg.nodes.iter().enumerate() {
            local_pos.insert(nid, i as u32);
        }
        let mut gb = DiGraphBuilder::with_nodes(reg.nodes.len());
        for (u_pos, &nid) in reg.nodes.iter().enumerate() {
            for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                if let Some(def) = module.values.get(inp)
                    && def.region == rid
                    && let ValueOrigin::NodeOutput { node: src, .. } = def.origin
                    && let Some(&sp) = local_pos.get(&src)
                {
                    gb.add_edge(DsNodeId(sp), DsNodeId(u_pos as u32));
                }
            }
        }
        let sorted = topo_sort(&gb.build()).unwrap_or_default();
        out = if sorted.len() == reg.nodes.len() {
            sorted.into_iter().map(|d| reg.nodes[d.index()]).collect()
        } else {
            reg.nodes.clone()
        };
    }
    out
}

fn is_safe_licm_prim(module: &ZirModule, kind: NodeKind, inputs: &[ValueId]) -> bool {
    use PrimOp as P;
    let NodeKind::Prim(op) = kind else {
        return false;
    };
    match op {
        P::Add
        | P::Sub
        | P::Mul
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
        | P::ArrayLen
        | P::BytesLen
        | P::StrLen
        | P::StrByteLen
        | P::MapLen
        | P::SetLen
        | P::RangeLen
        | P::AtomIs(_)
        | P::IsAnyAtom => true,
        P::CastToF64 | P::CastToF32 => inputs
            .first()
            .and_then(|&v| module.edge_fact(v))
            .is_some_and(|f| {
                matches!(
                    f.ty,
                    ZirType::Int | ZirType::F32 | ZirType::F64 | ZirType::Rat
                )
            }),
        P::CastToInt => inputs
            .first()
            .and_then(|&v| module.edge_fact(v))
            .is_some_and(|f| matches!(f.ty, ZirType::Int | ZirType::Bool)),
        P::RangeContains => matches!(
            inputs,
            [r, k]
                if module.edge_fact(*r).is_some_and(|f| matches!(f.ty, ZirType::Range(_)))
                    && module.edge_fact(*k).is_some_and(|f| matches!(f.ty, ZirType::Int))
        ),
        P::TupleGet(idx) => inputs
            .first()
            .and_then(|&v| module.edge_fact(v))
            .is_some_and(|f| matches!(&f.ty, ZirType::Tuple(tys) if (idx as usize) < tys.len())),
        P::RecordGet(sym) => inputs
            .first()
            .and_then(|&v| module.edge_fact(v))
            .is_some_and(
                |f| matches!(&f.ty, ZirType::Record(fs) if fs.iter().any(|(k, _)| *k == sym)),
            ),
        P::Div => div_is_proved_safe(module, inputs),
        P::Mod => mod_is_proved_safe(module, inputs),
        P::Shl | P::Shr => shift_is_proved_safe(module, inputs),
        _ => false,
    }
}

fn div_is_proved_safe(module: &ZirModule, inputs: &[ValueId]) -> bool {
    matches!(inputs, [a, b] if domain_i128_bounds_of(module, *b).is_some_and(|(blo, bhi)| {
        (blo > 0 || bhi < 0)
            && (blo > -1
                || bhi < -1
                || domain_i128_bounds_of(module, *a)
                    .is_some_and(|(alo, _)| alo > i128::from(i64::MIN)))
    }))
}

fn mod_is_proved_safe(module: &ZirModule, inputs: &[ValueId]) -> bool {
    matches!(inputs, [_, b] if domain_i128_bounds_of(module, *b).is_some_and(|(blo, _)| blo >= 1))
}

fn shift_is_proved_safe(module: &ZirModule, inputs: &[ValueId]) -> bool {
    matches!(
        inputs,
        [_, b] if domain_i128_bounds_of(module, *b).is_some_and(|(blo, bhi)| blo >= 0 && bhi <= 63)
    )
}

fn outputs_are_pure_non_state(module: &ZirModule, outputs: &[ValueId]) -> bool {
    outputs.iter().all(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Pure && !matches!(f.ty, ZirType::State(_)))
    })
}

fn theta_contains_direct_apply(module: &ZirModule, root: RegionId) -> bool {
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                if let Some(kind) = module.nodes.get(nid).map(|n| n.kind) {
                    if matches!(
                        kind,
                        NodeKind::Apply {
                            target: zed_zir::ApplyTarget::Direct(_),
                        }
                    ) {
                        return true;
                    }
                    crate::wave_o8_util::push_child_regions(module, kind, false, &mut stack);
                }
            }
        }
    }
    false
}
