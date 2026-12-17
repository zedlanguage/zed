//! Zero-allocation constant-map lowering (`MapMake` / 0-arg helper maps).
//!
//! Lowers `PrimOp::MapLen`, `PrimOp::MapContains`, and `PrimOp::MapGet` on pure
//! constant maps (local `MapMake` or 0-arg constant-map helper functions) into:
//! - direct `NodeKind::Const` values for `MapLen` and constant-key lookups, and
//! - zero-allocation `NodeKind::Gamma` decision chains (`PrimOp::AtomIs` for
//!   `#atom` keys, `PrimOp::Eq` for `int`/`bool`/`str` keys) for dynamic-key
//!   lookups, which `zed-codegen`'s `match_plan` compiles into native switch
//!   jump tables or binary search (`O(1)` / `O(log k)`, 0 heap bytes).
//!
//! Dynamic-key lowering is skipped inside `@cryptosafe` functions to preserve
//! constant-time execution without secret-dependent branching.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId,
    ValueOrigin, ZirError, ZirModule, ZirType, validate_module,
};

use crate::const_map_lower_emit::{
    ConstKey, ConstMapEntries, eliminate_dead_const_maps_in_region, lower_to_gamma_chain,
};
use crate::wave_o8_util::{compute_region_preorder_and_crypto, push_child_regions};

/// Maximum `RegionParam` forwarding hops traced when resolving a constant map.
const MAX_PARAM_TRACE_HOPS: usize = 32;

/// Summary counters returned by [`lower_const_maps`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ConstMapLowerReport {
    /// `MapLen` and constant-key `MapGet` / `MapContains` ops folded to constants.
    pub const_ops_folded: usize,
    /// Dynamic-key `MapGet` / `MapContains` ops lowered to `Gamma` decision chains.
    pub dynamic_ops_lowered: usize,
    /// Dead `MapMake` and 0-arg constant-map `Apply` nodes removed.
    pub dead_maps_eliminated: usize,
}

impl ConstMapLowerReport {
    /// Returns `true` when at least one map operation or dead map node was rewritten.
    #[must_use]
    pub const fn changed(&self) -> bool {
        self.const_ops_folded > 0 || self.dynamic_ops_lowered > 0 || self.dead_maps_eliminated > 0
    }
}

/// Validates `module`, lowers eligible constant-map operations to constants or
/// zero-allocation `Gamma` decision chains, eliminates dead constant-map
/// allocations, and re-validates when any rewrite occurred.
///
/// # Errors
/// Returns [`ZirError`] if `module` fails structural validation before or after
/// lowering.
pub fn lower_const_maps(
    module: &mut ZirModule,
    interner: &Interner,
) -> Result<ConstMapLowerReport, ZirError> {
    validate_module(module)?;
    let report = lower_const_maps_validated(module, interner);
    if report.changed() {
        validate_module(module)?;
    }
    Ok(report)
}

/// Runs constant-map lowering on an already-validated [`ZirModule`].
pub fn lower_const_maps_validated(
    module: &mut ZirModule,
    interner: &Interner,
) -> ConstMapLowerReport {
    let not_found_sym = interner.get("notFound");
    let const_map_funcs = collect_const_map_funcs(module);
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let parent_node = build_region_parents(module, &preorder);
    let mut report = ConstMapLowerReport::default();

    for &rid in preorder.iter().rev() {
        let crypto = in_crypto[rid.index()];
        lower_region_map_ops(
            module,
            rid,
            crypto,
            not_found_sym,
            &const_map_funcs,
            &parent_node,
            &mut report,
        );
    }

    if report.const_ops_folded > 0 || report.dynamic_ops_lowered > 0 {
        for &rid in preorder.iter().rev() {
            eliminate_dead_const_maps_in_region(module, rid, &const_map_funcs, &mut report);
        }
    }
    report
}

fn build_region_parents(
    module: &ZirModule,
    preorder: &[RegionId],
) -> Vec<Option<(RegionId, NodeId)>> {
    let mut parents = vec![None; module.regions.len()];
    let mut children = Vec::new();
    for &rid in preorder {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    children.clear();
                    push_child_regions(module, node.kind, false, &mut children);
                    for &(child_rid, _) in &children {
                        parents[child_rid.index()] = Some((rid, nid));
                    }
                }
            }
        }
    }
    parents
}

fn collect_const_map_funcs(module: &ZirModule) -> Vec<Option<ConstMapEntries>> {
    let mut out = vec![None; module.funcs.len()];
    for (fid, func) in module.funcs.iter_enumerated() {
        let Some(body) = module.regions.get(func.body) else {
            continue;
        };
        if !body.params.is_empty() || body.results.len() != 1 {
            continue;
        }
        let pure_const_body = body.nodes.iter().all(|&nid| {
            matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Const(_) | NodeKind::Prim(PrimOp::MapMake))
            )
        });
        if !pure_const_body {
            continue;
        }
        if let Some(ValueOrigin::NodeOutput { node, index: 0 }) =
            module.values.get(body.results[0]).map(|v| v.origin)
            && let Some(entries) = extract_map_make_entries(module, node)
        {
            out[fid.index()] = Some(entries);
        }
    }
    out
}

fn value_const_id(module: &ZirModule, vid: ValueId) -> Option<ConstId> {
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(vid)?.origin else {
        return None;
    };
    match module.nodes.get(node)?.kind {
        NodeKind::Const(cid) => Some(cid),
        _ => None,
    }
}

fn value_const_key(module: &ZirModule, vid: ValueId) -> Option<ConstKey> {
    let cid = value_const_id(module, vid)?;
    ConstKey::from_const_val(module.consts.get(cid)?)
}

pub(crate) fn extract_map_make_entries(module: &ZirModule, nid: NodeId) -> Option<ConstMapEntries> {
    if module.nodes.get(nid)?.kind != NodeKind::Prim(PrimOp::MapMake) {
        return None;
    }
    let inputs = module.node_inputs(nid)?;
    if !inputs.len().is_multiple_of(2) {
        return None;
    }
    let cap = inputs.len() / 2;
    let mut entries: ConstMapEntries = Vec::with_capacity(cap);
    let mut seen: FastHashMap<ConstKey, usize> =
        FastHashMap::with_capacity_and_hasher(cap, Default::default());
    for pair in inputs.as_chunks::<2>().0 {
        let key = value_const_key(module, pair[0])?;
        let val_cid = value_const_id(module, pair[1])?;
        if let Some(&idx) = seen.get(&key) {
            entries[idx].1 = val_cid;
        } else {
            let idx = entries.len();
            seen.insert(key.clone(), idx);
            entries.push((key, val_cid));
        }
    }
    Some(entries)
}

fn resolve_const_map(
    module: &ZirModule,
    const_map_funcs: &[Option<ConstMapEntries>],
    parent_node: &[Option<(RegionId, NodeId)>],
    mut vid: ValueId,
) -> Option<ConstMapEntries> {
    for _ in 0..MAX_PARAM_TRACE_HOPS {
        match module.values.get(vid)?.origin {
            ValueOrigin::NodeOutput { node, index: 0 } => match module.nodes.get(node)?.kind {
                NodeKind::Prim(PrimOp::MapMake) => return extract_map_make_entries(module, node),
                NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                } if module.node_inputs(node).is_some_and(<[ValueId]>::is_empty) => {
                    return const_map_funcs.get(fid.index())?.clone();
                }
                _ => return None,
            },
            ValueOrigin::RegionParam { region, index } => {
                let (_, parent_nid) = parent_node.get(region.index()).copied().flatten()?;
                let p_inputs = module.node_inputs(parent_nid)?;
                let idx = index as usize;
                match module.nodes.get(parent_nid)?.kind {
                    NodeKind::Gamma { .. } => vid = *p_inputs.get(1 + idx)?,
                    NodeKind::Theta { body } => {
                        let breg = module.regions.get(body)?;
                        if breg.results.get(1 + idx) != Some(&vid) {
                            return None;
                        }
                        vid = *p_inputs.get(idx)?;
                    }
                    NodeKind::ElseHandle { .. } => vid = *p_inputs.get(idx)?,
                    _ => return None,
                }
            }
            ValueOrigin::NodeOutput { .. } => return None,
        }
    }
    None
}

fn type_can_hold_not_found(ty: &ZirType, not_found_sym: Option<SymId>) -> bool {
    match ty {
        ZirType::Unknown | ZirType::Atom(None) => true,
        ZirType::Atom(Some(sym)) => not_found_sym == Some(*sym),
        ZirType::Union(arms) => arms
            .iter()
            .any(|arm| type_can_hold_not_found(arm, not_found_sym)),
        _ => false,
    }
}

fn lower_region_map_ops(
    module: &mut ZirModule,
    rid: RegionId,
    crypto: bool,
    not_found_sym: Option<SymId>,
    const_map_funcs: &[Option<ConstMapEntries>],
    parent_node: &[Option<(RegionId, NodeId)>],
    report: &mut ConstMapLowerReport,
) {
    let orig_nodes = module
        .regions
        .get(rid)
        .map(|r| r.nodes.clone())
        .unwrap_or_default();
    let mut new_nodes = Vec::with_capacity(orig_nodes.len());
    let mut region_modified = false;

    for nid in orig_nodes {
        let Some(NodeKind::Prim(op)) = module.nodes.get(nid).map(|n| n.kind) else {
            new_nodes.push(nid);
            continue;
        };
        let lowered = match (op, module.node_inputs(nid)) {
            (PrimOp::MapLen, Some(&[map_vid])) => {
                try_lower_map_len(module, nid, map_vid, const_map_funcs, parent_node, report)
            }
            (PrimOp::IsAnyAtom | PrimOp::AtomIs(_), Some(&[map_vid])) => {
                try_fold_map_is_atom(module, nid, map_vid, const_map_funcs, parent_node, report)
            }
            (PrimOp::MapContains, Some(&[map_vid, key_vid])) => try_lower_map_contains(
                module,
                rid,
                nid,
                map_vid,
                key_vid,
                crypto,
                const_map_funcs,
                parent_node,
                &mut new_nodes,
                report,
            ),
            (PrimOp::MapGet, Some(&[map_vid, key_vid])) => try_lower_map_get(
                module,
                rid,
                nid,
                map_vid,
                key_vid,
                crypto,
                not_found_sym,
                const_map_funcs,
                parent_node,
                &mut new_nodes,
                report,
            ),
            _ => false,
        };
        region_modified |= lowered;
        new_nodes.push(nid);
    }

    if region_modified && let Some(reg) = module.regions.get_mut(rid) {
        reg.nodes = new_nodes;
    }
}

pub(crate) fn replace_node_with_const(module: &mut ZirModule, nid: NodeId, cid: ConstId) {
    if let Some(node) = module.nodes.get_mut(nid) {
        node.kind = NodeKind::Const(cid);
        node.inputs = IdSpan::EMPTY;
    }
}

fn try_fold_map_is_atom(
    module: &mut ZirModule,
    nid: NodeId,
    map_vid: ValueId,
    const_map_funcs: &[Option<ConstMapEntries>],
    parent_node: &[Option<(RegionId, NodeId)>],
    report: &mut ConstMapLowerReport,
) -> bool {
    if resolve_const_map(module, const_map_funcs, parent_node, map_vid).is_none() {
        return false;
    }
    let cid = module.consts.push(ConstVal::Bool(false));
    replace_node_with_const(module, nid, cid);
    report.const_ops_folded += 1;
    true
}

fn try_lower_map_len(
    module: &mut ZirModule,
    nid: NodeId,
    map_vid: ValueId,
    const_map_funcs: &[Option<ConstMapEntries>],
    parent_node: &[Option<(RegionId, NodeId)>],
    report: &mut ConstMapLowerReport,
) -> bool {
    let Some(entries) = resolve_const_map(module, const_map_funcs, parent_node, map_vid) else {
        return false;
    };
    let cid = module
        .consts
        .push(ConstVal::Int(Int::from(entries.len() as i64)));
    replace_node_with_const(module, nid, cid);
    report.const_ops_folded += 1;
    true
}

#[expect(
    clippy::too_many_arguments,
    reason = "pass state and region lowering context"
)]
fn try_lower_map_contains(
    module: &mut ZirModule,
    rid: RegionId,
    nid: NodeId,
    map_vid: ValueId,
    key_vid: ValueId,
    crypto: bool,
    const_map_funcs: &[Option<ConstMapEntries>],
    parent_node: &[Option<(RegionId, NodeId)>],
    prefix_nodes: &mut Vec<NodeId>,
    report: &mut ConstMapLowerReport,
) -> bool {
    let Some(entries) = resolve_const_map(module, const_map_funcs, parent_node, map_vid) else {
        return false;
    };
    if let Some(ckey) = value_const_key(module, key_vid) {
        let found = entries.iter().any(|(k, _)| *k == ckey);
        let cid = module.consts.push(ConstVal::Bool(found));
        replace_node_with_const(module, nid, cid);
        report.const_ops_folded += 1;
        return true;
    }
    if crypto {
        return false;
    }
    if entries.is_empty() {
        let cid = module.consts.push(ConstVal::Bool(false));
        replace_node_with_const(module, nid, cid);
        report.const_ops_folded += 1;
        return true;
    }
    let true_cid = module.consts.push(ConstVal::Bool(true));
    let false_cid = module.consts.push(ConstVal::Bool(false));
    let steps: Vec<(ConstKey, ConstId)> = entries.into_iter().map(|(k, _)| (k, true_cid)).collect();
    let out_fact = module
        .node_outputs(nid)
        .and_then(|outs| outs.first().copied())
        .and_then(|v| module.edge_fact(v).cloned())
        .unwrap_or(EdgeFact::typed(ZirType::Bool));
    lower_to_gamma_chain(
        module,
        rid,
        nid,
        key_vid,
        &out_fact,
        &steps,
        false_cid,
        prefix_nodes,
    );
    report.dynamic_ops_lowered += 1;
    true
}

#[expect(
    clippy::too_many_arguments,
    reason = "pass state and region lowering context"
)]
fn try_lower_map_get(
    module: &mut ZirModule,
    rid: RegionId,
    nid: NodeId,
    map_vid: ValueId,
    key_vid: ValueId,
    crypto: bool,
    not_found_sym: Option<SymId>,
    const_map_funcs: &[Option<ConstMapEntries>],
    parent_node: &[Option<(RegionId, NodeId)>],
    prefix_nodes: &mut Vec<NodeId>,
    report: &mut ConstMapLowerReport,
) -> bool {
    let Some(entries) = resolve_const_map(module, const_map_funcs, parent_node, map_vid) else {
        return false;
    };
    let out_fact = module
        .node_outputs(nid)
        .and_then(|outs| outs.first().copied())
        .and_then(|v| module.edge_fact(v).cloned())
        .unwrap_or_else(EdgeFact::unknown);
    let can_miss = type_can_hold_not_found(&out_fact.ty, not_found_sym);

    if let Some(ckey) = value_const_key(module, key_vid) {
        let cid = if let Some((_, val_cid)) = entries.iter().find(|(k, _)| *k == ckey) {
            *val_cid
        } else if can_miss && let Some(nf) = not_found_sym {
            module.consts.push(ConstVal::Atom(nf))
        } else {
            return false;
        };
        replace_node_with_const(module, nid, cid);
        report.const_ops_folded += 1;
        return true;
    }
    if crypto {
        return false;
    }
    if entries.is_empty() {
        if !can_miss {
            return false;
        }
        let Some(nf) = not_found_sym else {
            return false;
        };
        let cid = module.consts.push(ConstVal::Atom(nf));
        replace_node_with_const(module, nid, cid);
        report.const_ops_folded += 1;
        return true;
    }
    if entries.len() == 1 && !can_miss {
        replace_node_with_const(module, nid, entries[0].1);
        report.const_ops_folded += 1;
        return true;
    }
    let (steps, default_cid) = if can_miss {
        let Some(nf) = not_found_sym else {
            return false;
        };
        let nf_cid = module.consts.push(ConstVal::Atom(nf));
        (entries, nf_cid)
    } else {
        let mut steps = entries;
        let last_val_cid = steps.pop().map_or(ConstId(0), |(_, cid)| cid);
        (steps, last_val_cid)
    };
    lower_to_gamma_chain(
        module,
        rid,
        nid,
        key_vid,
        &out_fact,
        &steps,
        default_cid,
        prefix_nodes,
    );
    report.dynamic_ops_lowered += 1;
    true
}
