//! Zero-allocation constant-map & `BiMap.inv` lowering (`MapMake`, `MapInverse`,
//! `MapSet`, and 0-arg helper maps).
//!
//! Lowers `MapLen`, `MapContains`, and `MapGet` to constants, branchless `O(1)`
//! integer-range checks (`lo <= k && k <= hi`), `O(1)` affine `Add(k, delta)`,
//! or `.rodata` LUT-ready `Gamma` chains. Dynamic lowering skips `@cryptosafe`.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId,
    ValueOrigin, ZirError, ZirModule, ZirType, validate_module,
};

use crate::const_map_lower_emit::{
    ConstKey, ConstMapEntries, ConstMapEntry, affine_int_offset, contiguous_int_range,
    eliminate_dead_const_maps_in_region, emit_affine_int_get, emit_int_range_contains,
    extract_map_make_entries, invert_const_entries, lower_to_gamma_chain, sort_int_steps_for_lut,
    value_const_id, value_const_key,
};
use crate::wave_o8_util::{compute_region_preorder_and_crypto, push_child_regions};

const MAX_PARAM_TRACE_HOPS: usize = 32;
const MAX_HELPER_FIXPOINT_PASSES: usize = 4;

/// Summary counters returned by [`lower_const_maps`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ConstMapLowerReport {
    /// `MapLen` and constant-key `MapGet` / `MapContains` ops folded to constants.
    pub const_ops_folded: usize,
    /// Dynamic-key `MapGet` / `MapContains` ops lowered to `O(1)` checks or `Gamma` chains.
    pub dynamic_ops_lowered: usize,
    /// Dead `MapMake`, `MapInverse`, `MapSet`, and 0-arg constant-map `Apply` nodes removed.
    pub dead_maps_eliminated: usize,
}

impl ConstMapLowerReport {
    /// Returns `true` when at least one map operation or dead map node was rewritten.
    #[must_use]
    pub const fn changed(&self) -> bool {
        self.const_ops_folded > 0 || self.dynamic_ops_lowered > 0 || self.dead_maps_eliminated > 0
    }
}

struct RegionLowerCtx<'a> {
    rid: RegionId,
    crypto: bool,
    not_found_sym: Option<SymId>,
    const_map_funcs: &'a [Option<ConstMapEntries>],
    parent_node: &'a [Option<(RegionId, NodeId)>],
}

impl RegionLowerCtx<'_> {
    fn resolve(&self, module: &ZirModule, vid: ValueId) -> Option<ConstMapEntries> {
        resolve_const_map(module, self.const_map_funcs, self.parent_node, vid)
    }
}

/// Validates `module`, lowers eligible constant-map operations, eliminates dead
/// constant-map allocations, and re-validates when any rewrite occurred.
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
        let ctx = RegionLowerCtx {
            rid,
            crypto: in_crypto[rid.index()],
            not_found_sym,
            const_map_funcs: &const_map_funcs,
            parent_node: &parent_node,
        };
        lower_region_map_ops(module, &ctx, &mut report);
    }

    if report.const_ops_folded > 0 || report.dynamic_ops_lowered > 0 {
        for &rid in preorder.iter().rev() {
            eliminate_dead_const_maps_in_region(
                module,
                rid,
                &const_map_funcs,
                &parent_node,
                &mut report,
            );
        }
        if report.dead_maps_eliminated > 0 && !module.remaps.is_empty() {
            module.remaps.retain(|info| {
                module
                    .nodes
                    .get(info.node)
                    .is_some_and(|n| n.kind == NodeKind::Prim(info.op.expected_prim()))
            });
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

fn is_pure_const_map_body_node(module: &ZirModule, nid: NodeId) -> bool {
    match module.nodes.get(nid).map(|n| n.kind) {
        Some(
            NodeKind::Const(_)
            | NodeKind::Prim(
                PrimOp::MapMake | PrimOp::MapInverse | PrimOp::MapSet | PrimOp::TupleMake,
            ),
        ) => true,
        Some(NodeKind::Apply {
            target: ApplyTarget::Direct(_),
        }) => module.node_inputs(nid).is_some_and(<[ValueId]>::is_empty),
        _ => false,
    }
}

fn collect_const_map_funcs(module: &ZirModule) -> Vec<Option<ConstMapEntries>> {
    let mut out = vec![None; module.funcs.len()];
    for _ in 0..MAX_HELPER_FIXPOINT_PASSES {
        let mut progress = false;
        for (fid, func) in module.funcs.iter_enumerated() {
            if out[fid.index()].is_some() {
                continue;
            }
            let Some(body) = module.regions.get(func.body) else {
                continue;
            };
            if !body.params.is_empty()
                || body.results.len() != 1
                || !body
                    .nodes
                    .iter()
                    .all(|&nid| is_pure_const_map_body_node(module, nid))
            {
                continue;
            }
            if let Some(entries) = resolve_const_map(module, &out, &[], body.results[0]) {
                out[fid.index()] = Some(entries);
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }
    out
}

pub(crate) fn resolve_const_map(
    module: &ZirModule,
    funcs: &[Option<ConstMapEntries>],
    parents: &[Option<(RegionId, NodeId)>],
    vid: ValueId,
) -> Option<ConstMapEntries> {
    resolve_const_map_bounded(module, funcs, parents, vid, MAX_PARAM_TRACE_HOPS)
}

fn resolve_const_map_bounded(
    module: &ZirModule,
    funcs: &[Option<ConstMapEntries>],
    parents: &[Option<(RegionId, NodeId)>],
    mut vid: ValueId,
    mut hops_left: usize,
) -> Option<ConstMapEntries> {
    while hops_left > 0 {
        hops_left -= 1;
        match module.values.get(vid)?.origin {
            ValueOrigin::NodeOutput { node, index: 0 } => match module.nodes.get(node)?.kind {
                NodeKind::Prim(PrimOp::MapMake) => return extract_map_make_entries(module, node),
                NodeKind::Prim(PrimOp::MapInverse) => {
                    let &[src] = module.node_inputs(node)? else {
                        return None;
                    };
                    let base = resolve_const_map_bounded(module, funcs, parents, src, hops_left)?;
                    return invert_const_entries(module, &base);
                }
                NodeKind::Prim(PrimOp::MapSet) => {
                    let &[src, kv, vv] = module.node_inputs(node)? else {
                        return None;
                    };
                    let mut entries =
                        resolve_const_map_bounded(module, funcs, parents, src, hops_left)?;
                    let ((key, key_cid), val_cid) =
                        (value_const_key(module, kv)?, value_const_id(module, vv)?);
                    if let Some(s) = entries.iter_mut().find(|e| e.key == key) {
                        (s.key_cid, s.val_cid) = (key_cid, val_cid);
                    } else {
                        entries.push(ConstMapEntry {
                            key,
                            key_cid,
                            val_cid,
                        });
                    }
                    return Some(entries);
                }
                NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                } if module.node_inputs(node).is_some_and(<[ValueId]>::is_empty) => {
                    return funcs.get(fid.index())?.clone();
                }
                _ => return None,
            },
            ValueOrigin::RegionParam { region, index } => {
                let (_, parent_nid) = parents.get(region.index()).copied().flatten()?;
                let p_inputs = module.node_inputs(parent_nid)?;
                let idx = index as usize;
                match module.nodes.get(parent_nid)?.kind {
                    NodeKind::Gamma { .. } => vid = *p_inputs.get(1 + idx)?,
                    NodeKind::Theta { body } => {
                        if module.regions.get(body)?.results.get(1 + idx) != Some(&vid) {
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

fn node_out_fact(module: &ZirModule, nid: NodeId, fallback: EdgeFact) -> EdgeFact {
    module
        .node_outputs(nid)
        .and_then(|o| o.first().copied())
        .and_then(|v| module.edge_fact(v).cloned())
        .unwrap_or(fallback)
}

fn lower_region_map_ops(
    module: &mut ZirModule,
    ctx: &RegionLowerCtx<'_>,
    report: &mut ConstMapLowerReport,
) {
    let orig_nodes = module
        .regions
        .get(ctx.rid)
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
            (PrimOp::MapLen, Some(&[m])) => {
                try_fold_unary_map_op(module, nid, m, true, ctx, report)
            }
            (PrimOp::IsAnyAtom | PrimOp::AtomIs(_), Some(&[m])) => {
                try_fold_unary_map_op(module, nid, m, false, ctx, report)
            }
            (PrimOp::MapContains, Some(&[m, k])) => {
                try_lower_map_contains(module, nid, m, k, ctx, &mut new_nodes, report)
            }
            (PrimOp::MapGet, Some(&[m, k])) => {
                try_lower_map_get(module, nid, m, k, ctx, &mut new_nodes, report)
            }
            _ => false,
        };
        region_modified |= lowered;
        new_nodes.push(nid);
    }

    if region_modified && let Some(reg) = module.regions.get_mut(ctx.rid) {
        reg.nodes = new_nodes;
    }
}

pub(crate) fn replace_node_with_const(module: &mut ZirModule, nid: NodeId, cid: ConstId) {
    if let Some(node) = module.nodes.get_mut(nid) {
        node.kind = NodeKind::Const(cid);
        node.inputs = IdSpan::EMPTY;
    }
}

fn fold_const(
    module: &mut ZirModule,
    nid: NodeId,
    cid: ConstId,
    report: &mut ConstMapLowerReport,
) -> bool {
    replace_node_with_const(module, nid, cid);
    report.const_ops_folded += 1;
    true
}

fn try_fold_unary_map_op(
    module: &mut ZirModule,
    nid: NodeId,
    map_vid: ValueId,
    is_len: bool,
    ctx: &RegionLowerCtx<'_>,
    report: &mut ConstMapLowerReport,
) -> bool {
    let Some(entries) = ctx.resolve(module, map_vid) else {
        return false;
    };
    let val = if is_len {
        ConstVal::Int(Int::from(entries.len() as i64))
    } else {
        ConstVal::Bool(false)
    };
    let cid = module.consts.push(val);
    fold_const(module, nid, cid, report)
}

fn try_lower_map_contains(
    module: &mut ZirModule,
    nid: NodeId,
    map_vid: ValueId,
    key_vid: ValueId,
    ctx: &RegionLowerCtx<'_>,
    prefix_nodes: &mut Vec<NodeId>,
    report: &mut ConstMapLowerReport,
) -> bool {
    let Some(entries) = ctx.resolve(module, map_vid) else {
        return false;
    };
    if let Some((ckey, _)) = value_const_key(module, key_vid) {
        let cid = module
            .consts
            .push(ConstVal::Bool(entries.iter().any(|e| e.key == ckey)));
        return fold_const(module, nid, cid, report);
    }
    if ctx.crypto {
        return false;
    }
    if entries.is_empty() {
        let cid = module.consts.push(ConstVal::Bool(false));
        return fold_const(module, nid, cid, report);
    }
    if module
        .edge_fact(key_vid)
        .is_some_and(|f| f.ty == ZirType::Int)
        && let Some((lo, hi)) = contiguous_int_range(&entries)
    {
        emit_int_range_contains(module, ctx.rid, nid, key_vid, lo, hi, prefix_nodes);
        report.dynamic_ops_lowered += 1;
        return true;
    }
    if entries.iter().any(|e| matches!(e.key, ConstKey::Tuple(_))) {
        return false;
    }
    let true_cid = module.consts.push(ConstVal::Bool(true));
    let false_cid = module.consts.push(ConstVal::Bool(false));
    let steps: Vec<(ConstKey, ConstId)> = entries.into_iter().map(|e| (e.key, true_cid)).collect();
    let out_fact = node_out_fact(module, nid, EdgeFact::typed(ZirType::Bool));
    lower_to_gamma_chain(
        module,
        ctx.rid,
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

fn try_lower_map_get(
    module: &mut ZirModule,
    nid: NodeId,
    map_vid: ValueId,
    key_vid: ValueId,
    ctx: &RegionLowerCtx<'_>,
    prefix_nodes: &mut Vec<NodeId>,
    report: &mut ConstMapLowerReport,
) -> bool {
    let Some(mut entries) = ctx.resolve(module, map_vid) else {
        return false;
    };
    let out_fact = node_out_fact(module, nid, EdgeFact::unknown());
    let can_miss = type_can_hold_not_found(&out_fact.ty, ctx.not_found_sym);

    if let Some((ckey, _)) = value_const_key(module, key_vid) {
        let cid = if let Some(entry) = entries.iter().find(|e| e.key == ckey) {
            entry.val_cid
        } else if can_miss && let Some(nf) = ctx.not_found_sym {
            module.consts.push(ConstVal::Atom(nf))
        } else {
            return false;
        };
        return fold_const(module, nid, cid, report);
    }
    if ctx.crypto {
        return false;
    }
    if entries.is_empty() {
        let Some(nf) = ctx.not_found_sym.filter(|_| can_miss) else {
            return false;
        };
        let cid = module.consts.push(ConstVal::Atom(nf));
        return fold_const(module, nid, cid, report);
    }
    if entries.len() == 1 && !can_miss {
        return fold_const(module, nid, entries[0].val_cid, report);
    }
    if !can_miss
        && out_fact.ty == ZirType::Int
        && module
            .edge_fact(key_vid)
            .is_some_and(|f| f.ty == ZirType::Int)
        && let Some(delta) = affine_int_offset(module, &entries)
    {
        emit_affine_int_get(module, ctx.rid, nid, key_vid, delta, prefix_nodes);
        report.dynamic_ops_lowered += 1;
        return true;
    }
    if entries.iter().any(|e| matches!(e.key, ConstKey::Tuple(_))) {
        return false;
    }
    sort_int_steps_for_lut(&mut entries);
    let default_cid = if can_miss {
        let Some(nf) = ctx.not_found_sym else {
            return false;
        };
        module.consts.push(ConstVal::Atom(nf))
    } else {
        entries.pop().map_or(ConstId(0), |e| e.val_cid)
    };
    let steps: Vec<(ConstKey, ConstId)> = entries.into_iter().map(|e| (e.key, e.val_cid)).collect();
    lower_to_gamma_chain(
        module,
        ctx.rid,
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
