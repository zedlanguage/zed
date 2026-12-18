//! Shared `O(V + E)` RVSDG record-shape, expression decomposition, and
//! materialization helpers for UMP-3A loop/branch Record SROA.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_verify::{MAX_INTERPROC_SROA_FIELDS, SroaAggShape, extract_shape_from_make};
use zed_zir::{
    EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::record_emit::{alloc_node_out_scalars, push_pool};
use super::scan::{ModuleScan, ValUse, extract_canonical_field_vals, merge_field_fact};

pub(crate) const MAX_EXPR_DEPTH: usize = 32;

/// Decomposed record producer tree matching a fixed sorted field list.
#[derive(Clone)]
pub(crate) enum RecordExpr {
    /// Refers to the known scalarized record value (e.g., `Theta` or `Gamma` param).
    KnownParam,
    /// Direct `RecordMake` node with canonical sorted field values.
    Make {
        make_nid: NodeId,
        field_vals: Vec<ValueId>,
    },
    /// Functional update `RecordWith(sym)` over a decomposed base record.
    With {
        with_nid: NodeId,
        field_idx: usize,
        new_val: ValueId,
        base: Box<RecordExpr>,
    },
    /// Single-use `Gamma` or `ElseHandle` whose branches each yield the same shape.
    MultiBranch {
        ctrl_nid: NodeId,
        out_idx: u32,
        branches: Vec<(RegionId, RecordExpr)>,
    },
}

/// Extracts sorted field symbols and baseline `EdgeFact`s from a record-typed value.
pub(crate) fn extract_record_shape(
    module: &ZirModule,
    vid: ValueId,
) -> Option<(Vec<SymId>, Vec<EdgeFact>)> {
    if let Some(ZirType::Record(fs)) = module.edge_fact(vid).map(|f| &f.ty)
        && !fs.is_empty()
        && fs.len() <= MAX_INTERPROC_SROA_FIELDS
    {
        let mut pairs: Vec<(SymId, EdgeFact)> = fs
            .iter()
            .map(|(s, ty)| (*s, EdgeFact::typed(ty.clone())))
            .collect();
        pairs.sort_by_key(|(s, _)| s.raw());
        if pairs.windows(2).any(|w| w[0].0 == w[1].0) {
            return None;
        }
        let fields = pairs.iter().map(|(s, _)| *s).collect();
        let facts = pairs.into_iter().map(|(_, f)| f).collect();
        return Some((fields, facts));
    }
    if let ValueOrigin::NodeOutput { node, .. } = module.values.as_slice()[vid.index()].origin
        && let Some(SroaAggShape::Record(fields)) = extract_shape_from_make(module, node)
        && !fields.is_empty()
        && fields.len() <= MAX_INTERPROC_SROA_FIELDS
    {
        let shape = SroaAggShape::Record(fields.clone());
        let vals = extract_canonical_field_vals(module, node, &shape);
        let facts = vals
            .iter()
            .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
            .collect();
        return Some((fields, facts));
    }
    None
}

/// Checks if every use of `vid` in `parent_rid` is a `RecordGet` for `fields`.
pub(crate) fn collect_only_record_gets(
    module: &ZirModule,
    scan: &ModuleScan,
    parent_rid: RegionId,
    vid: ValueId,
    fields: &[SymId],
) -> Option<Vec<(NodeId, ValueId, usize)>> {
    let mut projs = Vec::new();
    for use_site in &scan.val_uses[vid.index()] {
        let ValUse::NodeInput {
            region,
            node,
            input_idx: 0,
        } = *use_site
        else {
            return None;
        };
        if region != parent_rid {
            return None;
        }
        let NodeKind::Prim(PrimOp::RecordGet(sym)) = module.nodes.as_slice()[node.index()].kind
        else {
            return None;
        };
        let fidx = fields.binary_search(&sym).ok()?;
        let out_vid = module.node_outputs(node)?[0];
        projs.push((node, out_vid, fidx));
    }
    Some(projs)
}

/// Decomposes a pure `RecordMake`/`RecordWith` chain in `rid` (no `MultiBranch`).
pub(crate) fn decompose_record_chain_only(
    module: &ZirModule,
    rid: RegionId,
    vid: ValueId,
    fields: &[SymId],
    known_rec: Option<ValueId>,
    depth: usize,
) -> Option<RecordExpr> {
    if depth > MAX_EXPR_DEPTH {
        return None;
    }
    if Some(vid) == known_rec {
        return Some(RecordExpr::KnownParam);
    }
    let def = &module.values.as_slice()[vid.index()];
    if def.region != rid {
        return None;
    }
    let ValueOrigin::NodeOutput { node: nid, .. } = def.origin else {
        return None;
    };
    if let Some(SroaAggShape::Record(f)) = extract_shape_from_make(module, nid) {
        if f != fields {
            return None;
        }
        let field_vals = extract_canonical_field_vals(module, nid, &SroaAggShape::Record(f));
        return Some(RecordExpr::Make {
            make_nid: nid,
            field_vals,
        });
    }
    if let NodeKind::Prim(PrimOp::RecordWith(sym)) = module.nodes.as_slice()[nid.index()].kind {
        let ins = module.node_inputs(nid)?;
        let fidx = fields.binary_search(&sym).ok()?;
        let base = decompose_record_chain_only(module, rid, ins[0], fields, known_rec, depth + 1)?;
        return Some(RecordExpr::With {
            with_nid: nid,
            field_idx: fidx,
            new_val: ins[1],
            base: Box::new(base),
        });
    }
    None
}

/// Merges field `EdgeFact`s across a decomposed [`RecordExpr`].
pub(crate) fn merge_expr_facts(
    module: &ZirModule,
    expr: &RecordExpr,
    slots: &mut [Option<EdgeFact>],
) -> Option<()> {
    match expr {
        RecordExpr::KnownParam => Some(()),
        RecordExpr::Make { field_vals, .. } => {
            for (slot, &fv) in slots.iter_mut().zip(field_vals) {
                let fact = module.edge_fact(fv).cloned().unwrap_or_default();
                merge_field_fact(slot, fact)?;
            }
            Some(())
        }
        RecordExpr::With {
            field_idx,
            new_val,
            base,
            ..
        } => {
            merge_expr_facts(module, base, slots)?;
            let fact = module.edge_fact(*new_val).cloned().unwrap_or_default();
            merge_field_fact(&mut slots[*field_idx], fact)
        }
        RecordExpr::MultiBranch { branches, .. } => {
            for (_, br_expr) in branches {
                merge_expr_facts(module, br_expr, slots)?;
            }
            Some(())
        }
    }
}

/// Materializes a decomposed [`RecordExpr`] into its `k` canonical scalar values.
pub(crate) fn materialize_record_expr(
    module: &mut ZirModule,
    expr: &RecordExpr,
    known_scalars: &[ValueId],
    field_facts: &[EdgeFact],
    maybe_dead: &mut Vec<NodeId>,
) -> Vec<ValueId> {
    match expr {
        RecordExpr::KnownParam => known_scalars.to_vec(),
        RecordExpr::Make {
            make_nid,
            field_vals,
        } => {
            maybe_dead.push(*make_nid);
            field_vals.clone()
        }
        RecordExpr::With {
            with_nid,
            field_idx,
            new_val,
            base,
        } => {
            maybe_dead.push(*with_nid);
            let mut vals =
                materialize_record_expr(module, base, known_scalars, field_facts, maybe_dead);
            vals[*field_idx] = *new_val;
            vals
        }
        RecordExpr::MultiBranch {
            ctrl_nid,
            out_idx,
            branches,
        } => {
            let slot = *out_idx as usize;
            for (child_rid, child_expr) in branches {
                let child_scalars = materialize_record_expr(
                    module,
                    child_expr,
                    known_scalars,
                    field_facts,
                    maybe_dead,
                );
                if let Some(reg) = module.regions.get_mut(*child_rid) {
                    reg.results.splice(slot..=slot, child_scalars);
                }
            }
            expand_ctrl_output_slot(module, *ctrl_nid, slot, field_facts)
        }
    }
}

fn expand_ctrl_output_slot(
    module: &mut ZirModule,
    ctrl_nid: NodeId,
    slot: usize,
    field_facts: &[EdgeFact],
) -> Vec<ValueId> {
    let ctrl_rid = module.nodes.as_slice()[ctrl_nid.index()].region;
    let old_outs = module
        .node_outputs(ctrl_nid)
        .map_or_else(Vec::new, <[ValueId]>::to_vec);
    let mut new_outs = Vec::with_capacity(old_outs.len() + field_facts.len().saturating_sub(1));
    let mut expanded = Vec::with_capacity(field_facts.len());
    for (old_idx, &orig_out) in old_outs.iter().enumerate() {
        if old_idx == slot {
            expanded = alloc_node_out_scalars(
                module,
                ctrl_rid,
                ctrl_nid,
                Some(orig_out),
                new_outs.len(),
                field_facts,
            );
            new_outs.extend_from_slice(&expanded);
        } else {
            let pos = u32::try_from(new_outs.len()).unwrap_or(u32::MAX);
            if let Some(def) = module.values.get_mut(orig_out) {
                def.origin = ValueOrigin::NodeOutput {
                    node: ctrl_nid,
                    index: pos,
                };
            }
            new_outs.push(orig_out);
        }
    }
    let out_span = push_pool(module, &new_outs);
    if let Some(node) = module.nodes.get_mut(ctrl_nid) {
        node.outputs = out_span;
    }
    expanded
}

#[expect(
    clippy::too_many_arguments,
    reason = "recursive record expression decomposer threads module, scan, shape, and control sets"
)]
pub(crate) fn decompose_record_expr(
    module: &ZirModule,
    scan: &ModuleScan,
    rid: RegionId,
    vid: ValueId,
    fields: &[SymId],
    known_rec: Option<ValueId>,
    depth: usize,
    used_ctrls: &FastHashSet<NodeId>,
    local_ctrls: &mut FastHashSet<NodeId>,
) -> Option<RecordExpr> {
    if depth > MAX_EXPR_DEPTH {
        return None;
    }
    if Some(vid) == known_rec {
        return Some(RecordExpr::KnownParam);
    }
    let def = &module.values.as_slice()[vid.index()];
    if def.region != rid {
        return None;
    }
    let ValueOrigin::NodeOutput {
        node: nid,
        index: out_idx,
    } = def.origin
    else {
        return None;
    };
    if let Some(SroaAggShape::Record(f)) = extract_shape_from_make(module, nid) {
        if f != fields {
            return None;
        }
        let field_vals = extract_canonical_field_vals(module, nid, &SroaAggShape::Record(f));
        return Some(RecordExpr::Make {
            make_nid: nid,
            field_vals,
        });
    }
    if let NodeKind::Prim(PrimOp::RecordWith(sym)) = module.nodes.as_slice()[nid.index()].kind {
        let ins = module.node_inputs(nid)?;
        let fidx = fields.binary_search(&sym).ok()?;
        let base = decompose_record_expr(
            module,
            scan,
            rid,
            ins[0],
            fields,
            known_rec,
            depth + 1,
            used_ctrls,
            local_ctrls,
        )?;
        return Some(RecordExpr::With {
            with_nid: nid,
            field_idx: fidx,
            new_val: ins[1],
            base: Box::new(base),
        });
    }
    decompose_multi_branch(
        module,
        scan,
        nid,
        vid,
        out_idx,
        fields,
        known_rec,
        depth,
        used_ctrls,
        local_ctrls,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "multi-branch decomposer threads module, scan, node/value ids, shape, and control sets"
)]
fn decompose_multi_branch(
    module: &ZirModule,
    scan: &ModuleScan,
    nid: NodeId,
    vid: ValueId,
    out_idx: u32,
    fields: &[SymId],
    known_rec: Option<ValueId>,
    depth: usize,
    used_ctrls: &FastHashSet<NodeId>,
    local_ctrls: &mut FastHashSet<NodeId>,
) -> Option<RecordExpr> {
    if used_ctrls.contains(&nid)
        || local_ctrls.contains(&nid)
        || scan.val_uses[vid.index()].len() != 1
    {
        return None;
    }
    let child_rids = ctrl_child_regions(module, nid)?;
    local_ctrls.insert(nid);
    let slot = out_idx as usize;
    let mut branches = Vec::with_capacity(child_rids.len());
    for child_rid in child_rids {
        let child_vid = *module.regions.as_slice()[child_rid.index()]
            .results
            .get(slot)?;
        let child_expr = decompose_record_expr(
            module,
            scan,
            child_rid,
            child_vid,
            fields,
            known_rec,
            depth + 1,
            used_ctrls,
            local_ctrls,
        )?;
        branches.push((child_rid, child_expr));
    }
    Some(RecordExpr::MultiBranch {
        ctrl_nid: nid,
        out_idx,
        branches,
    })
}

pub(crate) fn collect_expr_uses(
    module: &ZirModule,
    scan: &ModuleScan,
    expr: &RecordExpr,
    branch_slots: &mut FastHashSet<(RegionId, usize)>,
    with_nodes: &mut FastHashSet<NodeId>,
) -> bool {
    match expr {
        RecordExpr::KnownParam | RecordExpr::Make { .. } => true,
        RecordExpr::With { with_nid, base, .. } => {
            let uses_param = expr_uses_known_param(base);
            if uses_param {
                let Some(outs) = module.node_outputs(*with_nid) else {
                    return false;
                };
                if outs.is_empty() || scan.val_uses[outs[0].index()].len() != 1 {
                    return false;
                }
                with_nodes.insert(*with_nid);
            }
            collect_expr_uses(module, scan, base, branch_slots, with_nodes)
        }
        RecordExpr::MultiBranch {
            out_idx, branches, ..
        } => {
            let slot = *out_idx as usize;
            for (child_rid, child_expr) in branches {
                branch_slots.insert((*child_rid, slot));
                if !collect_expr_uses(module, scan, child_expr, branch_slots, with_nodes) {
                    return false;
                }
            }
            true
        }
    }
}

fn expr_uses_known_param(expr: &RecordExpr) -> bool {
    match expr {
        RecordExpr::KnownParam => true,
        RecordExpr::Make { .. } => false,
        RecordExpr::With { base, .. } => expr_uses_known_param(base),
        RecordExpr::MultiBranch { branches, .. } => {
            branches.iter().any(|(_, b)| expr_uses_known_param(b))
        }
    }
}

pub(crate) fn ctrl_child_regions(module: &ZirModule, nid: NodeId) -> Option<Vec<RegionId>> {
    match module.nodes.as_slice()[nid.index()].kind {
        NodeKind::Gamma { branches } => Some(module.gamma_branches(branches)?.to_vec()),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let arm_list = module.else_arms(arms)?;
            let mut out =
                Vec::with_capacity(1 + arm_list.len() + usize::from(default_arm.is_some()));
            out.push(body);
            out.extend(arm_list.iter().map(|a| a.handler));
            if let Some(def) = default_arm {
                out.push(def);
            }
            Some(out)
        }
        _ => None,
    }
}
