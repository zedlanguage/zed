//! Multi-branch (`Gamma` / `ElseHandle`) return-source discovery and expansion
//! for certified UMP-3A inter-procedural Return SROA.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_verify::{SroaAggShape, extract_shape_from_make};
use zed_zir::{
    EdgeFact, IdSpan, NodeId, NodeKind, RegionId, ValueDef, ValueId, ValueOrigin, ZirModule,
};

use super::scan::{ModuleScan, ValUse, extract_canonical_field_vals, merge_field_fact};

/// Maximum nesting depth of `Gamma` / `ElseHandle` return trees analyzed by Return SROA.
pub(crate) const MAX_RETURN_BRANCH_DEPTH: usize = 16;

/// Analyzed return-value producer tree for a scalarizable function return slot.
#[derive(Clone)]
pub(crate) enum ReturnSource {
    /// Direct top-level `TupleMake` or `RecordMake` node.
    DirectMake {
        make_nid: NodeId,
        field_vals: Vec<ValueId>,
    },
    /// Single-use `Gamma` or `ElseHandle` whose branches/arms each yield a matching shape.
    MultiBranch(MultiBranchNode),
}

/// Single `Gamma` or `ElseHandle` node whose output `out_idx` is expanded to `k` scalars.
#[derive(Clone)]
pub(crate) struct MultiBranchNode {
    pub(crate) ctrl_nid: NodeId,
    pub(crate) out_idx: u32,
    pub(crate) children: Vec<(RegionId, ReturnSource)>,
}

/// Discovers a direct or multi-branch (`Gamma`/`ElseHandle`) aggregate producer for `ret_vid`.
pub(crate) fn analyze_return_source(
    module: &ZirModule,
    scan: &ModuleScan,
    parent_rid: RegionId,
    ret_vid: ValueId,
    max_fields: usize,
    used_ctrls: &mut FastHashSet<NodeId>,
) -> Option<(SroaAggShape, ReturnSource, Vec<EdgeFact>)> {
    let mut local_ctrls = FastHashSet::default();
    let mut expected_shape: Option<SroaAggShape> = None;
    let mut field_facts: Vec<Option<EdgeFact>> = Vec::new();
    let src = walk_return_source(
        module,
        scan,
        parent_rid,
        ret_vid,
        max_fields,
        0,
        used_ctrls,
        &mut local_ctrls,
        &mut expected_shape,
        &mut field_facts,
    )?;
    let shape = expected_shape?;
    let facts: Vec<EdgeFact> = field_facts
        .into_iter()
        .map(Option::unwrap_or_default)
        .collect();
    used_ctrls.extend(local_ctrls);
    Some((shape, src, facts))
}

#[expect(
    clippy::too_many_arguments,
    reason = "recursive return-tree walker threads module, scan, bounds, shape, and merged facts"
)]
fn walk_return_source(
    module: &ZirModule,
    scan: &ModuleScan,
    parent_rid: RegionId,
    vid: ValueId,
    max_fields: usize,
    depth: usize,
    used_ctrls: &FastHashSet<NodeId>,
    local_ctrls: &mut FastHashSet<NodeId>,
    expected_shape: &mut Option<SroaAggShape>,
    field_facts: &mut Vec<Option<EdgeFact>>,
) -> Option<ReturnSource> {
    if depth > MAX_RETURN_BRANCH_DEPTH || scan.in_crypto[parent_rid.index()] {
        return None;
    }
    let def = &module.values.as_slice()[vid.index()];
    let ValueOrigin::NodeOutput {
        node: nid,
        index: out_idx,
    } = def.origin
    else {
        return None;
    };
    if let Some(shape) = extract_shape_from_make(module, nid) {
        return match_direct_make(module, nid, shape, max_fields, expected_shape, field_facts);
    }
    if def.region != parent_rid
        || used_ctrls.contains(&nid)
        || local_ctrls.contains(&nid)
        || !matches!(
            scan.val_uses[vid.index()].as_slice(),
            [ValUse::RegionResult { .. }]
        )
    {
        return None;
    }
    let child_rids = collect_ctrl_child_regions(module, nid)?;
    local_ctrls.insert(nid);
    let slot = out_idx as usize;
    let mut children = Vec::with_capacity(child_rids.len());
    for child_rid in child_rids {
        let child_vid = module.regions.as_slice()[child_rid.index()].results[slot];
        if module.values.as_slice()[child_vid.index()].region != child_rid {
            return None;
        }
        let child_src = walk_return_source(
            module,
            scan,
            child_rid,
            child_vid,
            max_fields,
            depth + 1,
            used_ctrls,
            local_ctrls,
            expected_shape,
            field_facts,
        )?;
        children.push((child_rid, child_src));
    }
    Some(ReturnSource::MultiBranch(MultiBranchNode {
        ctrl_nid: nid,
        out_idx,
        children,
    }))
}

fn match_direct_make(
    module: &ZirModule,
    nid: NodeId,
    shape: SroaAggShape,
    max_fields: usize,
    expected_shape: &mut Option<SroaAggShape>,
    field_facts: &mut Vec<Option<EdgeFact>>,
) -> Option<ReturnSource> {
    if matches!(shape, SroaAggShape::Map(_)) || shape.field_count() > max_fields {
        return None;
    }
    if let Some(prev) = expected_shape.as_ref() {
        if *prev != shape {
            return None;
        }
    } else {
        *field_facts = vec![None; shape.field_count()];
        *expected_shape = Some(shape.clone());
    }
    let field_vals = extract_canonical_field_vals(module, nid, &shape);
    for (slot, &fv) in field_facts.iter_mut().zip(&field_vals) {
        let fact = module.edge_fact(fv).cloned().unwrap_or_default();
        merge_field_fact(slot, fact)?;
    }
    Some(ReturnSource::DirectMake {
        make_nid: nid,
        field_vals,
    })
}

fn collect_ctrl_child_regions(module: &ZirModule, nid: NodeId) -> Option<Vec<RegionId>> {
    match module.nodes.as_slice()[nid.index()].kind {
        NodeKind::Gamma { branches } => {
            Some(module.gamma_branches(branches).unwrap_or(&[]).to_vec())
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let arm_list = module.else_arms(arms).unwrap_or(&[]);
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

/// Expands `src` bottom-up, returning the `k` scalar [`ValueId`]s produced in its owning region.
pub(crate) fn expand_return_source(
    module: &mut ZirModule,
    src: &ReturnSource,
    field_facts: &[EdgeFact],
    maybe_dead_makes: &mut Vec<NodeId>,
) -> Vec<ValueId> {
    match src {
        ReturnSource::DirectMake {
            make_nid,
            field_vals,
        } => {
            maybe_dead_makes.push(*make_nid);
            field_vals.clone()
        }
        ReturnSource::MultiBranch(mb) => {
            let slot = mb.out_idx as usize;
            for (child_rid, child_src) in &mb.children {
                let child_scalars =
                    expand_return_source(module, child_src, field_facts, maybe_dead_makes);
                if let Some(reg) = module.regions.get_mut(*child_rid)
                    && slot < reg.results.len()
                {
                    reg.results.splice(slot..=slot, child_scalars);
                }
            }
            expand_ctrl_outputs(module, mb.ctrl_nid, slot, field_facts)
        }
    }
}

fn expand_ctrl_outputs(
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
            for (k, fact) in field_facts.iter().enumerate() {
                let pos = u32::try_from(new_outs.len()).unwrap_or(u32::MAX);
                let origin = ValueOrigin::NodeOutput {
                    node: ctrl_nid,
                    index: pos,
                };
                let vid = if k == 0 {
                    if let Some(def) = module.values.get_mut(orig_out) {
                        def.origin = origin;
                    }
                    module.edge_facts[orig_out.index()] = fact.clone();
                    orig_out
                } else {
                    let v = module.values.push(ValueDef {
                        origin,
                        region: ctrl_rid,
                        name: None,
                    });
                    module.edge_facts.push(fact.clone());
                    v
                };
                new_outs.push(vid);
                expanded.push(vid);
            }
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
    let start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
    let len = u32::try_from(new_outs.len()).unwrap_or(u32::MAX);
    module.value_pool.extend_from_slice(&new_outs);
    if let Some(node) = module.nodes.get_mut(ctrl_nid) {
        node.outputs = IdSpan::new(start, len);
    }
    expanded
}
