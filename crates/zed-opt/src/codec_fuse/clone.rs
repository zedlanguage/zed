//! Bounded `O(|R|)` RVSDG region-tree cloning and slot-splicing helpers for
//! inlining consumer push-automaton step transitions into producer emit sites.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    EdgeFact, ElseArm, IdSpan, Node, NodeId, NodeKind, Region, RegionId, RegionKind, ValueDef,
    ValueId, ValueOrigin, ZirModule,
};

use crate::wave_o8_util::push_value_pool;

/// Appends a slice of child [`RegionId`]s into `module.region_pool`.
pub(super) fn push_region_pool(module: &mut ZirModule, regs: &[RegionId]) -> IdSpan {
    let start = module.region_pool.len() as u32;
    module.region_pool.extend_from_slice(regs);
    IdSpan {
        start,
        len: regs.len() as u32,
    }
}

/// Appends a slice of [`ElseArm`]s into `module.else_arm_pool`.
pub(super) fn push_else_arm_pool(module: &mut ZirModule, arms: &[ElseArm]) -> IdSpan {
    let start = module.else_arm_pool.len() as u32;
    module.else_arm_pool.extend_from_slice(arms);
    IdSpan {
        start,
        len: arms.len() as u32,
    }
}

/// Maps `vid` through `vmap`, falling back to `vid` for outer-scope captures.
#[inline]
pub(super) fn remap_val(vmap: &FastHashMap<ValueId, ValueId>, vid: ValueId) -> ValueId {
    vmap.get(&vid).copied().unwrap_or(vid)
}

fn fact_of(module: &ZirModule, vid: ValueId) -> EdgeFact {
    module
        .edge_facts
        .get(vid.index())
        .cloned()
        .unwrap_or_default()
}

/// Allocates a new region parameter [`ValueId`] inside `region` copying `fact_src`'s `EdgeFact`.
pub(super) fn alloc_region_param(
    module: &mut ZirModule,
    region: RegionId,
    param_idx: u32,
    fact_src: ValueId,
) -> ValueId {
    let fact = fact_of(module, fact_src);
    let vid = module.values.push(ValueDef {
        region,
        origin: ValueOrigin::RegionParam {
            region,
            index: param_idx,
        },
        name: None,
    });
    module.edge_facts.push(fact);
    vid
}

/// Clones `src_region` into a brand-new child region with identical [`RegionKind`],
/// parameter count/facts, cloned nodes, and remapped results.
pub(super) fn clone_subregion(
    module: &mut ZirModule,
    src_region: RegionId,
    outer_map: &FastHashMap<ValueId, ValueId>,
) -> Option<RegionId> {
    let r = module.regions.get(src_region)?;
    let (kind, src_params, src_nodes, src_results) =
        (r.kind, r.params.clone(), r.nodes.clone(), r.results.clone());
    let dst_region = module.regions.push(Region {
        kind,
        params: Vec::with_capacity(src_params.len()),
        nodes: Vec::with_capacity(src_nodes.len()),
        results: Vec::with_capacity(src_results.len()),
    });
    let mut local_map = outer_map.clone();
    let mut dst_params = Vec::with_capacity(src_params.len());
    for (idx, &sp) in src_params.iter().enumerate() {
        let dp = alloc_region_param(module, dst_region, idx as u32, sp);
        local_map.insert(sp, dp);
        dst_params.push(dp);
    }
    for r in module.regions.get_mut(dst_region).as_mut_slice() {
        r.params = std::mem::take(&mut dst_params);
    }
    for nid in src_nodes {
        clone_node_into(module, nid, dst_region, &mut local_map)?;
    }
    let mut dst_results: Vec<ValueId> = src_results
        .iter()
        .map(|&v| remap_val(&local_map, v))
        .collect();
    for r in module.regions.get_mut(dst_region).as_mut_slice() {
        r.results = std::mem::take(&mut dst_results);
    }
    Some(dst_region)
}

/// Clones a single node `src_nid` into `dst_region`, updating `vmap` with its new outputs.
pub(super) fn clone_node_into(
    module: &mut ZirModule,
    src_nid: NodeId,
    dst_region: RegionId,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> Option<NodeId> {
    let kind = module.nodes.get(src_nid)?.kind;
    let src_ins = module.node_inputs(src_nid).unwrap_or(&[]).to_vec();
    let src_outs = module.node_outputs(src_nid).unwrap_or(&[]).to_vec();
    let span = module
        .node_spans
        .get(src_nid.index())
        .copied()
        .unwrap_or_else(Span::synthetic);
    let new_kind = clone_node_kind(module, kind, vmap)?;
    let mapped_ins: Vec<ValueId> = src_ins.iter().map(|&v| remap_val(vmap, v)).collect();
    let in_span = push_value_pool(module, &mapped_ins);
    let dst_nid = module.nodes.push(Node {
        region: dst_region,
        kind: new_kind,
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);
    crate::closure_defunc::copy_node_remap_info(module, src_nid, dst_nid);
    let mut new_outs = Vec::with_capacity(src_outs.len());
    for (idx, &so) in src_outs.iter().enumerate() {
        let fact = fact_of(module, so);
        let nv = module.values.push(ValueDef {
            region: dst_region,
            origin: ValueOrigin::NodeOutput {
                node: dst_nid,
                index: idx as u32,
            },
            name: None,
        });
        module.edge_facts.push(fact);
        vmap.insert(so, nv);
        new_outs.push(nv);
    }
    let out_span = push_value_pool(module, &new_outs);
    for n in module.nodes.get_mut(dst_nid).as_mut_slice() {
        n.outputs = out_span;
    }
    for r in module.regions.get_mut(dst_region).as_mut_slice() {
        r.nodes.push(dst_nid);
    }
    Some(dst_nid)
}

fn clone_node_kind(
    module: &mut ZirModule,
    kind: NodeKind,
    vmap: &FastHashMap<ValueId, ValueId>,
) -> Option<NodeKind> {
    match kind {
        NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::LoadParam { .. } => Some(kind),
        NodeKind::Theta { body } => {
            let nb = clone_subregion(module, body, vmap)?;
            Some(NodeKind::Theta { body: nb })
        }
        NodeKind::Gamma { branches } => {
            let src_brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let mut dst_brs = Vec::with_capacity(src_brs.len());
            for br in src_brs {
                dst_brs.push(clone_subregion(module, br, vmap)?);
            }
            Some(NodeKind::Gamma {
                branches: push_region_pool(module, &dst_brs),
            })
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let new_body = clone_subregion(module, body, vmap)?;
            let src_arms = module.else_arms(arms).unwrap_or(&[]).to_vec();
            let mut dst_arms = Vec::with_capacity(src_arms.len());
            for arm in src_arms {
                let handler = clone_subregion(module, arm.handler, vmap)?;
                dst_arms.push(ElseArm {
                    atom: arm.atom,
                    handler,
                });
            }
            let new_default = match default_arm {
                Some(da) => Some(clone_subregion(module, da, vmap)?),
                None => None,
            };
            Some(NodeKind::ElseHandle {
                body: new_body,
                arms: push_else_arm_pool(module, &dst_arms),
                default_arm: new_default,
            })
        }
        _ => None,
    }
}

/// Allocates a fresh empty [`Region`] of `kind` with zero parameters.
pub(super) fn create_empty_region(module: &mut ZirModule, kind: RegionKind) -> RegionId {
    module.regions.push(Region {
        kind,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    })
}

/// Splices `replacement` values into `nid`'s input list at `slot`.
pub(super) fn splice_node_inputs(
    module: &mut ZirModule,
    nid: NodeId,
    slot: usize,
    replacement: &[ValueId],
) {
    let old = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let mut next = Vec::with_capacity(old.len() + replacement.len());
    next.extend_from_slice(&old[..slot]);
    next.extend_from_slice(replacement);
    next.extend_from_slice(&old[(slot + 1)..]);
    let span = push_value_pool(module, &next);
    for n in module.nodes.get_mut(nid).as_mut_slice() {
        n.inputs = span;
    }
}

/// Splices `fact_srcs.len()` parameter slots into `rid` at `slot`, reusing `old[slot]`'s `ValueId`.
pub(super) fn splice_region_params(
    module: &mut ZirModule,
    rid: RegionId,
    slot: usize,
    fact_srcs: &[ValueId],
) -> Vec<ValueId> {
    let old = module
        .regions
        .get(rid)
        .map(|r| r.params.clone())
        .unwrap_or_default();
    let first_vid = old[slot];
    let first_fact = fact_of(module, fact_srcs[0]);
    for ef in module.edge_facts.get_mut(first_vid.index()).as_mut_slice() {
        **ef = first_fact.clone();
    }
    let mut fresh = Vec::with_capacity(fact_srcs.len());
    fresh.push(first_vid);
    for (offset, &src) in fact_srcs.iter().enumerate().skip(1) {
        fresh.push(alloc_region_param(module, rid, (slot + offset) as u32, src));
    }
    let mut next = Vec::with_capacity(old.len() + fresh.len());
    next.extend_from_slice(&old[..slot]);
    next.extend_from_slice(&fresh);
    next.extend_from_slice(&old[(slot + 1)..]);
    for (idx, &vid) in next.iter().enumerate() {
        for vdef in module.values.get_mut(vid).as_mut_slice() {
            vdef.origin = ValueOrigin::RegionParam {
                region: rid,
                index: idx as u32,
            };
        }
    }
    for r in module.regions.get_mut(rid).as_mut_slice() {
        r.params = std::mem::take(&mut next);
    }
    fresh
}

/// Splices `replacement` values into `rid`'s result list at `slot`.
pub(super) fn splice_region_results(
    module: &mut ZirModule,
    rid: RegionId,
    slot: usize,
    replacement: &[ValueId],
) {
    let old = module
        .regions
        .get(rid)
        .map(|r| r.results.clone())
        .unwrap_or_default();
    let mut next = Vec::with_capacity(old.len() + replacement.len());
    next.extend_from_slice(&old[..slot]);
    next.extend_from_slice(replacement);
    next.extend_from_slice(&old[(slot + 1)..]);
    for r in module.regions.get_mut(rid).as_mut_slice() {
        r.results = std::mem::take(&mut next);
    }
}

/// Splices `fact_srcs.len()` outputs into `nid` at `slot`, reusing `old[slot]`'s `ValueId`.
pub(super) fn splice_node_outputs(
    module: &mut ZirModule,
    nid: NodeId,
    slot: usize,
    fact_srcs: &[ValueId],
) -> Vec<ValueId> {
    let region = module.nodes.get(nid).map_or(RegionId(0), |n| n.region);
    let old = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let first_vid = old[slot];
    let first_fact = fact_of(module, fact_srcs[0]);
    for ef in module.edge_facts.get_mut(first_vid.index()).as_mut_slice() {
        **ef = first_fact.clone();
    }
    let mut fresh = Vec::with_capacity(fact_srcs.len());
    fresh.push(first_vid);
    for (offset, &src) in fact_srcs.iter().enumerate().skip(1) {
        let fact = fact_of(module, src);
        let vid = module.values.push(ValueDef {
            region,
            origin: ValueOrigin::NodeOutput {
                node: nid,
                index: (slot + offset) as u32,
            },
            name: None,
        });
        module.edge_facts.push(fact);
        fresh.push(vid);
    }
    let mut next = Vec::with_capacity(old.len() + fresh.len());
    next.extend_from_slice(&old[..slot]);
    next.extend_from_slice(&fresh);
    next.extend_from_slice(&old[(slot + 1)..]);
    for (idx, &vid) in next.iter().enumerate() {
        for vdef in module.values.get_mut(vid).as_mut_slice() {
            vdef.origin = ValueOrigin::NodeOutput {
                node: nid,
                index: idx as u32,
            };
        }
    }
    let span = push_value_pool(module, &next);
    for n in module.nodes.get_mut(nid).as_mut_slice() {
        n.outputs = span;
    }
    fresh
}
