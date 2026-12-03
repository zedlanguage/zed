//! Iterative topological RVSDG region/node cloner and metadata remapper
//! (`O(V + E)`, zero host recursion over arbitrary region nesting).

use zed_ds::DenseMap;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::EdgeFact;
use crate::ir::{ConstVal, ElseArm, NodeId, NodeKind, RegionId, RegionKind, ValueId, ZirModule};
use crate::keypath::{KeyPath, KeyStep, ValueKeyPath};
use crate::rc_liveness::{ModuleLiveness, collect_child_regions};

use super::emit::TrmcEmitter;

/// Module-wide reusable scratch state for strictly `O(V + E)` iterative cloning
/// (allocated once per `lower_trmc_module` invocation, zero per-node/per-func reallocs).
pub(crate) struct CloneScratch {
    pub(crate) vmap: DenseMap<ValueId, ValueId>,
    pub(crate) rmap: DenseMap<RegionId, RegionId>,
    pub(crate) nmap: DenseMap<NodeId, NodeId>,
}

impl CloneScratch {
    pub(crate) fn for_module(module: &ZirModule) -> Self {
        Self {
            vmap: DenseMap::with_capacity(module.values.len()),
            rmap: DenseMap::with_capacity(module.regions.len()),
            nmap: DenseMap::with_capacity(module.nodes.len()),
        }
    }
}

/// Returns the topological node execution order for `rid`.
pub(crate) fn region_topo_nodes(liveness: &ModuleLiveness, rid: RegionId) -> &[NodeId] {
    liveness
        .region(rid)
        .map_or(&[][..], |rl| rl.node_order.as_slice())
}

/// Clones `src_root`'s nodes and child regions iteratively in topological order into `dst_root`.
pub(crate) fn clone_region_iterative(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    e: &mut TrmcEmitter,
    src_root: RegionId,
    dst_root: RegionId,
    scratch: &mut CloneScratch,
) {
    let mut stack: Vec<(RegionId, RegionId, usize)> = vec![(src_root, dst_root, 0)];
    let mut child_buf: Vec<RegionId> = Vec::new();

    while let Some((src_r, dst_r, cursor)) = stack.last_mut() {
        let (src_r, dst_r) = (*src_r, *dst_r);
        let nodes = region_topo_nodes(liveness, src_r);
        if *cursor < nodes.len() {
            let nid = nodes[*cursor];
            child_buf.clear();
            if let Some(node) = module.nodes.get(nid) {
                let _ = collect_child_regions(module, node.kind, &mut child_buf);
            }
            if let Some(child_src) = child_buf
                .iter()
                .copied()
                .find(|&c| scratch.rmap.get(c).is_none())
            {
                let child_dst = alloc_child_region(module, e, child_src, &mut scratch.vmap);
                scratch.rmap.insert(child_src, child_dst);
                stack.push((child_src, child_dst, 0));
                continue;
            }
            emit_cloned_node(module, e, dst_r, nid, scratch);
            *cursor += 1;
        } else {
            stack.pop();
            if let Some(reg) = module.regions.get(src_r) {
                let res: Vec<ValueId> = reg
                    .results
                    .iter()
                    .map(|&rv| e.map_val(&scratch.vmap, rv))
                    .collect();
                e.set_region_results(dst_r, &res);
            }
        }
    }
}

/// Clones a single node (and any child regions it owns) iteratively into `dst_r`.
pub(crate) fn clone_node_iterative(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    e: &mut TrmcEmitter,
    dst_r: RegionId,
    nid: NodeId,
    scratch: &mut CloneScratch,
) {
    let mut child_buf = Vec::new();
    if let Some(node) = module.nodes.get(nid) {
        let _ = collect_child_regions(module, node.kind, &mut child_buf);
    }
    for child_src in child_buf {
        let child_dst = alloc_child_region(module, e, child_src, &mut scratch.vmap);
        scratch.rmap.insert(child_src, child_dst);
        clone_region_iterative(module, liveness, e, child_src, child_dst, scratch);
    }
    emit_cloned_node(module, e, dst_r, nid, scratch);
}

/// Preserves and remaps `module.remaps` and `module.keypaths` onto the rebuilt module.
pub(crate) fn remap_module_metadata(
    module: &ZirModule,
    e: &mut TrmcEmitter,
    scratch: &CloneScratch,
) {
    for remap in &module.remaps {
        if let Some(new_node) = scratch.nmap.get(remap.node).copied() {
            let mut cloned = remap.clone();
            cloned.node = new_node;
            e.push_remap(cloned);
        }
    }
    for kp in &module.keypaths {
        if let Some(remapped) = remap_keypath(kp, &scratch.vmap) {
            e.attach_keypath(remapped);
        }
    }
}

fn remap_keypath(kp: &ValueKeyPath, vmap: &DenseMap<ValueId, ValueId>) -> Option<ValueKeyPath> {
    let new_value = vmap.get(kp.value).copied()?;
    let new_source = match kp.source {
        Some(s) => Some(vmap.get(s).copied()?),
        None => None,
    };
    let mut steps = Vec::with_capacity(kp.keypath.len());
    for step in kp.keypath.as_slice() {
        match step {
            KeyStep::DynamicKey(dv) => steps.push(KeyStep::DynamicKey(vmap.get(*dv).copied()?)),
            other => steps.push(other.clone()),
        }
    }
    Some(ValueKeyPath {
        value: new_value,
        source: new_source,
        transform: kp.transform.clone(),
        keypath: KeyPath::from_steps(steps),
        origin: kp.origin,
    })
}

fn alloc_child_region(
    module: &ZirModule,
    e: &mut TrmcEmitter,
    child_src: RegionId,
    vmap: &mut DenseMap<ValueId, ValueId>,
) -> RegionId {
    let c_kind = module
        .regions
        .get(child_src)
        .map_or(RegionKind::GammaBranch, |r| r.kind);
    let specs: Vec<ParamSpec> = module
        .regions
        .get(child_src)
        .map_or(&[][..], |r| r.params.as_slice())
        .iter()
        .map(|&pv| ParamSpec::new(module.edge_fact(pv).cloned().unwrap_or_default()))
        .collect();
    let (child_dst, new_ps) = e.create_region(c_kind, &specs);
    if let Some(creg) = module.regions.get(child_src) {
        for (&op, &np) in creg.params.iter().zip(new_ps.iter()) {
            vmap.insert(op, np);
        }
    }
    child_dst
}

fn emit_cloned_node(
    module: &ZirModule,
    e: &mut TrmcEmitter,
    dst_rid: RegionId,
    nid: NodeId,
    scratch: &mut CloneScratch,
) {
    let Some(node) = module.nodes.get(nid) else {
        return;
    };
    let sp = module.node_span(nid).unwrap_or_else(Span::synthetic);
    let ins: Vec<ValueId> = module
        .node_inputs(nid)
        .unwrap_or(&[])
        .iter()
        .map(|&iv| e.map_val(&scratch.vmap, iv))
        .collect();
    let orig_outs = module.node_outputs(nid).unwrap_or(&[]);
    let out_facts: Vec<EdgeFact> = orig_outs
        .iter()
        .map(|&ov| module.edge_fact(ov).cloned().unwrap_or_default())
        .collect();
    let (new_nid, new_outs) = match node.kind {
        NodeKind::Const(cid) => {
            let cv = module.const_val(cid).cloned().unwrap_or(ConstVal::Unit);
            let (nn, v) = e.emit_const(dst_rid, cv, out_facts[0].clone(), sp);
            (nn, vec![v])
        }
        NodeKind::Prim(op) => {
            let (nn, v) = e.emit_prim(dst_rid, op, &ins, out_facts[0].clone(), sp);
            (nn, vec![v])
        }
        NodeKind::LoadParam { index } => {
            let (nn, v) = e.emit_load_param(dst_rid, index, out_facts[0].clone(), sp);
            (nn, vec![v])
        }
        NodeKind::Apply { target } => e.emit_apply(dst_rid, target, &ins, &out_facts, sp),
        NodeKind::PortCall { port, op } => {
            e.emit_port_call(dst_rid, port, op, &ins, &out_facts, sp)
        }
        NodeKind::Return => (e.emit_return(dst_rid, &ins, sp), Vec::new()),
        compound => emit_cloned_compound(
            module,
            e,
            dst_rid,
            compound,
            &ins,
            &out_facts,
            sp,
            &scratch.rmap,
        ),
    };
    scratch.nmap.insert(nid, new_nid);
    for (&old_o, new_o) in orig_outs.iter().zip(new_outs) {
        scratch.vmap.insert(old_o, new_o);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "compound RVSDG node cloner maps child regions and forwards inputs/facts"
)]
fn emit_cloned_compound(
    module: &ZirModule,
    e: &mut TrmcEmitter,
    dst_rid: RegionId,
    kind: NodeKind,
    ins: &[ValueId],
    out_facts: &[EdgeFact],
    sp: Span,
    rmap: &DenseMap<RegionId, RegionId>,
) -> (NodeId, Vec<ValueId>) {
    match kind {
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let nb = rmap.get(body).copied().unwrap_or(body);
            let (nn, v) = e.emit_lambda(
                dst_rid,
                nb,
                param_count,
                result_count,
                ins,
                out_facts[0].clone(),
                sp,
            );
            (nn, vec![v])
        }
        NodeKind::Gamma { branches } => {
            let new_brs: Vec<RegionId> = module
                .gamma_branches(branches)
                .unwrap_or(&[])
                .iter()
                .map(|&br| rmap.get(br).copied().unwrap_or(br))
                .collect();
            e.emit_gamma(dst_rid, ins[0], &ins[1..], &new_brs, out_facts, sp)
        }
        NodeKind::Theta { body } => {
            let nb = rmap.get(body).copied().unwrap_or(body);
            e.emit_theta(dst_rid, nb, ins, out_facts, sp)
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let nb = rmap.get(body).copied().unwrap_or(body);
            let new_arms: Vec<ElseArm> = module
                .else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .map(|a| ElseArm {
                    atom: a.atom,
                    handler: rmap.get(a.handler).copied().unwrap_or(a.handler),
                })
                .collect();
            let ndef = default_arm.map(|d| rmap.get(d).copied().unwrap_or(d));
            e.emit_else_handle(dst_rid, nb, &new_arms, ndef, ins, out_facts, sp)
        }
        _ => (NodeId(0), Vec::new()),
    }
}
