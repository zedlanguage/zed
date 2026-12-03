//! Strictly `O(V + E)` iterative RVSDG cloner, metadata remapper, and
//! `AliasClass::Unique` conservation pass for `zed-opt::rec_fuse`.

use zed_ds::{DenseMap, Id};
use zed_span::Span;
use zed_zir::rc_liveness::ModuleLiveness;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ElseArm, FuncId, KeyPath, KeyStep, NodeId, NodeKind, ParamSpec,
    RegionId, RegionKind, ValueId, ValueKeyPath, ZirError, ZirModule,
};

use super::analyze::{collect_children, topo_nodes};
pub(crate) use super::builder::{OptCloneScratch, OptEmitter};

/// Rebuilds `module` cloning all functions except `target_func`/`target_region`,
/// which is rewritten via `rewrite_body`, preserving remaps/keypaths/region aliases.
pub(crate) fn rewrite_module_region<F>(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    target_func: FuncId,
    target_region: RegionId,
    dropped_remap: Option<NodeId>,
    mut rewrite_body: F,
) -> Result<(ZirModule, NodeId), ZirError>
where
    F: FnMut(
        &ZirModule,
        &ModuleLiveness,
        &mut OptEmitter,
        RegionId,
        RegionId,
        &mut OptCloneScratch,
    ) -> NodeId,
{
    let mut e = OptEmitter::new();
    let mut scratch = OptCloneScratch::for_module(module);
    let mut emitted = NodeId(0);
    for (fid, func) in module.funcs.iter_enumerated() {
        let orig_reg = &module.regions.as_slice()[func.body.index()];
        let specs: Vec<ParamSpec> = orig_reg
            .params
            .iter()
            .map(|&pv| ParamSpec::new(module.edge_fact(pv).cloned().unwrap_or_default()))
            .collect();
        let (nfid, nbody, nps) = e.begin_function(func.name, &specs, func.exported, func.span);
        scratch.rmap.insert(func.body, nbody);
        if module.entry == Some(fid) {
            e.set_entry(nfid);
        }
        for (&op, &np) in orig_reg.params.iter().zip(nps.iter()) {
            scratch.vmap.insert(op, np);
        }
        if fid == target_func && func.body == target_region {
            emitted = rewrite_body(module, liveness, &mut e, func.body, nbody, &mut scratch);
            let res: Vec<_> = orig_reg
                .results
                .iter()
                .map(|&rv| e.map_val(&scratch.vmap, rv))
                .collect();
            e.set_region_results(nbody, &res);
        } else {
            clone_region_opt(module, liveness, &mut e, func.body, nbody, &mut scratch);
        }
    }
    let out = finalize_opt_module(module, e, &scratch, dropped_remap)?;
    Ok((out, emitted))
}

pub(crate) fn clone_region_opt(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    e: &mut OptEmitter,
    src_root: RegionId,
    dst_root: RegionId,
    scratch: &mut OptCloneScratch,
) {
    let mut stack: Vec<(RegionId, RegionId, usize)> = vec![(src_root, dst_root, 0)];
    let mut child_buf = Vec::new();
    while let Some((src_r, dst_r, cursor)) = stack.last_mut() {
        let (src_r, dst_r) = (*src_r, *dst_r);
        let nodes = topo_nodes(liveness, src_r);
        if *cursor < nodes.len() {
            let nid = nodes[*cursor];
            child_buf.clear();
            collect_children(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            if let Some(c_src) = child_buf
                .iter()
                .copied()
                .find(|&c| scratch.rmap.get(c).is_none())
            {
                let c_dst = alloc_child_opt(module, e, c_src, &mut scratch.vmap);
                scratch.rmap.insert(c_src, c_dst);
                stack.push((c_src, c_dst, 0));
                continue;
            }
            emit_cloned_node_opt(module, e, dst_r, nid, scratch);
            *cursor += 1;
        } else {
            stack.pop();
            let res: Vec<_> = module.regions.as_slice()[src_r.index()]
                .results
                .iter()
                .map(|&rv| e.map_val(&scratch.vmap, rv))
                .collect();
            e.set_region_results(dst_r, &res);
        }
    }
}

pub(crate) fn clone_node_opt(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    e: &mut OptEmitter,
    dst_r: RegionId,
    nid: NodeId,
    scratch: &mut OptCloneScratch,
) {
    let mut child_buf = Vec::new();
    collect_children(
        module,
        module.nodes.as_slice()[nid.index()].kind,
        &mut child_buf,
    );
    for c_src in child_buf {
        let c_dst = alloc_child_opt(module, e, c_src, &mut scratch.vmap);
        scratch.rmap.insert(c_src, c_dst);
        clone_region_opt(module, liveness, e, c_src, c_dst, scratch);
    }
    emit_cloned_node_opt(module, e, dst_r, nid, scratch);
}

fn alloc_child_opt(
    module: &ZirModule,
    e: &mut OptEmitter,
    c_src: RegionId,
    vmap: &mut DenseMap<ValueId, ValueId>,
) -> RegionId {
    let kind = module
        .regions
        .get(c_src)
        .map_or(RegionKind::GammaBranch, |r| r.kind);
    let orig_ps = module
        .regions
        .get(c_src)
        .map_or(&[][..], |r| r.params.as_slice());
    let specs: Vec<ParamSpec> = orig_ps
        .iter()
        .map(|&pv| ParamSpec::new(module.edge_fact(pv).cloned().unwrap_or_default()))
        .collect();
    let (c_dst, nps) = e.create_region(kind, &specs);
    for (&op, &np) in orig_ps.iter().zip(nps.iter()) {
        vmap.insert(op, np);
    }
    c_dst
}

fn emit_cloned_node_opt(
    module: &ZirModule,
    e: &mut OptEmitter,
    dst_r: RegionId,
    nid: NodeId,
    scratch: &mut OptCloneScratch,
) {
    let node = &module.nodes.as_slice()[nid.index()];
    let sp = module
        .node_spans
        .get(nid.index())
        .copied()
        .unwrap_or_else(Span::synthetic);
    let ins: Vec<ValueId> = module
        .node_inputs(nid)
        .unwrap_or(&[])
        .iter()
        .map(|&v| e.map_val(&scratch.vmap, v))
        .collect();
    let orig_outs = module.node_outputs(nid).unwrap_or(&[]);
    let out_facts: Vec<EdgeFact> = orig_outs
        .iter()
        .map(|&ov| module.edge_fact(ov).cloned().unwrap_or_default())
        .collect();
    let (nn, nouts) = match node.kind {
        NodeKind::Const(cid) => {
            let cv = module.consts.get(cid).cloned().unwrap_or(ConstVal::Unit);
            let (n, v) = e.emit_const(dst_r, cv, out_facts[0].clone(), sp);
            (n, vec![v])
        }
        NodeKind::Prim(op) => {
            let (n, v) = e.emit_prim(dst_r, op, &ins, out_facts[0].clone(), sp);
            (n, vec![v])
        }
        NodeKind::LoadParam { index } => {
            let (n, v) = e.emit_load_param(dst_r, index, out_facts[0].clone(), sp);
            (n, vec![v])
        }
        NodeKind::Return => (e.emit_return(dst_r, &ins, sp), Vec::new()),
        NodeKind::Apply { target } => e.emit_apply(dst_r, target, &ins, &out_facts, sp),
        NodeKind::PortCall { port, op } => e.emit_port_call(dst_r, port, op, &ins, &out_facts, sp),
        _ => emit_compound_opt(module, e, dst_r, node.kind, &ins, &out_facts, sp, scratch),
    };
    scratch.nmap.insert(nid, nn);
    for (&oo, &no) in orig_outs.iter().zip(nouts.iter()) {
        scratch.vmap.insert(oo, no);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "clones compound RVSDG nodes using remapped regions"
)]
fn emit_compound_opt(
    module: &ZirModule,
    e: &mut OptEmitter,
    dst_r: RegionId,
    kind: NodeKind,
    ins: &[ValueId],
    out_facts: &[EdgeFact],
    sp: Span,
    scratch: &OptCloneScratch,
) -> (NodeId, Vec<ValueId>) {
    match kind {
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let nb = scratch.rmap.get(body).copied().unwrap_or(RegionId(0));
            let (n, v) = e.emit_lambda(
                dst_r,
                nb,
                param_count,
                result_count,
                ins,
                out_facts[0].clone(),
                sp,
            );
            (n, vec![v])
        }
        NodeKind::Gamma { branches } => {
            let brs: Vec<RegionId> = module
                .gamma_branches(branches)
                .unwrap_or(&[])
                .iter()
                .map(|&br| scratch.rmap.get(br).copied().unwrap_or(RegionId(0)))
                .collect();
            e.emit_gamma(dst_r, ins[0], &ins[1..], &brs, out_facts, sp)
        }
        NodeKind::Theta { body } => {
            let nb = scratch.rmap.get(body).copied().unwrap_or(RegionId(0));
            e.emit_theta(dst_r, nb, ins, out_facts, sp)
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let nb = scratch.rmap.get(body).copied().unwrap_or(RegionId(0));
            let new_arms: Vec<ElseArm> = module
                .else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .map(|a| ElseArm {
                    atom: a.atom,
                    handler: scratch.rmap.get(a.handler).copied().unwrap_or(RegionId(0)),
                })
                .collect();
            let ndef = default_arm.map(|d| scratch.rmap.get(d).copied().unwrap_or(RegionId(0)));
            e.emit_else_handle(dst_r, nb, &new_arms, ndef, ins, out_facts, sp)
        }
        _ => (NodeId(0), Vec::new()),
    }
}

fn finalize_opt_module(
    orig: &ZirModule,
    mut e: OptEmitter,
    scratch: &OptCloneScratch,
    dropped_remap: Option<NodeId>,
) -> Result<ZirModule, ZirError> {
    for info in &orig.remaps {
        if dropped_remap == Some(info.node) {
            continue;
        }
        if let Some(nn) = scratch.nmap.get(info.node).copied() {
            let mut cloned = info.clone();
            cloned.node = nn;
            e.attach_remap(cloned);
        }
    }
    for kp in &orig.keypaths {
        if let Some(remapped) = remap_kp_opt(kp, &scratch.vmap) {
            e.attach_keypath(remapped);
        }
    }
    let mut out = e.finish()?;
    for ef in &mut out.edge_facts {
        if let AliasClass::Region(old) = ef.alias {
            ef.alias = scratch
                .rmap
                .get(old)
                .copied()
                .map_or(AliasClass::Shared, AliasClass::Region);
        }
    }
    downgrade_multi_use_unique_opt(&mut out);
    Ok(out)
}

fn remap_kp_opt(kp: &ValueKeyPath, vmap: &DenseMap<ValueId, ValueId>) -> Option<ValueKeyPath> {
    let nv = vmap.get(kp.value).copied()?;
    let ns = match kp.source {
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
        value: nv,
        source: ns,
        transform: kp.transform.clone(),
        keypath: KeyPath::from_steps(steps),
        origin: kp.origin,
    })
}

fn downgrade_multi_use_unique_opt(module: &mut ZirModule) {
    let mut counts = vec![0u32; module.values.len()];
    for (_, reg) in module.regions.iter_enumerated() {
        for &rv in &reg.results {
            counts[rv.index()] = counts[rv.index()].saturating_add(1);
        }
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        if node.kind == NodeKind::Return {
            continue;
        }
        for &iv in module.node_inputs(nid).unwrap_or(&[]) {
            counts[iv.index()] = counts[iv.index()].saturating_add(1);
        }
    }
    for (idx, ef) in module.edge_facts.iter_mut().enumerate() {
        if ef.alias == AliasClass::Unique && counts[idx] > 1 {
            ef.alias = AliasClass::Shared;
        }
    }
}
