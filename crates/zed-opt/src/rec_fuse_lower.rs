//! Strictly `O(|func|)` iterative single-function RVSDG cloner, metadata
//! remapper, and `AliasClass::Unique` conservation pass for `zed-opt::rec_fuse`.

use zed_ds::Id;
use zed_hash::{FxHashMap, FxHashSet};
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ElseArm, FuncId, KeyPath, KeyStep, NodeId, NodeKind, ParamSpec,
    RegionId, RegionKind, ValueId, ValueKeyPath, ZirError, ZirModule,
};

use super::analyze::{collect_children, topo_nodes};
pub(crate) use super::builder::{OptCloneScratch, OptEmitter};

/// Rewrites ONLY `target_func`/`target_region` into an isolated single-function
/// patch [`ZirModule`] in strictly `O(|old_func| + |patch|)` time.
#[expect(
    clippy::too_many_arguments,
    reason = "rebuilds single caller function into isolated O(|func|) patch"
)]
pub(crate) fn rewrite_single_func_opt<R, F>(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
    target_func: FuncId,
    target_region: RegionId,
    dropped_remaps: &[NodeId],
    scratch: &mut OptCloneScratch,
    mut rewrite_body: F,
) -> Result<(ZirModule, R), ZirError>
where
    F: FnMut(
        &ZirModule,
        &[Vec<NodeId>],
        &mut OptEmitter,
        RegionId,
        RegionId,
        &mut OptCloneScratch,
    ) -> R,
{
    scratch.clear();
    let mut e = OptEmitter::new();
    let func = &module.funcs.as_slice()[target_func.index()];
    let orig_reg = &module.regions.as_slice()[target_region.index()];
    let specs: Vec<ParamSpec> = orig_reg
        .params
        .iter()
        .map(|&pv| ParamSpec::new(module.edge_fact(pv).cloned().unwrap_or_default()))
        .collect();
    let (_, nbody, nps) = e.begin_function(func.name, &specs, func.exported, func.span);
    scratch.rmap.insert(target_region, nbody);
    for (&op, &np) in orig_reg.params.iter().zip(nps.iter()) {
        scratch.vmap.insert(op, np);
    }
    let emitted = rewrite_body(module, region_orders, &mut e, target_region, nbody, scratch);
    let res: Vec<_> = orig_reg
        .results
        .iter()
        .map(|&rv| e.map_val(&scratch.vmap, rv))
        .collect();
    e.set_region_results(nbody, &res);
    let out = finalize_opt_patch(
        module,
        target_region,
        e,
        scratch,
        remap_index,
        keypath_index,
        dropped_remaps,
    )?;
    Ok((out, emitted))
}

pub(crate) fn clone_region_opt(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut OptEmitter,
    src_root: RegionId,
    dst_root: RegionId,
    scratch: &mut OptCloneScratch,
) {
    let mut stack: Vec<(RegionId, RegionId, usize, usize)> = vec![(src_root, dst_root, 0, 0)];
    let mut child_buf = Vec::new();
    while let Some((src_r, dst_r, cursor, child_idx)) = stack.last_mut() {
        let (src_r, dst_r) = (*src_r, *dst_r);
        let nodes = topo_nodes(region_orders, src_r);
        if *cursor < nodes.len() {
            let nid = nodes[*cursor];
            child_buf.clear();
            collect_children(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            if *child_idx < child_buf.len() {
                let c_src = child_buf[*child_idx];
                *child_idx += 1;
                let c_dst = alloc_child_opt(module, e, c_src, &mut scratch.vmap);
                scratch.rmap.insert(c_src, c_dst);
                stack.push((c_src, c_dst, 0, 0));
                continue;
            }
            emit_cloned_node_opt(module, e, dst_r, nid, scratch);
            *cursor += 1;
            *child_idx = 0;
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
    region_orders: &[Vec<NodeId>],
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
        clone_region_opt(module, region_orders, e, c_src, c_dst, scratch);
    }
    emit_cloned_node_opt(module, e, dst_r, nid, scratch);
}

fn alloc_child_opt(
    module: &ZirModule,
    e: &mut OptEmitter,
    c_src: RegionId,
    vmap: &mut FxHashMap<ValueId, ValueId>,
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
            let nb = scratch.rmap.get(&body).copied().unwrap_or(RegionId(0));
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
                .map(|br| scratch.rmap.get(br).copied().unwrap_or(RegionId(0)))
                .collect();
            e.emit_gamma(dst_r, ins[0], &ins[1..], &brs, out_facts, sp)
        }
        NodeKind::Theta { body } => {
            let nb = scratch.rmap.get(&body).copied().unwrap_or(RegionId(0));
            e.emit_theta(dst_r, nb, ins, out_facts, sp)
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let nb = scratch.rmap.get(&body).copied().unwrap_or(RegionId(0));
            let new_arms: Vec<ElseArm> = module
                .else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .map(|a| ElseArm {
                    atom: a.atom,
                    handler: scratch.rmap.get(&a.handler).copied().unwrap_or(RegionId(0)),
                })
                .collect();
            let ndef = default_arm.map(|d| scratch.rmap.get(&d).copied().unwrap_or(RegionId(0)));
            e.emit_else_handle(dst_r, nb, &new_arms, ndef, ins, out_facts, sp)
        }
        _ => (NodeId(0), Vec::new()),
    }
}

fn finalize_opt_patch(
    orig: &ZirModule,
    old_body: RegionId,
    mut e: OptEmitter,
    scratch: &OptCloneScratch,
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
    dropped_remaps: &[NodeId],
) -> Result<ZirModule, ZirError> {
    let dropped_set: FxHashSet<NodeId> = dropped_remaps.iter().copied().collect();
    let mut stack = vec![old_body];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        let reg = &orig.regions.as_slice()[rid.index()];
        for &pv in &reg.params {
            if let Some(kp_idx) = keypath_index.get(pv.index()).copied().flatten()
                && let Some(remapped) = remap_kp_opt(&orig.keypaths[kp_idx], &scratch.vmap)
            {
                e.attach_keypath(remapped);
            }
        }
        for &nid in &reg.nodes {
            if !dropped_set.contains(&nid)
                && let Some(r_idx) = remap_index.get(nid.index()).copied().flatten()
                && let Some(&nn) = scratch.nmap.get(&nid)
            {
                let mut cloned = orig.remaps[r_idx].clone();
                cloned.node = nn;
                e.attach_remap(cloned);
            }
            for &ov in orig.node_outputs(nid).unwrap_or(&[]) {
                if let Some(kp_idx) = keypath_index.get(ov.index()).copied().flatten()
                    && let Some(remapped) = remap_kp_opt(&orig.keypaths[kp_idx], &scratch.vmap)
                {
                    e.attach_keypath(remapped);
                }
            }
            child_buf.clear();
            collect_children(
                orig,
                orig.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            stack.extend_from_slice(&child_buf);
        }
    }
    let mut out = e.finish()?;
    for ef in &mut out.edge_facts {
        if let AliasClass::Region(old) = ef.alias {
            ef.alias = scratch
                .rmap
                .get(&old)
                .copied()
                .map_or(AliasClass::Shared, AliasClass::Region);
        }
    }
    downgrade_multi_use_unique_opt(&mut out);
    Ok(out)
}

fn remap_kp_opt(kp: &ValueKeyPath, vmap: &FxHashMap<ValueId, ValueId>) -> Option<ValueKeyPath> {
    let nv = vmap.get(&kp.value).copied()?;
    let ns = match kp.source {
        Some(s) => Some(vmap.get(&s).copied()?),
        None => None,
    };
    let mut steps = Vec::with_capacity(kp.keypath.len());
    for step in kp.keypath.as_slice() {
        match step {
            KeyStep::DynamicKey(dv) => steps.push(KeyStep::DynamicKey(vmap.get(dv).copied()?)),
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
