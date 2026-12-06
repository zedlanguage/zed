//! Strictly `O(|func|)` iterative topological cloner, metadata remapper,
//! `AliasClass::Unique` conservation pass, live-module compaction, and
//! function signature checks for `zed-verify::rec_fuse_check`.

use zed_ds::Id;
use zed_hash::{FxHashMap, FxHashSet};
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ElseArm, FuncId, KeyPath, KeyStep, NodeId, NodeKind, ParamSpec,
    RegionId, RegionKind, ValueId, ValueKeyPath, ZirError, ZirModule,
};

use crate::fuse_check::find_multi_use_unique_values;

use super::RecFuseCheckError;
pub(crate) use super::builder::{VerifyCloneScratch, VerifyEmitter};

/// Collects direct child regions of `kind` into `out`.
pub(crate) fn collect_kind_children(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => out.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            if let Some(def) = default_arm {
                out.push(def);
            }
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}

/// Returns precomputed topological node order of `rid`.
pub(crate) fn topo_nodes(region_orders: &[Vec<NodeId>], rid: RegionId) -> &[NodeId] {
    region_orders
        .get(rid.index())
        .map_or(&[][..], Vec::as_slice)
}

/// Iteratively clones `src_root` into `dst_root` in topological order.
pub(crate) fn clone_region_iterative(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut VerifyEmitter,
    src_root: RegionId,
    dst_root: RegionId,
    scratch: &mut VerifyCloneScratch,
) {
    let mut stack: Vec<(RegionId, RegionId, usize, usize)> = vec![(src_root, dst_root, 0, 0)];
    let mut child_buf: Vec<RegionId> = Vec::new();
    while let Some((src_r, dst_r, cursor, child_idx)) = stack.last_mut() {
        let (src_r, dst_r) = (*src_r, *dst_r);
        let nodes = topo_nodes(region_orders, src_r);
        if *cursor < nodes.len() {
            let nid = nodes[*cursor];
            child_buf.clear();
            collect_kind_children(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            if *child_idx < child_buf.len() {
                let c_src = child_buf[*child_idx];
                *child_idx += 1;
                let c_dst = alloc_child_region(module, e, c_src, &mut scratch.vmap);
                scratch.rmap.insert(c_src, c_dst);
                stack.push((c_src, c_dst, 0, 0));
                continue;
            }
            emit_cloned_node(module, e, dst_r, nid, scratch);
            *cursor += 1;
            *child_idx = 0;
        } else {
            stack.pop();
            let res: Vec<ValueId> = module.regions.as_slice()[src_r.index()]
                .results
                .iter()
                .map(|&rv| e.map_val(&scratch.vmap, rv))
                .collect();
            e.set_region_results(dst_r, &res);
        }
    }
}

/// Iteratively clones a single node (and its owned child regions) into `dst_r`.
pub(crate) fn clone_node_iterative(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    e: &mut VerifyEmitter,
    dst_r: RegionId,
    nid: NodeId,
    scratch: &mut VerifyCloneScratch,
) {
    let mut child_buf = Vec::new();
    collect_kind_children(
        module,
        module.nodes.as_slice()[nid.index()].kind,
        &mut child_buf,
    );
    for c_src in child_buf {
        let c_dst = alloc_child_region(module, e, c_src, &mut scratch.vmap);
        scratch.rmap.insert(c_src, c_dst);
        clone_region_iterative(module, region_orders, e, c_src, c_dst, scratch);
    }
    emit_cloned_node(module, e, dst_r, nid, scratch);
}

fn alloc_child_region(
    module: &ZirModule,
    e: &mut VerifyEmitter,
    c_src: RegionId,
    vmap: &mut FxHashMap<ValueId, ValueId>,
) -> RegionId {
    let kind = module
        .regions
        .get(c_src)
        .map_or(RegionKind::GammaBranch, |r| r.kind);
    let orig_params = module
        .regions
        .get(c_src)
        .map_or(&[][..], |r| r.params.as_slice());
    let specs: Vec<ParamSpec> = orig_params
        .iter()
        .map(|&pv| ParamSpec::new(module.edge_fact(pv).cloned().unwrap_or_default()))
        .collect();
    let (c_dst, new_ps) = e.create_region(kind, &specs);
    for (&op, &np) in orig_params.iter().zip(new_ps.iter()) {
        vmap.insert(op, np);
    }
    c_dst
}

fn emit_cloned_node(
    module: &ZirModule,
    e: &mut VerifyEmitter,
    dst_r: RegionId,
    nid: NodeId,
    scratch: &mut VerifyCloneScratch,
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
    let (new_nid, new_outs) = match node.kind {
        NodeKind::Const(cid) => {
            let cv = module.consts.get(cid).cloned().unwrap_or(ConstVal::Unit);
            let (nn, v) = e.emit_const(dst_r, cv, out_facts[0].clone(), sp);
            (nn, vec![v])
        }
        NodeKind::Prim(op) => {
            let (nn, v) = e.emit_prim(dst_r, op, &ins, out_facts[0].clone(), sp);
            (nn, vec![v])
        }
        NodeKind::LoadParam { index } => {
            let (nn, v) = e.emit_load_param(dst_r, index, out_facts[0].clone(), sp);
            (nn, vec![v])
        }
        NodeKind::Return => (e.emit_return(dst_r, &ins, sp), Vec::new()),
        NodeKind::Apply { target } => e.emit_apply(dst_r, target, &ins, &out_facts, sp),
        NodeKind::PortCall { port, op } => e.emit_port_call(dst_r, port, op, &ins, &out_facts, sp),
        _ => emit_cloned_compound(module, e, dst_r, node.kind, &ins, &out_facts, sp, scratch),
    };
    scratch.nmap.insert(nid, new_nid);
    for (&oo, &no) in orig_outs.iter().zip(new_outs.iter()) {
        scratch.vmap.insert(oo, no);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "clones compound RVSDG nodes (Lambda/Gamma/Theta/ElseHandle) using remapped child regions"
)]
fn emit_cloned_compound(
    module: &ZirModule,
    e: &mut VerifyEmitter,
    dst_r: RegionId,
    kind: NodeKind,
    ins: &[ValueId],
    out_facts: &[EdgeFact],
    sp: Span,
    scratch: &VerifyCloneScratch,
) -> (NodeId, Vec<ValueId>) {
    match kind {
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let nb = scratch.rmap.get(&body).copied().unwrap_or(RegionId(0));
            let (nn, v) = e.emit_lambda(
                dst_r,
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

/// Finalizes a single-function patch: remaps live metadata inside `old_body`,
/// rewrites `AliasClass::Region`, and downgrades multi-use `AliasClass::Unique`
/// values in strictly `O(|old_func| + |patch|)` time.
pub(crate) fn finalize_func_patch(
    orig: &ZirModule,
    old_body: RegionId,
    mut e: VerifyEmitter,
    scratch: &VerifyCloneScratch,
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
    dropped_remaps: &[NodeId],
) -> Result<ZirModule, ZirError> {
    attach_func_metadata_many(
        orig,
        old_body,
        &mut e,
        scratch,
        remap_index,
        keypath_index,
        dropped_remaps,
    );
    let mut out = finish_remapped_aliases(e, scratch)?;
    for bad_val in find_multi_use_unique_values(&out) {
        if let Some(ef) = out.edge_facts.get_mut(bad_val.index()) {
            ef.alias = AliasClass::Shared;
        }
    }
    Ok(out)
}

pub(crate) fn attach_func_metadata(
    orig: &ZirModule,
    old_body: RegionId,
    e: &mut VerifyEmitter,
    scratch: &VerifyCloneScratch,
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
    dropped_remap: Option<NodeId>,
) {
    attach_func_metadata_many(
        orig,
        old_body,
        e,
        scratch,
        remap_index,
        keypath_index,
        dropped_remap.as_slice(),
    );
}

fn attach_func_metadata_many(
    orig: &ZirModule,
    old_body: RegionId,
    e: &mut VerifyEmitter,
    scratch: &VerifyCloneScratch,
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
    dropped_remaps: &[NodeId],
) {
    let dropped_set: FxHashSet<NodeId> = dropped_remaps.iter().copied().collect();
    let mut stack = vec![old_body];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        let reg = &orig.regions.as_slice()[rid.index()];
        for &pv in &reg.params {
            if let Some(kp_idx) = keypath_index.get(pv.index()).copied().flatten()
                && let Some(remapped) = remap_keypath(&orig.keypaths[kp_idx], &scratch.vmap)
            {
                e.attach_keypath(remapped);
            }
        }
        for &nid in &reg.nodes {
            if !dropped_set.contains(&nid)
                && let Some(r_idx) = remap_index.get(nid.index()).copied().flatten()
                && let Some(&new_nid) = scratch.nmap.get(&nid)
            {
                let mut cloned = orig.remaps[r_idx].clone();
                cloned.node = new_nid;
                e.attach_remap(cloned);
            }
            for &ov in orig.node_outputs(nid).unwrap_or(&[]) {
                if let Some(kp_idx) = keypath_index.get(ov.index()).copied().flatten()
                    && let Some(remapped) = remap_keypath(&orig.keypaths[kp_idx], &scratch.vmap)
                {
                    e.attach_keypath(remapped);
                }
            }
            child_buf.clear();
            collect_kind_children(
                orig,
                orig.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            stack.extend_from_slice(&child_buf);
        }
    }
}

pub(crate) fn finish_remapped_aliases(
    e: VerifyEmitter,
    scratch: &VerifyCloneScratch,
) -> Result<ZirModule, ZirError> {
    let mut out = e.finish()?;
    for ef in &mut out.edge_facts {
        if let AliasClass::Region(old_rid) = ef.alias {
            ef.alias = scratch
                .rmap
                .get(&old_rid)
                .copied()
                .map_or(AliasClass::Shared, AliasClass::Region);
        }
    }
    Ok(out)
}

fn remap_keypath(kp: &ValueKeyPath, vmap: &FxHashMap<ValueId, ValueId>) -> Option<ValueKeyPath> {
    let new_value = vmap.get(&kp.value).copied()?;
    let new_source = match kp.source {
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
        value: new_value,
        source: new_source,
        transform: kp.transform.clone(),
        keypath: KeyPath::from_steps(steps),
        origin: kp.origin,
    })
}

/// Verifies a single rewritten function kept identical parameter and result types.
pub(crate) fn check_single_func_signature(
    before: &ZirModule,
    old_body: RegionId,
    patch: &ZirModule,
    fid: FuncId,
    step_index: usize,
) -> Result<(), RecFuseCheckError> {
    let br = &before.regions.as_slice()[old_body.index()];
    let ar = &patch.regions.as_slice()[patch.funcs.as_slice()[0].body.index()];
    let same_params = br.params.len() == ar.params.len()
        && br.params.iter().zip(ar.params.iter()).all(|(&bp, &ap)| {
            before.edge_fact(bp).map(|f| &f.ty) == patch.edge_fact(ap).map(|f| &f.ty)
        });
    let same_results = br.results.len() == ar.results.len()
        && br.results.iter().zip(ar.results.iter()).all(|(&bv, &av)| {
            before.edge_fact(bv).map(|f| &f.ty) == patch.edge_fact(av).map(|f| &f.ty)
        });
    if !same_params || !same_results {
        return Err(RecFuseCheckError::SignatureMismatch {
            step_index,
            func: fid,
            reason: "function parameter or result signature changed",
        });
    }
    Ok(())
}

/// Verifies outer module signatures (`entry`, function count, `exported`, arities, types).
pub(crate) fn check_function_signatures(
    before: &ZirModule,
    after: &ZirModule,
    step_index: usize,
) -> Result<(), RecFuseCheckError> {
    if before.entry != after.entry || before.funcs.len() != after.funcs.len() {
        return Err(RecFuseCheckError::SignatureMismatch {
            step_index,
            func: before.entry.or(after.entry).unwrap_or(FuncId(0)),
            reason: "module entry or function count changed",
        });
    }
    for ((fid, bf), (_, af)) in before
        .funcs
        .iter_enumerated()
        .zip(after.funcs.iter_enumerated())
    {
        if bf.exported != af.exported {
            return Err(RecFuseCheckError::SignatureMismatch {
                step_index,
                func: fid,
                reason: "function exported flag changed",
            });
        }
        let (br, ar) = (
            &before.regions.as_slice()[bf.body.index()],
            &after.regions.as_slice()[af.body.index()],
        );
        let same_params = br.params.len() == ar.params.len()
            && br.params.iter().zip(ar.params.iter()).all(|(&bp, &ap)| {
                before.edge_fact(bp).map(|f| &f.ty) == after.edge_fact(ap).map(|f| &f.ty)
            });
        let same_results = br.results.len() == ar.results.len()
            && br.results.iter().zip(ar.results.iter()).all(|(&bv, &av)| {
                before.edge_fact(bv).map(|f| &f.ty) == after.edge_fact(av).map(|f| &f.ty)
            });
        if !same_params || !same_results {
            return Err(RecFuseCheckError::SignatureMismatch {
                step_index,
                func: fid,
                reason: "function parameter or result signature changed",
            });
        }
    }
    Ok(())
}
