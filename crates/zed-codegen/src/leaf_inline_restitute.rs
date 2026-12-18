//! `O(V + E)` pre-indexed `O(1)` restitution-preservation guard and substitution
//! helpers for pre-codegen leaf inlining (`crates/zed-codegen/src/leaf_inline.rs`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    AliasClass, ApplyTarget, EdgeFact, ElseArm, IdSpan, Node, NodeId, NodeKind, PrimOp, Region,
    RegionId, RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule, ZirType,
};

pub(super) fn resolve_subst(subst: &FastHashMap<ValueId, ValueId>, mut vid: ValueId) -> ValueId {
    let mut steps = 0usize;
    while let Some(&next) = subst.get(&vid) {
        if next == vid || steps >= 64 {
            break;
        }
        vid = next;
        steps += 1;
    }
    vid
}

pub(super) fn apply_subst_in_regions(
    zir: &mut ZirModule,
    regions: &[RegionId],
    subst: &FastHashMap<ValueId, ValueId>,
) {
    for &rid in regions {
        let nodes = zir
            .regions
            .get(rid)
            .map_or_else(Vec::new, |r| r.nodes.clone());
        for nid in nodes {
            if let Some(span) = zir.nodes.get(nid).map(|n| n.inputs)
                && let Some(range) = span.checked_range(zir.value_pool.len())
            {
                for slot in &mut zir.value_pool[range] {
                    *slot = resolve_subst(subst, *slot);
                }
            }
        }
        if let Some(reg) = zir.regions.get_mut(rid) {
            for res in &mut reg.results {
                *res = resolve_subst(subst, *res);
            }
        }
    }
}

fn unwrap_bool_not(module: &ZirModule, mut vid: ValueId) -> ValueId {
    for _ in 0..16 {
        let Some(ValueOrigin::NodeOutput { node, index: 0 }) =
            module.values.get(vid).map(|d| d.origin)
        else {
            break;
        };
        if module
            .nodes
            .get(node)
            .is_some_and(|n| n.kind == NodeKind::Prim(PrimOp::Not))
            && let Some(&inner) = module.node_inputs(node).and_then(|ins| ins.first())
        {
            vid = inner;
        } else {
            break;
        }
    }
    vid
}

fn extract_gamma_tag_guard_source(
    module: &ZirModule,
    gamma_region: RegionId,
    gamma_nid: NodeId,
    branches: IdSpan,
) -> Option<NodeId> {
    if module.gamma_branches(branches).map_or(0, <[RegionId]>::len) != 2 {
        return None;
    }
    let sel_vid = module.node_inputs(gamma_nid)?.first().copied()?;
    let test_vid = unwrap_bool_not(module, sel_vid);
    let ValueOrigin::NodeOutput {
        node: test_nid,
        index: 0,
    } = module.values.get(test_vid)?.origin
    else {
        return None;
    };
    let test_node = module.nodes.get(test_nid)?;
    if !matches!(
        test_node.kind,
        NodeKind::Prim(PrimOp::AtomIs(_) | PrimOp::IsAnyAtom)
    ) {
        return None;
    }
    let scrutinee = *module.node_inputs(test_nid)?.first()?;
    let scrut_def = module.values.get(scrutinee)?;
    let ValueOrigin::NodeOutput {
        node: source_node,
        index: 0,
    } = scrut_def.origin
    else {
        return None;
    };
    (scrut_def.region == gamma_region
        && module
            .nodes
            .get(source_node)
            .is_some_and(|n| n.region == gamma_region))
    .then_some(source_node)
}

/// Pre-indexes every Shape 2 (2-branch `Gamma` `AtomIs(_)` / `IsAnyAtom`
/// tag-guard) source node owned by `rid` in `O(|nodes|)` time.
pub(super) fn collect_region_gamma_guard_sources(
    module: &ZirModule,
    rid: RegionId,
    nodes: &[NodeId],
) -> FastHashSet<NodeId> {
    let mut out = FastHashSet::default();
    for &nid in nodes {
        if let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind)
            && let Some(src_nid) = extract_gamma_tag_guard_source(module, rid, nid, branches)
        {
            out.insert(src_nid);
        }
    }
    out
}

pub(super) fn is_shape1_else_body_root(
    module: &ZirModule,
    caller_rid: RegionId,
    call_nid: NodeId,
) -> bool {
    let Some(reg) = module.regions.get(caller_rid) else {
        return false;
    };
    if reg.kind != RegionKind::ElseBody || reg.results.len() != 1 {
        return false;
    }
    module.values.get(reg.results[0]).is_some_and(|def| {
        def.region == caller_rid
            && def.origin
                == ValueOrigin::NodeOutput {
                    node: call_nid,
                    index: 0,
                }
    })
}

pub(super) fn zir_type_may_carry_atom(ty: &ZirType) -> bool {
    match ty {
        ZirType::Atom(_) | ZirType::Unknown => true,
        ZirType::Union(arms) => {
            let mut stack: Vec<&ZirType> = arms.iter().collect();
            while let Some(cur) = stack.pop() {
                match cur {
                    ZirType::Atom(_) | ZirType::Unknown => return true,
                    ZirType::Union(nested) => stack.extend(nested.iter()),
                    _ => {}
                }
            }
            false
        }
        _ => false,
    }
}

pub(super) fn is_restitutable_passthrough_callee(
    module: &ZirModule,
    callee_body: RegionId,
) -> bool {
    let Some(callee_reg) = module.regions.get(callee_body) else {
        return false;
    };
    let [res0] = callee_reg.results.as_slice() else {
        return false;
    };
    let Some(def) = module.values.get(*res0) else {
        return false;
    };
    let ValueOrigin::NodeOutput {
        node: res_nid,
        index: 0,
    } = def.origin
    else {
        return false;
    };
    def.region == callee_body
        && module.nodes.get(res_nid).is_some_and(|n| {
            n.region == callee_body
                && matches!(
                    n.kind,
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(_),
                    } | NodeKind::Prim(PrimOp::ArraySet | PrimOp::ArrayPop)
                )
        })
}

pub(super) fn has_non_local_rc_arg(
    module: &ZirModule,
    caller_rid: RegionId,
    call_inputs: &[ValueId],
) -> bool {
    call_inputs.iter().copied().any(|arg| {
        module.edge_fact(arg).is_some_and(EdgeFact::needs_rc)
            && !module.values.get(arg).is_some_and(|def| {
                def.region == caller_rid && matches!(def.origin, ValueOrigin::NodeOutput { .. })
            })
    })
}

pub(super) fn breaks_call_restitution(
    module: &ZirModule,
    caller_rid: RegionId,
    call_nid: NodeId,
    callee_body: RegionId,
    call_inputs: &[ValueId],
    call_outputs: &[ValueId],
    gamma_guard_sources: &FastHashSet<NodeId>,
) -> bool {
    if !is_shape1_else_body_root(module, caller_rid, call_nid)
        && !gamma_guard_sources.contains(&call_nid)
    {
        return false;
    }
    if is_restitutable_passthrough_callee(module, callee_body) {
        return false;
    }
    let [out0] = call_outputs else {
        return false;
    };
    if !module
        .edge_fact(*out0)
        .is_some_and(|f| zir_type_may_carry_atom(&f.ty))
    {
        return false;
    }
    has_non_local_rc_arg(module, caller_rid, call_inputs)
}

pub(super) fn breaks_call_restitution_with_subst(
    module: &ZirModule,
    caller_rid: RegionId,
    call_nid: NodeId,
    callee_body: RegionId,
    gamma_guard_sources: &FastHashSet<NodeId>,
    subst: &FastHashMap<ValueId, ValueId>,
) -> bool {
    if !is_shape1_else_body_root(module, caller_rid, call_nid)
        && !gamma_guard_sources.contains(&call_nid)
    {
        return false;
    }
    let call_inputs: Vec<ValueId> = module
        .node_inputs(call_nid)
        .unwrap_or(&[])
        .iter()
        .map(|&v| resolve_subst(subst, v))
        .collect();
    let call_outputs = module.node_outputs(call_nid).unwrap_or(&[]);
    breaks_call_restitution(
        module,
        caller_rid,
        call_nid,
        callee_body,
        &call_inputs,
        call_outputs,
        gamma_guard_sources,
    )
}

pub(super) fn empty_region(kind: RegionKind) -> Region {
    Region {
        kind,
        params: vec![],
        nodes: vec![],
        results: vec![],
    }
}

fn clone_region(
    zir: &mut ZirModule,
    old_rid: RegionId,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> RegionId {
    let old = zir
        .regions
        .get(old_rid)
        .cloned()
        .unwrap_or_else(|| empty_region(RegionKind::GammaBranch));
    let new_rid = zir.regions.push(empty_region(old.kind));
    let new_params = old
        .params
        .into_iter()
        .enumerate()
        .map(|(i, p)| {
            let orig = ValueOrigin::RegionParam {
                region: new_rid,
                index: i as u32,
            };
            clone_val(zir, vmap, p, new_rid, orig)
        })
        .collect();
    let new_nodes = old
        .nodes
        .into_iter()
        .map(|n| clone_node_into(zir, n, new_rid, vmap))
        .collect();
    let new_res = old
        .results
        .into_iter()
        .map(|v| vmap.get(&v).copied().unwrap_or(v))
        .collect();
    if let Some(r) = zir.regions.get_mut(new_rid) {
        (r.params, r.nodes, r.results) = (new_params, new_nodes, new_res);
    }
    new_rid
}

fn clone_node_kind(
    zir: &mut ZirModule,
    kind: NodeKind,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> NodeKind {
    match kind {
        NodeKind::Gamma { branches } => {
            let old = zir.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let new_brs: Vec<RegionId> = old
                .into_iter()
                .map(|b| clone_region(zir, b, vmap))
                .collect();
            let (s, l) = (zir.region_pool.len() as u32, new_brs.len() as u32);
            zir.region_pool.extend(new_brs);
            NodeKind::Gamma {
                branches: IdSpan::new(s, l),
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let new_body = clone_region(zir, body, vmap);
            let old = zir.else_arms(arms).unwrap_or(&[]).to_vec();
            let new_arms: Vec<ElseArm> = old
                .into_iter()
                .map(|a| ElseArm {
                    atom: a.atom,
                    handler: clone_region(zir, a.handler, vmap),
                })
                .collect();
            let new_def = default_arm.map(|d| clone_region(zir, d, vmap));
            let (s, l) = (zir.else_arm_pool.len() as u32, new_arms.len() as u32);
            zir.else_arm_pool.extend(new_arms);
            NodeKind::ElseHandle {
                body: new_body,
                arms: IdSpan::new(s, l),
                default_arm: new_def,
            }
        }
        other => other,
    }
}

pub(super) fn clone_node_into(
    zir: &mut ZirModule,
    old_nid: NodeId,
    target_rid: RegionId,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> NodeId {
    let old_kind = zir
        .nodes
        .get(old_nid)
        .map_or(NodeKind::Prim(PrimOp::Not), |n| n.kind);
    let old_span = zir
        .node_spans
        .get(old_nid.index())
        .copied()
        .unwrap_or_else(zed_span::Span::synthetic);
    let ins = zir.node_inputs(old_nid).unwrap_or(&[]).to_vec();
    let outs = zir.node_outputs(old_nid).unwrap_or(&[]).to_vec();
    let new_kind = clone_node_kind(zir, old_kind, vmap);
    let (is, il) = (zir.value_pool.len() as u32, ins.len() as u32);
    zir.value_pool
        .extend(ins.into_iter().map(|v| vmap.get(&v).copied().unwrap_or(v)));
    let nid = zir.nodes.push(Node {
        region: target_rid,
        kind: new_kind,
        inputs: IdSpan::new(is, il),
        outputs: IdSpan::EMPTY,
    });
    zir.node_spans.push(old_span);
    let (os, ol) = (zir.value_pool.len() as u32, outs.len() as u32);
    for (i, ov) in outs.into_iter().enumerate() {
        let orig = ValueOrigin::NodeOutput {
            node: nid,
            index: i as u32,
        };
        let nv = clone_val(zir, vmap, ov, target_rid, orig);
        zir.value_pool.push(nv);
    }
    if let Some(n) = zir.nodes.get_mut(nid) {
        n.outputs = IdSpan::new(os, ol);
    }
    nid
}

fn clone_val(
    zir: &mut ZirModule,
    vmap: &mut FastHashMap<ValueId, ValueId>,
    old: ValueId,
    region: RegionId,
    origin: ValueOrigin,
) -> ValueId {
    let name = zir.values.get(old).and_then(|d| d.name);
    let mut fact = zir.edge_facts.get(old.index()).cloned().unwrap_or_default();
    fact.alias = AliasClass::Unknown;
    let nv = zir.values.push(ValueDef {
        region,
        origin,
        name,
    });
    zir.edge_facts.push(fact);
    vmap.insert(old, nv);
    nv
}

#[cfg(test)]
#[path = "leaf_inline_restitute_tests.rs"]
mod tests;
