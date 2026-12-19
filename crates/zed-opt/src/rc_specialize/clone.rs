//! Detached `O(V + E)` RVSDG function-body cloner and direct call-site rewriter
//! for [`super`] (`UMP-2`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, EdgeFact, ElseArm, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind,
    Region, RegionId, ValueId, ValueOrigin, ZirModule,
};

use crate::inline_small_clone::alloc_value_pub;

fn sanitize_fact(fact: Option<&EdgeFact>) -> EdgeFact {
    let mut f = fact.cloned().unwrap_or_default();
    if matches!(f.alias, AliasClass::Region(_) | AliasClass::Unique) {
        f.alias = AliasClass::Unknown;
    }
    f
}

fn push_vals(module: &mut ZirModule, vals: &[ValueId]) -> IdSpan {
    let start = module.value_pool.len() as u32;
    let len = vals.len() as u32;
    module.value_pool.extend_from_slice(vals);
    IdSpan::new(start, len)
}

fn push_regs(module: &mut ZirModule, regs: &[RegionId]) -> IdSpan {
    let start = module.region_pool.len() as u32;
    let len = regs.len() as u32;
    module.region_pool.extend_from_slice(regs);
    IdSpan::new(start, len)
}

/// Returns `true` iff `root` contains a `ParBool`, `ParFork`, or `DagSchedule` node
/// carrying auxiliary module plan vectors that cannot be detached-cloned.
fn contains_parallel_plan_node(module: &ZirModule, root: RegionId) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            let kind = module.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
            if matches!(
                kind,
                NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. }
            ) {
                return true;
            }
            crate::inline_small_clone::push_child_regions(module, kind, &mut stack);
        }
    }
    false
}

fn clone_region_rec(
    module: &mut ZirModule,
    src_rid: RegionId,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> RegionId {
    let (kind, src_params, src_nodes, src_results) = module.regions.get(src_rid).map_or_else(
        || {
            (
                zed_zir::RegionKind::Function,
                Vec::new(),
                Vec::new(),
                Vec::new(),
            )
        },
        |r| (r.kind, r.params.clone(), r.nodes.clone(), r.results.clone()),
    );
    let dst_rid = module.regions.push(Region {
        kind,
        params: Vec::with_capacity(src_params.len()),
        nodes: Vec::with_capacity(src_nodes.len()),
        results: Vec::with_capacity(src_results.len()),
    });
    let mut dst_params = Vec::with_capacity(src_params.len());
    for (idx, &sp) in src_params.iter().enumerate() {
        let fact = sanitize_fact(module.edge_fact(sp));
        let name = module.values.get(sp).and_then(|d| d.name);
        let nv = alloc_value_pub(
            module,
            dst_rid,
            ValueOrigin::RegionParam {
                region: dst_rid,
                index: idx as u32,
            },
            name,
            fact,
        );
        vmap.insert(sp, nv);
        dst_params.push(nv);
    }
    let _ = module
        .regions
        .get_mut(dst_rid)
        .map(|r| r.params = dst_params);

    let mut dst_nodes = Vec::with_capacity(src_nodes.len());
    for src_nid in src_nodes {
        dst_nodes.push(clone_node_rec(module, src_nid, dst_rid, vmap));
    }
    let dst_results: Vec<ValueId> = src_results
        .iter()
        .map(|v| vmap.get(v).copied().unwrap_or(*v))
        .collect();
    let _ = module.regions.get_mut(dst_rid).map(|r| {
        r.nodes = dst_nodes;
        r.results = dst_results;
    });
    dst_rid
}

fn clone_node_rec(
    module: &mut ZirModule,
    src_nid: NodeId,
    dst_rid: RegionId,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> NodeId {
    let src_kind = module
        .nodes
        .get(src_nid)
        .map_or(NodeKind::Return, |n| n.kind);
    let span = module.node_span(src_nid).unwrap_or(Span::synthetic());
    let src_ins: Vec<ValueId> = module.node_inputs(src_nid).unwrap_or(&[]).to_vec();
    let src_outs: Vec<ValueId> = module.node_outputs(src_nid).unwrap_or(&[]).to_vec();
    let new_kind = clone_node_kind(module, src_kind, vmap);

    let mapped_ins: Vec<ValueId> = src_ins
        .iter()
        .map(|v| vmap.get(v).copied().unwrap_or(*v))
        .collect();
    let in_span = push_vals(module, &mapped_ins);
    let dst_nid = module.nodes.push(Node {
        region: dst_rid,
        kind: new_kind,
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);
    crate::closure_defunc::copy_node_remap_info(module, src_nid, dst_nid);

    let mut mapped_outs = Vec::with_capacity(src_outs.len());
    for (idx, &so) in src_outs.iter().enumerate() {
        let fact = sanitize_fact(module.edge_fact(so));
        let name = module.values.get(so).and_then(|d| d.name);
        let nv = alloc_value_pub(
            module,
            dst_rid,
            ValueOrigin::NodeOutput {
                node: dst_nid,
                index: idx as u32,
            },
            name,
            fact,
        );
        vmap.insert(so, nv);
        mapped_outs.push(nv);
    }
    let out_span = push_vals(module, &mapped_outs);
    let _ = module.nodes.get_mut(dst_nid).map(|n| n.outputs = out_span);
    dst_nid
}

fn clone_node_kind(
    module: &mut ZirModule,
    src_kind: NodeKind,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> NodeKind {
    match src_kind {
        NodeKind::Theta { body } => NodeKind::Theta {
            body: clone_region_rec(module, body, vmap),
        },
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => NodeKind::Lambda {
            body: clone_region_rec(module, body, vmap),
            param_count,
            result_count,
        },
        NodeKind::Gamma { branches } => {
            let brs: Vec<RegionId> = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let cloned: Vec<RegionId> = brs
                .into_iter()
                .map(|r| clone_region_rec(module, r, vmap))
                .collect();
            NodeKind::Gamma {
                branches: push_regs(module, &cloned),
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let new_body = clone_region_rec(module, body, vmap);
            let src_arms: Vec<ElseArm> = module.else_arms(arms).unwrap_or(&[]).to_vec();
            let mut new_arms = Vec::with_capacity(src_arms.len());
            for arm in src_arms {
                new_arms.push(ElseArm {
                    atom: arm.atom,
                    handler: clone_region_rec(module, arm.handler, vmap),
                });
            }
            let start = module.else_arm_pool.len() as u32;
            let len = new_arms.len() as u32;
            module.else_arm_pool.extend_from_slice(&new_arms);
            let new_def = default_arm.map(|dr| clone_region_rec(module, dr, vmap));
            NodeKind::ElseHandle {
                body: new_body,
                arms: IdSpan::new(start, len),
                default_arm: new_def,
            }
        }
        other => other,
    }
}

/// Deep-clones `base_func` into a new private (`exported: false`) [`FuncId`] inside `module`,
/// returning `None` if `base_func` contains parallel plan nodes.
pub(super) fn clone_function_private(
    module: &mut ZirModule,
    base_func: FuncId,
) -> Option<(FuncId, RegionId)> {
    let base_def = *module.funcs.get(base_func)?;
    if contains_parallel_plan_node(module, base_def.body) {
        return None;
    }
    let mut vmap = FastHashMap::default();
    let new_body = clone_region_rec(module, base_def.body, &mut vmap);
    let new_fid = module.funcs.push(FuncDef {
        name: base_def.name,
        body: new_body,
        exported: false,
        span: base_def.span,
    });
    Some((new_fid, new_body))
}

/// Rewrites every `ApplyTarget::Direct(base_func)` inside `spec_body`'s region tree to
/// `ApplyTarget::Direct(spec_func)`, returning the count of remapped self-recursive calls.
pub(super) fn remap_self_recursive_calls(
    module: &mut ZirModule,
    spec_body: RegionId,
    base_func: FuncId,
    spec_func: FuncId,
) -> usize {
    let mut stack = vec![spec_body];
    let mut remapped = 0usize;
    while let Some(rid) = stack.pop() {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            let kind = module.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
            if kind
                == (NodeKind::Apply {
                    target: ApplyTarget::Direct(base_func),
                })
            {
                let _ = module.nodes.get_mut(nid).map(|node| {
                    node.kind = NodeKind::Apply {
                        target: ApplyTarget::Direct(spec_func),
                    };
                    remapped += 1;
                });
            } else {
                crate::inline_small_clone::push_child_regions(module, kind, &mut stack);
            }
        }
    }
    remapped
}

/// Rewrites direct call sites in `call_sites` from `base_func` to `spec_func`.
pub(super) fn rewrite_call_sites(
    module: &mut ZirModule,
    call_sites: &[NodeId],
    base_func: FuncId,
    spec_func: FuncId,
) -> usize {
    let mut rewritten = 0usize;
    for &nid in call_sites {
        let _ = module.nodes.get_mut(nid).map(|node| {
            if node.kind
                == (NodeKind::Apply {
                    target: ApplyTarget::Direct(base_func),
                })
            {
                node.kind = NodeKind::Apply {
                    target: ApplyTarget::Direct(spec_func),
                };
                rewritten += 1;
            }
        });
    }
    rewritten
}
