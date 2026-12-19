//! Region cloning and lambda-to-function specialization helpers for
//! [`crate::closure_defunc`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind, Region, RegionId,
    RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule, ZirType,
};

/// Appends all direct child regions owned by `kind` onto `out`.
pub(crate) fn push_child_regions(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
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

/// Allocates one fresh SSA value and parallel [`EdgeFact`] in `module`.
pub(crate) fn alloc_value(
    module: &mut ZirModule,
    region: RegionId,
    origin: ValueOrigin,
    name: Option<SymId>,
    fact: EdgeFact,
) -> ValueId {
    let vid = module.values.push(ValueDef {
        region,
        origin,
        name,
    });
    module.edge_facts.push(fact);
    vid
}

/// Appends `vals` onto `module.value_pool` and returns its [`IdSpan`].
pub(crate) fn push_value_pool(module: &mut ZirModule, vals: &[ValueId]) -> IdSpan {
    let start = module.value_pool.len() as u32;
    module.value_pool.extend_from_slice(vals);
    IdSpan::new(start, vals.len() as u32)
}

/// Appends `regions` onto `module.region_pool` and returns its [`IdSpan`].
pub(crate) fn push_region_pool(module: &mut ZirModule, regions: &[RegionId]) -> IdSpan {
    let start = module.region_pool.len() as u32;
    module.region_pool.extend_from_slice(regions);
    IdSpan::new(start, regions.len() as u32)
}

/// Emits a zero/default constant of `ty` into `region` for inactive tagged-switch capture slots.
pub(crate) fn emit_default_const(
    module: &mut ZirModule,
    region: RegionId,
    fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let cval = match &fact.ty {
        ZirType::Bool => ConstVal::Bool(false),
        ZirType::F64 => ConstVal::F64(CanonF64::new(0.0)),
        ZirType::F32 => ConstVal::F32(CanonF32::new(0.0)),
        ZirType::Unit => ConstVal::Unit,
        ZirType::Str => ConstVal::Str(String::new()),
        ZirType::Bytes => ConstVal::Bytes(Vec::new()),
        ZirType::Atom(Some(sym)) => ConstVal::Atom(*sym),
        _ => ConstVal::Int(Int::zero()),
    };
    emit_const_node(module, region, cval, fact.clone(), span)
}

/// Clones any [`zed_zir::NodeRemapInfo`] attached to `src_nid` onto `new_nid`
/// so cloned remap primitives retain valid metadata across optimizer passes.
pub(crate) fn copy_node_remap_info(module: &mut ZirModule, src_nid: NodeId, new_nid: NodeId) {
    if let Some(mut info) = module.remaps.iter().find(|r| r.node == src_nid).cloned() {
        info.node = new_nid;
        module.remaps.push(info);
    }
}

/// Emits an integer tag constant `ConstVal::Int(tag)` into `region`.
pub(crate) fn emit_int_const(
    module: &mut ZirModule,
    region: RegionId,
    val: i64,
    span: Span,
) -> ValueId {
    emit_const_node(
        module,
        region,
        ConstVal::Int(Int::from(val)),
        EdgeFact::typed(ZirType::Int),
        span,
    )
}

fn emit_const_node(
    module: &mut ZirModule,
    region: RegionId,
    cval: ConstVal,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    let cid = module.consts.push(cval);
    let nid = module.nodes.push(Node {
        region,
        kind: NodeKind::Const(cid),
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);
    let out_vid = alloc_value(
        module,
        region,
        ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        None,
        fact,
    );
    let out_span = push_value_pool(module, &[out_vid]);
    let _ = module.nodes.get_mut(nid).map(|n| n.outputs = out_span);
    let _ = module.regions.get_mut(region).map(|r| r.nodes.push(nid));
    out_vid
}

/// Specializes a `NodeKind::Lambda` into a private top-level [`FuncDef`] taking
/// `[call_params..., capture_params...]` directly as unboxed SSA parameters.
pub(crate) fn specialize_lambda_to_func(
    module: &mut ZirModule,
    owner_name: SymId,
    lambda_nid: NodeId,
) -> Option<FuncId> {
    let node = *module.nodes.get(lambda_nid)?;
    let NodeKind::Lambda { body, .. } = node.kind else {
        return None;
    };
    let span = module.node_span(lambda_nid).unwrap_or(Span::synthetic());
    let mut vmap = FastHashMap::default();
    let new_body = clone_region(module, body, Some(RegionKind::Function), &mut vmap);
    let fid = module.funcs.push(FuncDef {
        name: owner_name,
        body: new_body,
        exported: false,
        span,
    });
    Some(fid)
}

/// Deep-clones `src_rid` into a new region (optionally overriding its [`RegionKind`]).
pub(crate) fn clone_region(
    module: &mut ZirModule,
    src_rid: RegionId,
    kind_override: Option<RegionKind>,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> RegionId {
    let (kind, src_params, src_nodes, src_results) = module.regions.get(src_rid).map_or_else(
        || {
            (
                kind_override.unwrap_or(RegionKind::Function),
                Vec::new(),
                Vec::new(),
                Vec::new(),
            )
        },
        |src| {
            (
                kind_override.unwrap_or(src.kind),
                src.params.clone(),
                src.nodes.clone(),
                src.results.clone(),
            )
        },
    );

    let dst_rid = module.regions.push(Region {
        kind,
        params: Vec::with_capacity(src_params.len()),
        nodes: Vec::with_capacity(src_nodes.len()),
        results: Vec::with_capacity(src_results.len()),
    });

    for (idx, old_p) in src_params.iter().enumerate() {
        let fact = module.edge_fact(*old_p).cloned().unwrap_or_default();
        let name = module.values.get(*old_p).and_then(|d| d.name);
        let fresh = alloc_value(
            module,
            dst_rid,
            ValueOrigin::RegionParam {
                region: dst_rid,
                index: idx as u32,
            },
            name,
            fact,
        );
        if let Some(reg) = module.regions.get_mut(dst_rid) {
            reg.params.push(fresh);
        }
        vmap.insert(*old_p, fresh);
    }

    for src_nid in src_nodes {
        let cloned = clone_node(module, src_nid, dst_rid, vmap);
        if let Some(reg) = module.regions.get_mut(dst_rid) {
            reg.nodes.push(cloned);
        }
    }

    let mapped_results: Vec<ValueId> = src_results
        .into_iter()
        .map(|r| vmap.get(&r).copied().unwrap_or(r))
        .collect();
    if let Some(reg) = module.regions.get_mut(dst_rid) {
        reg.results = mapped_results;
    }
    dst_rid
}

fn clone_node(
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
    let src_in = module.node_inputs(src_nid).unwrap_or(&[]).to_vec();
    let src_out = module.node_outputs(src_nid).unwrap_or(&[]).to_vec();
    let new_kind = clone_node_kind(module, src_kind, vmap);

    let mapped_in: Vec<ValueId> = src_in
        .into_iter()
        .map(|v| vmap.get(&v).copied().unwrap_or(v))
        .collect();
    let in_span = push_value_pool(module, &mapped_in);
    let new_nid = module.nodes.push(Node {
        region: dst_rid,
        kind: new_kind,
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);
    copy_node_remap_info(module, src_nid, new_nid);
    if matches!(new_kind, NodeKind::ParFork { .. })
        && let Some(mut pf_plan) = module.par_fork_plan_for(src_nid).cloned()
    {
        pf_plan.node = new_nid;
        pf_plan.guard = pf_plan.guard.map(|g| vmap.get(&g).copied().unwrap_or(g));
        module.par_fork_plans.push(pf_plan);
    }
    if let NodeKind::DagSchedule {
        chunks,
        schedule_idx,
        ..
    } = new_kind
        && let Some(mut ds_plan) = module.dag_schedule_plan(schedule_idx).cloned()
    {
        let new_chunks = module.gamma_branches(chunks).unwrap_or(&[]).to_vec();
        ds_plan.node = new_nid;
        for (meta, &cr) in ds_plan.chunks.iter_mut().zip(&new_chunks) {
            meta.region = cr;
        }
        let new_idx = module.dag_schedules.len() as u32;
        module.dag_schedules.push(ds_plan);
        let _ = module.nodes.get_mut(new_nid).map(|n| {
            if let NodeKind::DagSchedule {
                schedule_idx: ref mut idx,
                ..
            } = n.kind
            {
                *idx = new_idx;
            }
        });
    }

    let mut fresh_outs = Vec::with_capacity(src_out.len());
    for (idx, old_out) in src_out.iter().enumerate() {
        let fact = module.edge_fact(*old_out).cloned().unwrap_or_default();
        let name = module.values.get(*old_out).and_then(|d| d.name);
        let fresh = alloc_value(
            module,
            dst_rid,
            ValueOrigin::NodeOutput {
                node: new_nid,
                index: idx as u32,
            },
            name,
            fact,
        );
        vmap.insert(*old_out, fresh);
        fresh_outs.push(fresh);
    }
    let out_span = push_value_pool(module, &fresh_outs);
    let _ = module.nodes.get_mut(new_nid).map(|n| n.outputs = out_span);
    new_nid
}

fn clone_node_kind(
    module: &mut ZirModule,
    kind: NodeKind,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> NodeKind {
    match kind {
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => NodeKind::Lambda {
            body: clone_region(module, body, None, vmap),
            param_count,
            result_count,
        },
        NodeKind::Theta { body } => NodeKind::Theta {
            body: clone_region(module, body, None, vmap),
        },
        NodeKind::Gamma { branches } => NodeKind::Gamma {
            branches: clone_region_slice(module, branches, vmap),
        },
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => NodeKind::ParBool {
            op,
            full_scan,
            branches: clone_region_slice(module, branches, vmap),
        },
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches: clone_region_slice(module, branches, vmap),
        },
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => NodeKind::DagSchedule {
            fork_mode,
            chunks: clone_region_slice(module, chunks, vmap),
            schedule_idx,
        },
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let new_body = clone_region(module, body, None, vmap);
            let old_arms = module.else_arms(arms).unwrap_or(&[]).to_vec();
            let new_arms: Vec<ElseArm> = old_arms
                .into_iter()
                .map(|arm| ElseArm {
                    atom: arm.atom,
                    handler: clone_region(module, arm.handler, None, vmap),
                })
                .collect();
            let arm_start = module.else_arm_pool.len() as u32;
            module.else_arm_pool.extend_from_slice(&new_arms);
            let new_arms_span = IdSpan::new(arm_start, new_arms.len() as u32);
            let new_def = default_arm.map(|def_r| clone_region(module, def_r, None, vmap));
            NodeKind::ElseHandle {
                body: new_body,
                arms: new_arms_span,
                default_arm: new_def,
            }
        }
        other => other,
    }
}

fn clone_region_slice(
    module: &mut ZirModule,
    span: IdSpan,
    vmap: &mut FastHashMap<ValueId, ValueId>,
) -> IdSpan {
    let old_brs = module.gamma_branches(span).unwrap_or(&[]).to_vec();
    let new_brs: Vec<RegionId> = old_brs
        .into_iter()
        .map(|br| clone_region(module, br, None, vmap))
        .collect();
    push_region_pool(module, &new_brs)
}
