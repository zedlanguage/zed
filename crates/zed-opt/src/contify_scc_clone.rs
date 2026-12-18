//! Iterative `O(V + E)` RVSDG region/node cloning and sentinel/fact helpers for
//! Mutual Tail-Call SCC Contification (`Wave O2-A`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncDef, FuncId, IntInterval,
    ModuleBuilder, Node, NodeId, NodeKind, ParamSpec, Region, RegionId, ValueId, ValueRepr,
    ZirError, ZirModule, ZirType,
};

pub(crate) fn get_region(module: &ZirModule, rid: RegionId) -> Result<&Region, ZirError> {
    module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
        region: rid,
        count: module.regions.len(),
    })
}

pub(crate) fn get_func(module: &ZirModule, fid: FuncId) -> Result<&FuncDef, ZirError> {
    module.funcs.get(fid).ok_or(ZirError::FuncOutOfBounds {
        func: fid,
        count: module.funcs.len(),
    })
}

pub(crate) fn get_node(module: &ZirModule, nid: NodeId) -> Result<&Node, ZirError> {
    module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
        node: nid,
        count: module.nodes.len(),
    })
}

pub(crate) fn clone_region_normal(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    root_src: RegionId,
    root_dst: RegionId,
    vmap: &mut DenseMap<ValueId, ValueId>,
) -> Result<(), ZirError> {
    let mut stack: Vec<(RegionId, RegionId, usize)> = vec![(root_src, root_dst, 0)];
    let mut rmap: DenseMap<RegionId, RegionId> = DenseMap::with_capacity(module.regions.len());
    rmap.insert(root_src, root_dst);

    while let Some((src_r, dst_r, cursor)) = stack.last_mut() {
        let (src_r, dst_r) = (*src_r, *dst_r);
        let nodes = &get_region(module, src_r)?.nodes;
        if *cursor < nodes.len() {
            let nid = nodes[*cursor];
            let children = direct_child_regions(module, get_node(module, nid)?.kind);
            if let Some(child_src) = children.into_iter().find(|&c| rmap.get(c).is_none()) {
                let c_reg = get_region(module, child_src)?;
                let specs = region_param_specs(module, &c_reg.params);
                let (child_dst, new_ps) = b.create_region(c_reg.kind, &specs)?;
                bind_slice(vmap, &c_reg.params, &new_ps);
                rmap.insert(child_src, child_dst);
                stack.push((child_src, child_dst, 0));
                continue;
            }
            emit_cloned_node_with_rmap(module, b, dst_r, nid, vmap, &rmap)?;
            *cursor += 1;
        } else {
            stack.pop();
            let res: Vec<ValueId> = get_region(module, src_r)?
                .results
                .iter()
                .map(|&rv| vmap.get(rv).copied().unwrap_or(rv))
                .collect();
            b.set_region_results(dst_r, &res)?;
        }
    }
    Ok(())
}

pub(crate) fn clone_node_normal(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    dst_r: RegionId,
    nid: NodeId,
    vmap: &mut DenseMap<ValueId, ValueId>,
) -> Result<(), ZirError> {
    let children = direct_child_regions(module, get_node(module, nid)?.kind);
    let mut rmap: DenseMap<RegionId, RegionId> = DenseMap::with_capacity(children.len());
    for child_src in children {
        let c_reg = get_region(module, child_src)?;
        let specs = region_param_specs(module, &c_reg.params);
        let (child_dst, new_ps) = b.create_region(c_reg.kind, &specs)?;
        bind_slice(vmap, &c_reg.params, &new_ps);
        rmap.insert(child_src, child_dst);
        clone_region_normal(module, b, child_src, child_dst, vmap)?;
    }
    emit_cloned_node_with_rmap(module, b, dst_r, nid, vmap, &rmap)
}

fn emit_cloned_node_with_rmap(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    dst_r: RegionId,
    nid: NodeId,
    vmap: &mut DenseMap<ValueId, ValueId>,
    rmap: &DenseMap<RegionId, RegionId>,
) -> Result<(), ZirError> {
    let node = get_node(module, nid)?;
    let sp = module.node_span(nid).unwrap_or_else(Span::synthetic);
    let ins = map_inputs(module, nid, vmap);
    let orig_outs = module.node_outputs(nid).unwrap_or(&[]);
    let out_facts: Vec<EdgeFact> = orig_outs
        .iter()
        .map(|&ov| sanitize_fact(module.edge_fact(ov)))
        .collect();

    let new_outs = match node.kind {
        NodeKind::Const(cid) => {
            let cv = module.const_val(cid).cloned().unwrap_or(ConstVal::Unit);
            vec![b.emit_const(dst_r, cv, out_facts[0].clone(), sp)?.1]
        }
        NodeKind::Prim(op) => {
            b.emit_node(dst_r, NodeKind::Prim(op), &ins, &out_facts, sp)?
                .1
        }
        NodeKind::Apply { target } => b.emit_apply(dst_r, target, &ins, &out_facts, sp)?.1,
        NodeKind::LoadParam { index } => {
            vec![b.emit_load_param(dst_r, index, out_facts[0].clone(), sp)?.1]
        }
        NodeKind::Return => {
            b.emit_return(dst_r, &ins, sp)?;
            Vec::new()
        }
        other => emit_cloned_region_node(
            module,
            b,
            dst_r,
            other,
            &CloneNodeInputs {
                ins: &ins,
                out_facts: &out_facts,
                sp,
                rmap,
            },
        )?,
    };

    bind_slice(vmap, orig_outs, &new_outs);
    Ok(())
}

struct CloneNodeInputs<'a> {
    ins: &'a [ValueId],
    out_facts: &'a [EdgeFact],
    sp: Span,
    rmap: &'a DenseMap<RegionId, RegionId>,
}

fn emit_cloned_region_node(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    dst_r: RegionId,
    kind: NodeKind,
    ctx: &CloneNodeInputs<'_>,
) -> Result<Vec<ValueId>, ZirError> {
    let rmap = ctx.rmap;
    match kind {
        NodeKind::Gamma { branches } => {
            let brs: Vec<RegionId> = module
                .gamma_branches(branches)
                .unwrap_or(&[])
                .iter()
                .map(|&r| rmap.get(r).copied().unwrap_or(r))
                .collect();
            Ok(b.emit_gamma(
                dst_r,
                ctx.ins[0],
                &ctx.ins[1..],
                &brs,
                ctx.out_facts,
                ctx.sp,
            )?
            .1)
        }
        NodeKind::Theta { body } => {
            let nb = rmap.get(body).copied().unwrap_or(body);
            Ok(b.emit_theta(dst_r, nb, ctx.ins, ctx.out_facts, ctx.sp)?.1)
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let nb = rmap.get(body).copied().unwrap_or(body);
            let v = b
                .emit_lambda(
                    dst_r,
                    nb,
                    param_count,
                    result_count,
                    ctx.ins,
                    ctx.out_facts[0].clone(),
                    ctx.sp,
                )?
                .1;
            Ok(vec![v])
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let nb = rmap.get(body).copied().unwrap_or(body);
            let new_arms = remap_else_arms(module.else_arms(arms).unwrap_or(&[]), rmap);
            let new_def = default_arm.map(|d| rmap.get(d).copied().unwrap_or(d));
            Ok(b.emit_else_handle(
                dst_r,
                nb,
                &new_arms,
                new_def,
                ctx.ins,
                ctx.out_facts,
                ctx.sp,
            )?
            .1)
        }
        NodeKind::PortCall { port, op } => Ok(b
            .emit_port_call(dst_r, port, op, ctx.ins, ctx.out_facts, ctx.sp)?
            .1),
        other => Ok(b.emit_node(dst_r, other, ctx.ins, ctx.out_facts, ctx.sp)?.1),
    }
}

fn remap_else_arms(arms: &[ElseArm], rmap: &DenseMap<RegionId, RegionId>) -> Vec<ElseArm> {
    arms.iter()
        .map(|a| ElseArm {
            atom: a.atom,
            handler: rmap.get(a.handler).copied().unwrap_or(a.handler),
        })
        .collect()
}

pub(crate) fn direct_child_regions(module: &ZirModule, kind: NodeKind) -> Vec<RegionId> {
    let mut out = Vec::new();
    match kind {
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[])),
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => out.push(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            if let Some(d) = default_arm {
                out.push(d);
            }
        }
        _ => {}
    }
    out
}

pub(crate) fn region_param_specs(module: &ZirModule, params: &[ValueId]) -> Vec<ParamSpec> {
    params
        .iter()
        .map(|&pv| ParamSpec {
            name: module.values.get(pv).and_then(|d| d.name),
            fact: sanitize_fact(module.edge_fact(pv)),
        })
        .collect()
}

pub(crate) fn sanitize_fact(fact: Option<&EdgeFact>) -> EdgeFact {
    let mut f = fact.cloned().unwrap_or_default();
    if matches!(f.alias, AliasClass::Region(_)) {
        f.alias = AliasClass::Unknown;
    }
    f
}

pub(crate) fn state_tag_fact(member_count: usize) -> EdgeFact {
    if member_count == 2 {
        EdgeFact::typed(ZirType::Bool)
    } else {
        let hi = i64::try_from(member_count.saturating_sub(1)).unwrap_or(i64::MAX);
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            IntInterval::closed(Int::from(0), Int::from(hi)),
        ))
    }
}

pub(crate) fn emit_state_const(
    b: &mut ModuleBuilder,
    rid: RegionId,
    member_count: usize,
    state_idx: usize,
    span: Span,
) -> Result<ValueId, ZirError> {
    let (cv, fact) = if member_count == 2 {
        (
            ConstVal::Bool(state_idx != 0),
            EdgeFact::typed(ZirType::Bool),
        )
    } else {
        let k = i64::try_from(state_idx).unwrap_or(0);
        let iv = IntInterval::closed(Int::from(k), Int::from(k));
        (
            ConstVal::Int(Int::from(k)),
            EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv)),
        )
    };
    Ok(b.emit_const(rid, cv, fact, span)?.1)
}

pub(crate) fn widened_exit_facts(res_facts: &[EdgeFact]) -> Vec<EdgeFact> {
    res_facts
        .iter()
        .map(|f| {
            if f.value_repr() == ValueRepr::UnboxedScalar {
                crate::contify_scc_slots::clean_slot_fact(Some(f))
            } else {
                EdgeFact::typed(ZirType::Union(vec![f.ty.clone(), ZirType::Unit]))
            }
        })
        .collect()
}

/// Builds widened `Theta` exit-carrier facts for all non-`State` results.
pub(crate) fn non_state_exit_facts(
    res_facts: &[EdgeFact],
    state_slots: &[Option<usize>],
) -> Vec<EdgeFact> {
    let filtered: Vec<EdgeFact> = res_facts
        .iter()
        .enumerate()
        .filter(|(i, _)| state_slots.get(*i).copied().flatten().is_none())
        .map(|(_, f)| f.clone())
        .collect();
    widened_exit_facts(&filtered)
}

/// Reassembles final function results from `Theta` outputs, taking linear
/// `State(_)` results from their shared parameter slot and all other results
/// from the dedicated exit-carrier slice.
pub(crate) fn assemble_theta_results(
    theta_outs: &[ValueId],
    slot_offset: usize,
    exit_offset: usize,
    state_slots: &[Option<usize>],
) -> Vec<ValueId> {
    let mut out = Vec::with_capacity(state_slots.len());
    let mut exit_cursor = exit_offset;
    for &slot_opt in state_slots {
        if let Some(s_idx) = slot_opt {
            out.push(theta_outs[slot_offset + s_idx]);
        } else {
            out.push(theta_outs[exit_cursor]);
            exit_cursor += 1;
        }
    }
    out
}

pub(crate) fn emit_sentinel(
    b: &mut ModuleBuilder,
    rid: RegionId,
    fact: &EdgeFact,
    span: Span,
) -> Result<ValueId, ZirError> {
    let (cv, cf) = match &fact.ty {
        ZirType::Unit => (ConstVal::Unit, EdgeFact::typed(ZirType::Unit)),
        ZirType::Bool => (ConstVal::Bool(false), EdgeFact::typed(ZirType::Bool)),
        ZirType::Atom(Some(sym)) => (
            ConstVal::Atom(*sym),
            EdgeFact::typed(ZirType::Atom(Some(*sym))),
        ),
        ZirType::Int => {
            if fact.value_repr() == ValueRepr::UnboxedScalar {
                let k = fact
                    .domain
                    .as_ref()
                    .and_then(|d| d.interval.as_ref())
                    .and_then(|iv| iv.lo.as_ref()?.to_i64())
                    .unwrap_or(0);
                let iv = IntInterval::closed(Int::from(k), Int::from(k));
                (
                    ConstVal::Int(Int::from(k)),
                    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv)),
                )
            } else {
                (ConstVal::Int(Int::from(0)), EdgeFact::typed(ZirType::Int))
            }
        }
        ZirType::F64 => (
            ConstVal::F64(CanonF64::new(0.0)),
            EdgeFact::typed(ZirType::F64),
        ),
        ZirType::F32 => (
            ConstVal::F32(CanonF32::new(0.0)),
            EdgeFact::typed(ZirType::F32),
        ),
        ZirType::State(_) => {
            return Err(ZirError::RegionOutOfBounds {
                region: rid,
                count: 0,
            });
        }
        _ => (ConstVal::Unit, EdgeFact::typed(ZirType::Unit)),
    };
    Ok(b.emit_const(rid, cv, cf, span)?.1)
}

pub(crate) fn map_inputs(
    module: &ZirModule,
    nid: NodeId,
    vmap: &DenseMap<ValueId, ValueId>,
) -> Vec<ValueId> {
    module
        .node_inputs(nid)
        .unwrap_or(&[])
        .iter()
        .map(|&iv| vmap.get(iv).copied().unwrap_or(iv))
        .collect()
}

pub(crate) fn bind_slice(vmap: &mut DenseMap<ValueId, ValueId>, src: &[ValueId], dst: &[ValueId]) {
    for (&s, &d) in src.iter().zip(dst.iter()) {
        vmap.insert(s, d);
    }
}

/// Returns `true` iff `branches` (iteratively traversing nested tail `Gamma`/`ElseHandle`s)
/// contains at least one tail-position `Apply(Direct(c))` targeting a member of `members`.
pub(crate) fn gamma_has_scc_tail(
    module: &ZirModule,
    branches: zed_zir::IdSpan,
    members: &[zed_zir::FuncId],
) -> bool {
    let mut stack: Vec<RegionId> = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
    while let Some(rid) = stack.pop() {
        let Some(tail_nid) = crate::contify_scc_analyze::find_strict_tail_node(module, rid) else {
            continue;
        };
        match module.nodes.get(tail_nid).map(|n| n.kind) {
            Some(NodeKind::Apply {
                target: zed_zir::ApplyTarget::Direct(callee),
            }) if members.contains(&callee) => return true,
            Some(NodeKind::Gamma { branches: inner }) => {
                stack.extend_from_slice(module.gamma_branches(inner).unwrap_or(&[]));
            }
            Some(NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            }) => {
                stack.push(body);
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    stack.push(arm.handler);
                }
                stack.extend(default_arm);
            }
            _ => {}
        }
    }
    false
}
