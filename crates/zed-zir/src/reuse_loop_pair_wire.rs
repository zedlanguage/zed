//! Uniqueness edge wiring and enclosing `ReuseScope` classification helpers
//! for [`super::pair`].

use zed_ds::{DenseMap, DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};

use crate::facts::ZirType;
use crate::ir::{
    ApplyTarget, FuncId, NodeKind, PortOp, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
};
use crate::prim_meta::{
    prim_consumes_slot, prim_is_non_retaining_read, prim_produces_unique, value_may_be_atom,
};
use crate::rc_liveness::collect_child_regions;
use crate::rc_model::ModuleRcPlan;
use crate::rc_plan::OwnershipMode;
use crate::rc_reuse::ReuseLayout;

use super::ReuseScope;

pub(crate) fn mark_not_unique(v: ValueId, not_unique: &mut [bool], queue: &mut Vec<ValueId>) {
    if let Some(slot) = not_unique.get_mut(v.index())
        && !*slot
    {
        *slot = true;
        queue.push(v);
    }
}

fn add_fwd(src: ValueId, dst: ValueId, fwd_edges: &mut [Vec<ValueId>]) {
    if src != dst
        && let Some(slot) = fwd_edges.get_mut(src.index())
    {
        slot.push(dst);
    }
}

pub(crate) fn wire_uniqueness_edges(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    not_unique: &mut [bool],
    fwd_edges: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    let mut seen_stamp = vec![0u64; module.values.len()];
    let mut stamp = 0u64;
    for (_, reg) in module.regions.iter_enumerated() {
        mark_duplicate_values(&reg.results, &mut stamp, &mut seen_stamp, not_unique, queue);
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        let in_modes = rc_plan
            .node(nid)
            .map_or(&[][..], |n| n.input_modes.as_slice());
        mark_duplicate_values(ins, &mut stamp, &mut seen_stamp, not_unique, queue);
        wire_node_uniqueness(
            module,
            node.region,
            node.kind,
            ins,
            outs,
            in_modes,
            not_unique,
            fwd_edges,
            queue,
        );
    }
}

fn mark_duplicate_values(
    vals: &[ValueId],
    stamp: &mut u64,
    seen_stamp: &mut [u64],
    not_unique: &mut [bool],
    queue: &mut Vec<ValueId>,
) {
    *stamp += 1;
    let s = *stamp;
    for &v in vals {
        if let Some(slot) = seen_stamp.get_mut(v.index()) {
            if *slot == s {
                mark_not_unique(v, not_unique, queue);
            } else {
                *slot = s;
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "dispatches uniqueness propagation edges for a single RVSDG node"
)]
fn wire_node_uniqueness(
    module: &ZirModule,
    region: RegionId,
    kind: NodeKind,
    ins: &[ValueId],
    outs: &[ValueId],
    in_modes: &[OwnershipMode],
    not_unique: &mut [bool],
    fwd_edges: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    match kind {
        NodeKind::Const(_)
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
        | NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => mark_all_not_unique(outs, not_unique, queue),
        NodeKind::Prim(op) => {
            if !prim_produces_unique(op) {
                mark_all_not_unique(outs, not_unique, queue);
            }
            for (slot, &inp) in ins.iter().enumerate() {
                if !prim_consumes_slot(op, slot)
                    && !prim_slot_is_non_retaining_read(module, ins, op, slot)
                {
                    mark_not_unique(inp, not_unique, queue);
                }
            }
        }
        NodeKind::PortCall { op, .. } if !matches!(op, PortOp::Read | PortOp::Sync) => {
            mark_all_not_unique(outs, not_unique, queue);
        }
        NodeKind::Lambda { .. } | NodeKind::PortCall { .. } | NodeKind::Return => {}
        NodeKind::LoadParam { index } => {
            if let Some(&pv) = module
                .regions
                .get(region)
                .and_then(|r| r.params.get(index as usize))
                && let Some(&ov) = outs.first()
            {
                add_fwd(pv, ov, fwd_edges);
            }
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => wire_direct_call_unique(
            module, callee, ins, outs, in_modes, not_unique, fwd_edges, queue,
        ),
        NodeKind::Gamma { branches } => {
            wire_gamma_unique(
                module, branches, ins, outs, in_modes, not_unique, fwd_edges, queue,
            );
        }
        NodeKind::Theta { body } => {
            wire_theta_unique(
                module, body, ins, outs, in_modes, not_unique, fwd_edges, queue,
            );
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => wire_else_unique(
            module,
            body,
            arms,
            default_arm,
            ins,
            outs,
            in_modes,
            not_unique,
            fwd_edges,
            queue,
        ),
    }
}

fn prim_slot_is_non_retaining_read(
    module: &ZirModule,
    ins: &[ValueId],
    op: PrimOp,
    slot: usize,
) -> bool {
    if op == PrimOp::Add {
        return !ins.is_empty()
            && ins.iter().all(|&v| {
                !value_may_be_atom(module, v)
                    && matches!(
                        module.edge_fact(v).map(|f| &f.ty),
                        Some(ZirType::Int | ZirType::Rat | ZirType::F64 | ZirType::F32)
                    )
            });
    }
    prim_is_non_retaining_read(op, slot)
}

/// Marks every atom-admitting or `AtomPayload`-layout input of a non-retaining
/// read op as not unique (except atom-inspection ops): the runtime shims of the
/// other allowlisted ops return a user failure atom input itself, retained.
pub(crate) fn mark_atom_passthrough_reads(
    module: &ZirModule,
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    not_unique: &mut [bool],
    queue: &mut Vec<ValueId>,
) {
    for (nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::Prim(op) = node.kind else {
            continue;
        };
        if matches!(
            op,
            PrimOp::AtomTag | PrimOp::AtomIs(_) | PrimOp::IsAnyAtom | PrimOp::AtomPayload
        ) {
            continue;
        }
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        for (slot, &inp) in ins.iter().enumerate() {
            if prim_slot_is_non_retaining_read(module, ins, op, slot)
                && (layouts.get(inp).copied().flatten() == Some(ReuseLayout::AtomPayload)
                    || value_may_be_atom(module, inp))
            {
                mark_not_unique(inp, not_unique, queue);
            }
        }
    }
}

fn mark_all_not_unique(outs: &[ValueId], not_unique: &mut [bool], queue: &mut Vec<ValueId>) {
    for &ov in outs {
        mark_not_unique(ov, not_unique, queue);
    }
}

fn wire_region_inputs(
    ins: &[ValueId],
    params: &[ValueId],
    in_modes: &[OwnershipMode],
    not_unique: &mut [bool],
    fwd_edges: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    for (slot, (&arg, &pv)) in ins.iter().zip(params.iter()).enumerate() {
        if in_modes.get(slot).copied() == Some(OwnershipMode::Owned) {
            add_fwd(arg, pv, fwd_edges);
        } else {
            mark_not_unique(arg, not_unique, queue);
            mark_not_unique(pv, not_unique, queue);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "uniqueness edge wiring connects caller arguments, callee params, and return values"
)]
fn wire_direct_call_unique(
    module: &ZirModule,
    callee: FuncId,
    ins: &[ValueId],
    outs: &[ValueId],
    in_modes: &[OwnershipMode],
    not_unique: &mut [bool],
    fwd_edges: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    if let Some(reg) = module
        .funcs
        .get(callee)
        .and_then(|f| module.regions.get(f.body))
    {
        wire_region_inputs(ins, &reg.params, in_modes, not_unique, fwd_edges, queue);
        for (&rv, &ov) in reg.results.iter().zip(outs.iter()) {
            add_fwd(rv, ov, fwd_edges);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "uniqueness edge wiring connects Gamma forwarded inputs and branch outputs"
)]
fn wire_gamma_unique(
    module: &ZirModule,
    branches: crate::ir::IdSpan,
    ins: &[ValueId],
    outs: &[ValueId],
    in_modes: &[OwnershipMode],
    not_unique: &mut [bool],
    fwd_edges: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    let fwds = ins.get(1..).unwrap_or(&[]);
    let fwd_modes = in_modes.get(1..).unwrap_or(&[]);
    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
        if let Some(reg) = module.regions.get(br) {
            wire_region_inputs(fwds, &reg.params, fwd_modes, not_unique, fwd_edges, queue);
            for (&rv, &ov) in reg.results.iter().zip(outs.iter()) {
                add_fwd(rv, ov, fwd_edges);
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "uniqueness edge wiring connects Theta init, loop-carried back-edges, and outputs"
)]
fn wire_theta_unique(
    module: &ZirModule,
    body: RegionId,
    ins: &[ValueId],
    outs: &[ValueId],
    in_modes: &[OwnershipMode],
    not_unique: &mut [bool],
    fwd_edges: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    if let Some(reg) = module.regions.get(body) {
        wire_region_inputs(ins, &reg.params, in_modes, not_unique, fwd_edges, queue);
        for (&next, &pv) in reg.results.iter().skip(1).zip(reg.params.iter()) {
            add_fwd(next, pv, fwd_edges);
        }
        for (&next, &ov) in reg.results.iter().skip(1).zip(outs.iter()) {
            add_fwd(next, ov, fwd_edges);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "uniqueness edge wiring connects ElseHandle body and arm regions"
)]
fn wire_else_unique(
    module: &ZirModule,
    body: RegionId,
    arms: crate::ir::IdSpan,
    default_arm: Option<RegionId>,
    ins: &[ValueId],
    outs: &[ValueId],
    in_modes: &[OwnershipMode],
    not_unique: &mut [bool],
    fwd_edges: &mut [Vec<ValueId>],
    queue: &mut Vec<ValueId>,
) {
    if let Some(breg) = module.regions.get(body) {
        wire_region_inputs(ins, &breg.params, in_modes, not_unique, fwd_edges, queue);
        for (&rv, &ov) in breg.results.iter().zip(outs.iter()) {
            add_fwd(rv, ov, fwd_edges);
        }
    }
    let arm_rids = module
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| a.handler)
        .chain(default_arm);
    for hrid in arm_rids {
        if let Some(hreg) = module.regions.get(hrid) {
            let hparams = hreg.params.get(1..).unwrap_or(&[]);
            wire_region_inputs(ins, hparams, in_modes, not_unique, fwd_edges, queue);
            for (&rv, &ov) in hreg.results.iter().zip(outs.iter()) {
                add_fwd(rv, ov, fwd_edges);
            }
        }
    }
}

/// Computes the enclosing [`ReuseScope`] for every [`RegionId`] in `O(V + E)`.
pub(crate) fn compute_region_scopes(module: &ZirModule) -> Vec<ReuseScope> {
    let f_len = module.funcs.len();
    let r_len = module.regions.len();
    let mut region_owner = vec![None; r_len];
    let mut stack: Vec<(RegionId, FuncId, bool)> = Vec::new();
    let mut child_buf = Vec::new();
    let mut in_theta = vec![false; r_len];

    for (fid, func) in module.funcs.iter_enumerated() {
        stack.push((func.body, fid, false));
    }
    while let Some((rid, fid, inside_theta)) = stack.pop() {
        if rid.index() >= r_len || region_owner[rid.index()].is_some() {
            continue;
        }
        region_owner[rid.index()] = Some(fid);
        let is_theta = inside_theta
            || module
                .regions
                .get(rid)
                .is_some_and(|r| r.kind == RegionKind::ThetaBody);
        in_theta[rid.index()] = is_theta;
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    child_buf.clear();
                    let _ = collect_child_regions(module, node.kind, &mut child_buf);
                    for &child in &child_buf {
                        stack.push((child, fid, is_theta));
                    }
                }
            }
        }
    }

    let mut gb = DiGraphBuilder::new();
    for _ in 0..f_len {
        let _ = gb.add_node();
    }
    for (_, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } = node.kind
            && let Some(caller) = region_owner.get(node.region.index()).copied().flatten()
            && callee.index() < f_len
        {
            gb.add_edge(DsNodeId(caller.0), DsNodeId(callee.0));
        }
    }
    let cg = gb.build();
    let sccs = tarjan_scc(&cg);
    let mut func_rec = vec![false; f_len];
    for comp in &sccs.components {
        let is_rec = comp.len() > 1 || comp.first().is_some_and(|&u| cg.successors(u).contains(&u));
        if is_rec {
            for &u in comp {
                func_rec[u.index()] = true;
            }
        }
    }

    let mut scopes = vec![ReuseScope::AcyclicRegion; r_len];
    for (idx, scope) in scopes.iter_mut().enumerate() {
        if in_theta[idx] {
            *scope = ReuseScope::ThetaLoop;
        } else if let Some(fid) = region_owner[idx]
            && func_rec[fid.index()]
        {
            *scope = ReuseScope::RecursiveFunc;
        }
    }
    scopes
}
