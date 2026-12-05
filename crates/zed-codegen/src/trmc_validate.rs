//! Static `O(V + E)` structural validation of `PrimOp::BoxAllocZeroed` and
//! `PrimOp::WriteHoleSlot` at codegen entry (`R4-R3-U3`, `#![forbid(unsafe_code)]`).
//!
//! Rejects any uncertified `BoxAllocZeroed` / `WriteHoleSlot` outside a
//! single-pass Value-Hole TRMC `Theta` loop, and enforces monotonic cell-chain
//! acyclicity (every `WriteHoleSlot` targets a `Unit`-initialized `Theta`
//! carried hole-cell parameter and writes a child that does not depend on any
//! `Theta` carried hole-cell parameter), ruling out all `k`-cell RC cycles
//! (`k >= 1`) statically before Cranelift lowering.

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::CodegenError;

/// Statically validates that every `BoxAllocZeroed` and `WriteHoleSlot` node in
/// `zir` belongs to a structurally acyclic single-pass Value-Hole TRMC `Theta`
/// loop. Returns `Ok(())` in `O(N)` with zero allocations when neither op occurs.
pub(crate) fn validate_trmc_hole_ops(zir: &ZirModule) -> Result<(), CodegenError> {
    let has_hole_op = zir.nodes.iter_enumerated().any(|(_, n)| {
        matches!(
            n.kind,
            NodeKind::Prim(PrimOp::BoxAllocZeroed | PrimOp::WriteHoleSlot)
        )
    });
    if !has_hole_op {
        return Ok(());
    }
    for (_, func) in zir.funcs.iter_enumerated() {
        validate_func_hole_ops(zir, func.body)?;
    }
    Ok(())
}

fn validate_func_hole_ops(zir: &ZirModule, fbody: RegionId) -> Result<(), CodegenError> {
    if !region_has_hole_op(zir, fbody, None) {
        return Ok(());
    }
    let freg = crate::need(zir.regions.get(fbody), "missing function body region")?;
    let mut thetas =
        freg.nodes
            .iter()
            .copied()
            .filter_map(|nid| match zir.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Theta { body }) => Some((nid, body)),
                _ => None,
            });
    let Some((theta_nid, theta_body)) = thetas.next() else {
        return Err(bad(
            "BoxAllocZeroed/WriteHoleSlot outside single-pass TRMC Theta loop",
        ));
    };
    if thetas.next().is_some() {
        return Err(bad(
            "uncertified hole ops in function with multiple top-level Theta loops",
        ));
    }
    let ret_from_theta = freg.results.first().is_some_and(|&rv| {
        matches!(
            zir.values.get(rv).map(|v| v.origin),
            Some(ValueOrigin::NodeOutput { node, .. }) if node == theta_nid
        )
    });
    if !ret_from_theta {
        return Err(bad("TRMC function must return its single Theta output"));
    }
    if region_has_hole_op(zir, fbody, Some(theta_nid)) {
        return Err(bad(
            "BoxAllocZeroed/WriteHoleSlot outside certified TRMC Theta body",
        ));
    }
    validate_theta_trmc_body(zir, theta_nid, theta_body)
}

struct ThetaHoleFacts {
    hole_params: FastHashSet<u32>,
    from_theta_param: FastHashMap<ValueId, u32>,
    box_nodes: Vec<(NodeId, RegionId)>,
    write_nodes: Vec<NodeId>,
}

fn validate_theta_trmc_body(
    zir: &ZirModule,
    theta_nid: NodeId,
    theta_body: RegionId,
) -> Result<(), CodegenError> {
    let th_inputs = zir.node_inputs(theta_nid).unwrap_or(&[]);
    let tb_reg = crate::need(zir.regions.get(theta_body), "missing Theta body region")?;
    let mut facts = ThetaHoleFacts {
        hole_params: FastHashSet::default(),
        from_theta_param: FastHashMap::default(),
        box_nodes: Vec::new(),
        write_nodes: Vec::new(),
    };
    for (p, &init_v) in th_inputs.iter().enumerate() {
        if is_unit_const(zir, init_v) {
            facts.hole_params.insert(p as u32);
        }
    }
    if facts.hole_params.is_empty() {
        return Err(bad(
            "TRMC Theta lacks Unit-initialized carried hole parameter",
        ));
    }
    for (p, &pvid) in tb_reg.params.iter().enumerate() {
        facts.from_theta_param.insert(pvid, p as u32);
    }
    collect_theta_hole_facts(zir, theta_body, &mut facts)?;
    if facts.box_nodes.len() != 1 || facts.write_nodes.is_empty() {
        return Err(bad(
            "single-pass TRMC requires exactly one BoxAllocZeroed and at least one WriteHoleSlot",
        ));
    }
    let (box_nid, box_rid) = facts.box_nodes[0];
    let deps = compute_carried_cell_deps(zir, theta_body, tb_reg, &facts.hole_params, box_nid);
    let unit_slots = validate_box_alloc(zir, box_nid, box_rid, &deps)?;
    for w_nid in &facts.write_nodes {
        validate_write_hole(
            zir,
            *w_nid,
            &unit_slots,
            &facts.hole_params,
            &facts.from_theta_param,
            &deps,
        )?;
    }
    Ok(())
}

fn compute_carried_cell_deps(
    zir: &ZirModule,
    theta_body: RegionId,
    tb_reg: &zed_zir::Region,
    hole_params: &FastHashSet<u32>,
    box_nid: NodeId,
) -> FastHashSet<ValueId> {
    let mut can_hold = hole_params.clone();
    loop {
        let mut taint = FastHashSet::default();
        for &p in &can_hold {
            taint.extend(tb_reg.params.get(p as usize).copied());
        }
        taint.extend(zir.node_outputs(box_nid).unwrap_or(&[]).iter().copied());
        propagate_taint_in_theta(zir, theta_body, &mut taint);
        let prev = can_hold.len();
        for (p, &rv) in tb_reg.results.iter().skip(1).enumerate() {
            if taint.contains(&rv) {
                can_hold.insert(p as u32);
            }
        }
        if can_hold.len() == prev {
            break;
        }
    }
    let mut deps = FastHashSet::default();
    for &p in &can_hold {
        deps.extend(tb_reg.params.get(p as usize).copied());
    }
    propagate_taint_in_theta(zir, theta_body, &mut deps);
    deps
}

enum TaintWork {
    Step(RegionId, usize),
    FinishGamma(NodeId, zed_zir::IdSpan),
}

fn propagate_taint_in_theta(
    zir: &ZirModule,
    theta_body: RegionId,
    taint: &mut FastHashSet<ValueId>,
) {
    let mut stack = vec![TaintWork::Step(theta_body, 0)];
    while let Some(frame) = stack.pop() {
        match frame {
            TaintWork::FinishGamma(nid, branches) => {
                let outs = zir.node_outputs(nid).unwrap_or(&[]);
                for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                    let bres = zir.regions.get(br).map_or(&[][..], |r| &r.results);
                    for (&rv, &out) in bres.iter().zip(outs) {
                        if taint.contains(&rv) {
                            taint.insert(out);
                        }
                    }
                }
            }
            TaintWork::Step(rid, idx) => step_taint_region(zir, rid, idx, taint, &mut stack),
        }
    }
}

fn step_taint_region(
    zir: &ZirModule,
    rid: RegionId,
    idx: usize,
    taint: &mut FastHashSet<ValueId>,
    stack: &mut Vec<TaintWork>,
) {
    let (params, nodes) = zir
        .regions
        .get(rid)
        .map_or((&[][..], &[][..]), |r| (&r.params, &r.nodes));
    for (offset, (nid, node)) in nodes
        .iter()
        .enumerate()
        .skip(idx)
        .filter_map(|(o, &nid)| zir.nodes.get(nid).map(|n| (o, (nid, n))))
    {
        let ins = zir.node_inputs(nid).unwrap_or(&[]);
        let outs = zir.node_outputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::LoadParam { index } => {
                for (&pv, &out) in params
                    .get(index as usize)
                    .iter()
                    .copied()
                    .zip(outs.first().iter().copied())
                {
                    if taint.contains(&pv) {
                        taint.insert(out);
                    }
                }
            }
            NodeKind::Gamma { branches } => {
                stack.push(TaintWork::Step(rid, offset + 1));
                stack.push(TaintWork::FinishGamma(nid, branches));
                for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                    let bparams = zir.regions.get(br).map_or(&[][..], |r| &r.params);
                    for (&bp, &fwd) in bparams.iter().zip(ins.iter().skip(1)) {
                        if taint.contains(&fwd) {
                            taint.insert(bp);
                        }
                    }
                    stack.push(TaintWork::Step(br, 0));
                }
                break;
            }
            _ => {
                if ins.iter().any(|v| taint.contains(v)) {
                    taint.extend(outs.iter().copied());
                }
            }
        }
    }
}

fn collect_theta_hole_facts(
    zir: &ZirModule,
    theta_body: RegionId,
    facts: &mut ThetaHoleFacts,
) -> Result<(), CodegenError> {
    let mut work = vec![theta_body];
    while let Some(rid) = work.pop() {
        let (params, nodes) = zir
            .regions
            .get(rid)
            .map_or((&[][..], &[][..]), |r| (&r.params, &r.nodes));
        for (nid, node) in nodes
            .iter()
            .copied()
            .filter_map(|nid| zir.nodes.get(nid).map(|n| (nid, n)))
        {
            let ins = zir.node_inputs(nid).unwrap_or(&[]);
            let outs = zir.node_outputs(nid).unwrap_or(&[]);
            match node.kind {
                NodeKind::LoadParam { index } => {
                    for (&pv, &out) in params
                        .get(index as usize)
                        .iter()
                        .copied()
                        .zip(outs.first().iter().copied())
                    {
                        facts
                            .from_theta_param
                            .extend(facts.from_theta_param.get(&pv).copied().map(|tp| (out, tp)));
                    }
                }
                NodeKind::Prim(PrimOp::BoxAllocZeroed) => facts.box_nodes.push((nid, rid)),
                NodeKind::Prim(PrimOp::WriteHoleSlot) => facts.write_nodes.push(nid),
                NodeKind::Gamma { branches } => {
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        let bparams = zir.regions.get(br).map_or(&[][..], |r| &r.params);
                        for (&bp, &fwd) in bparams.iter().zip(ins.iter().skip(1)) {
                            facts.from_theta_param.extend(
                                facts.from_theta_param.get(&fwd).copied().map(|tp| (bp, tp)),
                            );
                        }
                        work.push(br);
                    }
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => {
                    if region_has_hole_op(zir, body, None) {
                        return Err(bad("nested Theta/Lambda cannot contain TRMC hole ops"));
                    }
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    let any_nested = region_has_hole_op(zir, body, None)
                        || zir
                            .else_arms(arms)
                            .unwrap_or(&[])
                            .iter()
                            .any(|a| region_has_hole_op(zir, a.handler, None))
                        || default_arm.is_some_and(|d| region_has_hole_op(zir, d, None));
                    if any_nested {
                        return Err(bad("ElseHandle cannot contain TRMC hole ops"));
                    }
                }
                _ => {}
            }
        }
    }
    Ok(())
}

fn validate_box_alloc(
    zir: &ZirModule,
    box_nid: NodeId,
    box_rid: RegionId,
    depends_on_carried_cell: &FastHashSet<ValueId>,
) -> Result<Vec<u64>, CodegenError> {
    let ins = zir.node_inputs(box_nid).unwrap_or(&[]);
    let (&desc_v, fields) = crate::need(ins.split_first(), "BoxAllocZeroed missing descriptor")?;
    let desc_ok = const_val_of(zir, desc_v).is_some_and(|cv| match cv {
        ConstVal::Int(n) => n.is_zero() || n.to_i64() == Some(1),
        ConstVal::Atom(_) => fields.len() == 1,
        _ => false,
    });
    if !desc_ok || fields.is_empty() {
        return Err(bad(
            "BoxAllocZeroed has invalid descriptor or empty field list",
        ));
    }
    if fields.iter().any(|fv| depends_on_carried_cell.contains(fv)) {
        return Err(bad(
            "BoxAllocZeroed non-hole field cannot reference a carried cell",
        ));
    }
    let unit_slots: Vec<u64> = fields
        .iter()
        .enumerate()
        .filter_map(|(i, &fv)| is_unit_const(zir, fv).then_some(i as u64))
        .collect();
    if unit_slots.is_empty() {
        return Err(bad("BoxAllocZeroed lacks a Unit-initialized hole slot"));
    }
    let has_oom_guard = zir.regions.get(box_rid).is_some_and(|r| {
        r.nodes.iter().any(|&nid| {
            matches!(
                zir.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Prim(PrimOp::IsAnyAtom))
            )
        })
    });
    if !has_oom_guard {
        return Err(bad("BoxAllocZeroed region lacks IsAnyAtom OOM guard"));
    }
    Ok(unit_slots)
}

fn validate_write_hole(
    zir: &ZirModule,
    w_nid: NodeId,
    unit_slots: &[u64],
    hole_params: &FastHashSet<u32>,
    from_theta_param: &FastHashMap<ValueId, u32>,
    depends_on_hole: &FastHashSet<ValueId>,
) -> Result<(), CodegenError> {
    let ins = zir.node_inputs(w_nid).unwrap_or(&[]);
    if ins.len() != 3 {
        return Err(bad("WriteHoleSlot requires 3 inputs"));
    }
    let (cell, idx_v, child) = (ins[0], ins[1], ins[2]);
    let idx_ok = const_val_of(zir, idx_v)
        .and_then(|cv| match cv {
            ConstVal::Int(n) => n.to_i64().and_then(|v| u64::try_from(v).ok()),
            _ => None,
        })
        .is_some_and(|i| unit_slots.contains(&i));
    if !idx_ok {
        return Err(bad(
            "WriteHoleSlot index must match BoxAllocZeroed Unit hole slot",
        ));
    }
    if !from_theta_param
        .get(&cell)
        .is_some_and(|p| hole_params.contains(p))
    {
        return Err(bad(
            "WriteHoleSlot target must be a Theta-carried hole cell",
        ));
    }
    if depends_on_hole.contains(&child) {
        return Err(bad(
            "WriteHoleSlot child cannot reference a carried hole cell",
        ));
    }
    Ok(())
}

fn region_has_hole_op(zir: &ZirModule, root: RegionId, skip: Option<NodeId>) -> bool {
    let mut stack = vec![root];
    let mut children = Vec::new();
    while let Some(rid) = stack.pop() {
        let nodes = zir.regions.get(rid).map_or(&[][..], |r| &r.nodes);
        for node in nodes
            .iter()
            .copied()
            .filter(|&nid| skip != Some(nid))
            .filter_map(|nid| zir.nodes.get(nid))
        {
            if is_hole_op(node.kind) {
                return true;
            }
            children.clear();
            push_all_child_regions(zir, node.kind, &mut children);
            stack.extend_from_slice(&children);
        }
    }
    false
}

fn is_hole_op(kind: NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Prim(PrimOp::BoxAllocZeroed | PrimOp::WriteHoleSlot)
    )
}

fn push_all_child_regions(zir: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Lambda { body, .. } => out.push(body),
        other => crate::ssa_lower_frame::push_child_regions(zir, other, out),
    }
}

fn const_val_of(zir: &ZirModule, vid: ValueId) -> Option<&ConstVal> {
    let ValueOrigin::NodeOutput { node, index: 0 } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = zir.nodes.get(node)?.kind else {
        return None;
    };
    zir.const_val(cid)
}

fn is_unit_const(zir: &ZirModule, vid: ValueId) -> bool {
    matches!(const_val_of(zir, vid), Some(ConstVal::Unit))
}

fn bad(msg: &'static str) -> CodegenError {
    CodegenError::Backend(msg.to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn write_hole_arity_rejects_short_inputs() {
        let empty = ZirModule::default();
        let err = validate_write_hole(
            &empty,
            NodeId(0),
            &[0],
            &FastHashSet::default(),
            &FastHashMap::default(),
            &FastHashSet::default(),
        );
        assert!(err.is_err());
    }
}
