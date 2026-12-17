//! `O(V + E)` structural replay and shape-correspondence helpers for
//! [`crate::interproc_sroa_check`].

#![forbid(unsafe_code)]

use zed_ds::{BitSet, Id};
use zed_hash::FastHashMap;
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
};

use crate::interproc_sroa_check::{
    InterprocSroaCertError, InterprocSroaEntry, InterprocSroaEntryKind, SroaAggShape,
    compute_isolated_mask, extract_const_scalar_key, extract_shape_from_make,
};

pub(crate) type SlotMap = FastHashMap<(FuncId, u32), SroaAggShape>;

#[derive(Clone, Copy)]
pub(crate) enum ValUse {
    NodeInput { node: NodeId, input_idx: usize },
    RegionResult,
}

pub(crate) struct ModuleIndex {
    pub(crate) val_uses: Vec<Vec<ValUse>>,
    pub(crate) calls_to: Vec<Vec<(FuncId, NodeId)>>,
    pub(crate) isolated: BitSet,
}

pub(crate) const MAX_RETURN_BRANCH_DEPTH: usize = 16;

pub(crate) fn build_module_index(module: &ZirModule, closed_world: bool) -> ModuleIndex {
    let (nf, nr) = (module.funcs.len(), module.regions.len());
    let mut reg_owner = vec![FuncId(0); nr];
    let mut stack = Vec::with_capacity(nr);
    for (fid, func) in module.funcs.iter_enumerated() {
        stack.push((func.body, fid));
    }
    while let Some((rid, fid)) = stack.pop() {
        reg_owner[rid.index()] = fid;
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    push_child_regions(module, node.kind, fid, &mut stack);
                }
            }
        }
    }
    let mut val_uses = vec![Vec::new(); module.values.len()];
    let mut calls_to = vec![Vec::new(); nf];
    for (rid, reg) in module.regions.iter_enumerated() {
        let caller = reg_owner[rid.index()];
        for &rv in &reg.results {
            val_uses[rv.index()].push(ValUse::RegionResult);
        }
        for &nid in &reg.nodes {
            for (input_idx, &iv) in module.node_inputs(nid).unwrap_or(&[]).iter().enumerate() {
                val_uses[iv.index()].push(ValUse::NodeInput {
                    node: nid,
                    input_idx,
                });
            }
            if let Some(node) = module.nodes.get(nid)
                && let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = node.kind
            {
                calls_to[callee.index()].push((caller, nid));
            }
        }
    }
    ModuleIndex {
        val_uses,
        calls_to,
        isolated: compute_isolated_mask(module, closed_world),
    }
}

fn push_child_regions(
    module: &ZirModule,
    kind: NodeKind,
    fid: FuncId,
    stack: &mut Vec<(RegionId, FuncId)>,
) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push((body, fid)),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                stack.push((br, fid));
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push((body, fid));
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                stack.push((arm.handler, fid));
            }
            if let Some(def) = default_arm {
                stack.push((def, fid));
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

pub(crate) fn validate_and_index_entries(
    before: &ZirModule,
    after: &ZirModule,
    before_idx: &ModuleIndex,
    after_idx: &ModuleIndex,
    entries: &[InterprocSroaEntry],
) -> Result<(SlotMap, SlotMap, usize, usize), InterprocSroaCertError> {
    let (mut param_map, mut return_map) = (SlotMap::default(), SlotMap::default());
    let (mut prev_key, mut p_cnt, mut r_cnt) = (None::<(u32, u8, u32)>, 0usize, 0usize);
    for entry in entries {
        let fid = entry.func;
        if fid.index() >= before.funcs.len() || fid.index() >= after.funcs.len() {
            return Err(InterprocSroaCertError::InvalidEntry {
                func: fid,
                reason: "function id out of bounds",
            });
        }
        if before_idx.isolated.contains(fid.index()) || after_idx.isolated.contains(fid.index()) {
            return Err(InterprocSroaCertError::IsolationViolation {
                func: fid,
                reason: "isolated function cannot be scalarized",
            });
        }
        let (dir_tag, slot, shape, is_ret) = match &entry.kind {
            InterprocSroaEntryKind::Param {
                param_index: i,
                shape: s,
            } => (0u8, *i, s, false),
            InterprocSroaEntryKind::Return {
                result_index: i,
                shape: s,
            } => (1u8, *i, s, true),
        };
        let key = (fid.0, dir_tag, slot);
        if prev_key.is_some_and(|p| key <= p) {
            return Err(InterprocSroaCertError::InvalidEntry {
                func: fid,
                reason: "entries must be strictly sorted and duplicate-free",
            });
        }
        prev_key = Some(key);
        if !shape.is_valid(is_ret) {
            return Err(InterprocSroaCertError::InvalidEntry {
                func: fid,
                reason: "invalid aggregate shape bounds, sort order, or map return",
            });
        }
        if is_ret {
            return_map.insert((fid, slot), shape.clone());
            r_cnt += 1;
        } else {
            param_map.insert((fid, slot), shape.clone());
            p_cnt += 1;
        }
    }
    Ok((param_map, return_map, p_cnt, r_cnt))
}

fn func_body(module: &ZirModule, fid: FuncId) -> Option<&zed_zir::Region> {
    module
        .funcs
        .get(fid)
        .and_then(|f| module.regions.get(f.body))
}

pub(crate) fn verify_arities(
    before: &ZirModule,
    after: &ZirModule,
    param_map: &SlotMap,
    return_map: &SlotMap,
) -> Result<(), InterprocSroaCertError> {
    let mut param_delta = vec![0usize; before.funcs.len()];
    let mut ret_delta = vec![0usize; before.funcs.len()];
    for (&(fid, slot), shape) in param_map {
        let p_len = func_body(before, fid).map_or(0, |r| r.params.len());
        if (slot as usize) >= p_len {
            return Err(InterprocSroaCertError::InvalidEntry {
                func: fid,
                reason: "param_index out of bounds",
            });
        }
        param_delta[fid.index()] += shape.field_count() - 1;
    }
    for (&(fid, slot), shape) in return_map {
        let r_len = func_body(before, fid).map_or(0, |r| r.results.len());
        if (slot as usize) >= r_len {
            return Err(InterprocSroaCertError::InvalidEntry {
                func: fid,
                reason: "result_index out of bounds",
            });
        }
        ret_delta[fid.index()] += shape.field_count() - 1;
    }
    for (fid, bf) in before.funcs.iter_enumerated() {
        for (b_reg, a_reg) in before
            .regions
            .get(bf.body)
            .zip(func_body(after, fid))
            .as_slice()
        {
            let exp_p = b_reg.params.len() + param_delta[fid.index()];
            if a_reg.params.len() != exp_p {
                return Err(InterprocSroaCertError::ArityMismatch {
                    func: fid,
                    expected: exp_p,
                    got: a_reg.params.len(),
                    context: "params",
                });
            }
            let exp_r = b_reg.results.len() + ret_delta[fid.index()];
            if a_reg.results.len() != exp_r {
                return Err(InterprocSroaCertError::ArityMismatch {
                    func: fid,
                    expected: exp_r,
                    got: a_reg.results.len(),
                    context: "results",
                });
            }
        }
    }
    Ok(())
}

pub(crate) fn verify_param_entries(
    before: &ZirModule,
    idx: &ModuleIndex,
    param_map: &SlotMap,
    return_map: &SlotMap,
) -> Result<(), InterprocSroaCertError> {
    for (&(fid, slot), shape) in param_map {
        for body_reg in func_body(before, fid).as_slice() {
            let param_vid = body_reg.params[slot as usize];
            verify_value_only_projected(before, idx, fid, param_vid, shape, None)?;
            for &nid in &body_reg.nodes {
                if let Some(node) = before.nodes.get(nid)
                    && matches!(node.kind, NodeKind::LoadParam { index } if index == slot)
                {
                    return Err(InterprocSroaCertError::LeakedAggregateHandle {
                        func: fid,
                        reason: "scalarized parameter referenced via LoadParam",
                    });
                }
            }
            let calls = &idx.calls_to[fid.index()];
            if calls.is_empty() {
                return Err(InterprocSroaCertError::InvalidEntry {
                    func: fid,
                    reason: "scalarized parameter function has zero direct call sites",
                });
            }
            for &(caller, call_nid) in calls {
                let arg = before
                    .node_inputs(call_nid)
                    .and_then(|ins| ins.get(slot as usize))
                    .copied();
                if arg.is_none_or(|v| {
                    !value_matches_shape(before, idx, v, shape, Some(return_map), 0)
                }) {
                    return Err(InterprocSroaCertError::CallSiteMismatch {
                        caller,
                        callee: fid,
                        reason: "call argument does not construct or forward matching aggregate shape",
                    });
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn verify_return_entries(
    before: &ZirModule,
    idx: &ModuleIndex,
    param_map: &SlotMap,
    return_map: &SlotMap,
) -> Result<(), InterprocSroaCertError> {
    for (&(fid, slot), shape) in return_map {
        for body_reg in func_body(before, fid).as_slice() {
            let ret_vid = body_reg.results[slot as usize];
            if !value_matches_shape(before, idx, ret_vid, shape, None, 0) {
                return Err(InterprocSroaCertError::CallSiteMismatch {
                    caller: fid,
                    callee: fid,
                    reason: "function return value does not construct certified aggregate shape",
                });
            }
            let calls = &idx.calls_to[fid.index()];
            if calls.is_empty() {
                return Err(InterprocSroaCertError::InvalidEntry {
                    func: fid,
                    reason: "scalarized return function has zero direct call sites",
                });
            }
            for &(caller, call_nid) in calls {
                let Some(res_vid) = before
                    .node_outputs(call_nid)
                    .and_then(|outs| outs.get(slot as usize))
                    .copied()
                else {
                    return Err(InterprocSroaCertError::CallSiteMismatch {
                        caller,
                        callee: fid,
                        reason: "missing call result for scalarized return",
                    });
                };
                verify_value_only_projected(before, idx, caller, res_vid, shape, Some(param_map))?;
            }
        }
    }
    Ok(())
}

fn verify_value_only_projected(
    module: &ZirModule,
    idx: &ModuleIndex,
    owner: FuncId,
    vid: ValueId,
    shape: &SroaAggShape,
    forward_params: Option<&SlotMap>,
) -> Result<(), InterprocSroaCertError> {
    for &u in &idx.val_uses[vid.index()] {
        let ValUse::NodeInput {
            node: nid,
            input_idx,
        } = u
        else {
            return Err(InterprocSroaCertError::LeakedAggregateHandle {
                func: owner,
                reason: "aggregate handle escapes via region result",
            });
        };
        for node in module.nodes.get(nid).as_slice() {
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if let Some(pmap) = forward_params
                && let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = node.kind
                && let Ok(slot) = u32::try_from(input_idx)
                && pmap.get(&(callee, slot)) == Some(shape)
            {
                continue;
            }
            if !is_valid_projection(module, node.kind, ins, vid, shape) {
                return Err(InterprocSroaCertError::LeakedAggregateHandle {
                    func: owner,
                    reason: "aggregate handle escapes into non-projection operation",
                });
            }
        }
    }
    Ok(())
}

fn is_valid_projection(
    module: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    agg_vid: ValueId,
    shape: &SroaAggShape,
) -> bool {
    match (kind, shape) {
        (NodeKind::Prim(PrimOp::RecordGet(sym)), SroaAggShape::Record(fields)) => {
            ins == [agg_vid] && fields.binary_search(&sym).is_ok()
        }
        (NodeKind::Prim(PrimOp::TupleGet(idx)), SroaAggShape::Tuple(arity)) => {
            ins == [agg_vid] && idx < *arity
        }
        (NodeKind::Prim(PrimOp::MapGet), SroaAggShape::Map(keys)) => {
            ins.len() == 2
                && ins[0] == agg_vid
                && extract_const_scalar_key(module, ins[1])
                    .is_some_and(|k| keys.binary_search(&k).is_ok())
        }
        _ => false,
    }
}

fn region_result_matches_shape(
    module: &ZirModule,
    idx: &ModuleIndex,
    rid: RegionId,
    out_idx: usize,
    expected: &SroaAggShape,
    depth: usize,
) -> bool {
    module
        .regions
        .get(rid)
        .and_then(|r| r.results.get(out_idx).copied())
        .is_some_and(|rv| {
            module.values.get(rv).is_some_and(|d| d.region == rid)
                && value_matches_shape(module, idx, rv, expected, None, depth + 1)
        })
}

fn value_matches_shape(
    module: &ZirModule,
    idx: &ModuleIndex,
    vid: ValueId,
    expected: &SroaAggShape,
    return_map: Option<&SlotMap>,
    depth: usize,
) -> bool {
    if depth > MAX_RETURN_BRANCH_DEPTH {
        return false;
    }
    let Some(ValueOrigin::NodeOutput { node: nid, index }) =
        module.values.get(vid).map(|d| d.origin)
    else {
        return false;
    };
    let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    if let (
        Some(rmap),
        NodeKind::Apply {
            target: ApplyTarget::Direct(p),
        },
    ) = (return_map, kind)
    {
        return rmap.get(&(p, index)) == Some(expected);
    }
    if extract_shape_from_make(module, nid).as_ref() == Some(expected) {
        return true;
    }
    if return_map.is_some()
        || matches!(expected, SroaAggShape::Map(_))
        || !matches!(idx.val_uses[vid.index()].as_slice(), [ValUse::RegionResult])
    {
        return false;
    }
    let slot = index as usize;
    match kind {
        NodeKind::Gamma { branches } => module.gamma_branches(branches).is_some_and(|brs| {
            !brs.is_empty()
                && brs
                    .iter()
                    .all(|&br| region_result_matches_shape(module, idx, br, slot, expected, depth))
        }),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            region_result_matches_shape(module, idx, body, slot, expected, depth)
                && module.else_arms(arms).is_some_and(|list| {
                    list.iter().all(|a| {
                        region_result_matches_shape(module, idx, a.handler, slot, expected, depth)
                    })
                })
                && default_arm.is_none_or(|def| {
                    region_result_matches_shape(module, idx, def, slot, expected, depth)
                })
        }
        _ => false,
    }
}
