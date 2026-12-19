//! Bounded inlining of private non-recursive helpers called inside non-crypto
//! `Theta` loop bodies to expose loop-carried `Record` aggregates to SROA.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, Node, NodeId, NodeKind,
    Region, RegionId, ValueDef, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::record_util::ctrl_child_regions;
use super::scan::{ModuleScan, scan_module};

/// Maximum total RVSDG nodes in a callee eligible for `Theta`-body inlining.
const MAX_THETA_INLINE_NODES: usize = 96;

/// Maximum inlining rounds inside `Theta` bodies (covers multi-stage pipelines).
const MAX_INLINE_ROUNDS: usize = 3;

/// Inlines bounded private non-recursive record helpers called inside non-crypto
/// `Theta` loop bodies. Returns the number of call sites inlined.
pub(crate) fn inline_theta_record_helpers(module: &mut ZirModule, closed_world: bool) -> usize {
    let mut total = 0usize;
    for _ in 0..MAX_INLINE_ROUNDS {
        let scan = scan_module(module, closed_world);
        let candidates = find_theta_inline_candidates(module, &scan);
        if candidates.is_empty() {
            break;
        }
        let unit_cid = module.consts.push(ConstVal::Unit);
        for (theta_body, call_nid, callee_fid) in candidates {
            inline_call_into_region(module, theta_body, call_nid, callee_fid, unit_cid);
            total += 1;
        }
    }
    total
}

fn find_theta_inline_candidates(
    module: &ZirModule,
    scan: &ModuleScan,
) -> Vec<(RegionId, NodeId, FuncId)> {
    let mut out = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        if scan.in_crypto[rid.index()] {
            continue;
        }
        for &nid in &reg.nodes {
            let NodeKind::Theta { body } = module.nodes.as_slice()[nid.index()].kind else {
                continue;
            };
            collect_theta_region_calls(module, scan, body, &mut out);
        }
    }
    out
}

fn collect_theta_region_calls(
    module: &ZirModule,
    scan: &ModuleScan,
    rid: RegionId,
    out: &mut Vec<(RegionId, NodeId, FuncId)>,
) {
    if scan.in_crypto[rid.index()] {
        return;
    }
    for &cnid in &module.regions.as_slice()[rid.index()].nodes {
        match module.nodes.as_slice()[cnid.index()].kind {
            NodeKind::Apply {
                target: ApplyTarget::Direct(callee_fid),
            } => {
                if is_eligible_theta_callee(module, scan, rid, cnid, callee_fid) {
                    out.push((rid, cnid, callee_fid));
                }
            }
            NodeKind::Gamma { .. } | NodeKind::ElseHandle { .. } => {
                for child in ctrl_child_regions(module, cnid).unwrap_or_default() {
                    collect_theta_region_calls(module, scan, child, out);
                }
            }
            _ => {}
        }
    }
}

fn is_eligible_theta_callee(
    module: &ZirModule,
    scan: &ModuleScan,
    theta_body: RegionId,
    call_nid: NodeId,
    callee_fid: FuncId,
) -> bool {
    if scan.isolated.contains(callee_fid.index()) {
        return false;
    }
    let callee_body = module.funcs.as_slice()[callee_fid.index()].body;
    if callee_body == theta_body || scan.in_crypto[callee_body.index()] {
        return false;
    }
    let callee_reg = &module.regions.as_slice()[callee_body.index()];
    let ins = module.node_inputs(call_nid).unwrap_or(&[]);
    let outs = module.node_outputs(call_nid).unwrap_or(&[]);
    if ins.len() != callee_reg.params.len() || outs.len() != 1 || callee_reg.results.len() != 1 {
        return false;
    }
    let has_record_edge = ins.iter().chain(outs).any(|&v| {
        matches!(
            module.edge_fact(v).map(|f| &f.ty),
            Some(ZirType::Record(fs)) if !fs.is_empty()
        )
    });
    if !has_record_edge {
        return false;
    }
    let mut node_count = 0usize;
    region_is_inline_safe(module, callee_body, &mut node_count)
}

fn region_is_inline_safe(module: &ZirModule, rid: RegionId, count: &mut usize) -> bool {
    let reg = &module.regions.as_slice()[rid.index()];
    for &nid in &reg.nodes {
        *count += 1;
        if *count > MAX_THETA_INLINE_NODES {
            return false;
        }
        match module.nodes.as_slice()[nid.index()].kind {
            NodeKind::Const(_)
            | NodeKind::Prim(_)
            | NodeKind::LoadParam { .. }
            | NodeKind::Return => {}
            NodeKind::Gamma { branches } => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    if !region_is_inline_safe(module, br, count) {
                        return false;
                    }
                }
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                if !region_is_inline_safe(module, body, count) {
                    return false;
                }
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    if !region_is_inline_safe(module, arm.handler, count) {
                        return false;
                    }
                }
                if let Some(def) = default_arm
                    && !region_is_inline_safe(module, def, count)
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

fn inline_call_into_region(
    module: &mut ZirModule,
    target_rid: RegionId,
    call_nid: NodeId,
    callee_fid: FuncId,
    unit_cid: ConstId,
) {
    let callee_body = module.funcs.as_slice()[callee_fid.index()].body;
    let call_ins = module
        .node_inputs(call_nid)
        .map_or_else(Vec::new, <[ValueId]>::to_vec);
    let call_out = module.node_outputs(call_nid).unwrap_or(&[])[0];
    let callee_reg = module.regions.as_slice()[callee_body.index()].clone();
    let mut val_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for (&param_vid, &arg_vid) in callee_reg.params.iter().zip(&call_ins) {
        val_map.insert(param_vid, arg_vid);
    }
    let mut inserted_nodes = Vec::with_capacity(callee_reg.nodes.len());
    for &src_nid in &callee_reg.nodes {
        match module.nodes.as_slice()[src_nid.index()].kind {
            NodeKind::Return => {}
            NodeKind::LoadParam { index } => {
                let out_vid = module.node_outputs(src_nid).unwrap_or(&[])[0];
                val_map.insert(out_vid, call_ins[index as usize]);
            }
            _ => {
                let cloned = clone_node_into(module, src_nid, target_rid, &call_ins, &mut val_map);
                inserted_nodes.push(cloned);
            }
        }
    }
    let ret_src = callee_reg.results[0];
    let ret_mapped = val_map.get(&ret_src).copied().unwrap_or(ret_src);
    if let Some(reg) = module.regions.get_mut(target_rid)
        && let Some(pos) = reg.nodes.iter().position(|&n| n == call_nid)
    {
        reg.nodes.splice(pos..pos, inserted_nodes);
    }
    replace_value_in_subtree(module, target_rid, call_out, ret_mapped);
    if let Some(node) = module.nodes.get_mut(call_nid) {
        node.kind = NodeKind::Const(unit_cid);
        node.inputs = IdSpan::EMPTY;
    }
    module.edge_facts[call_out.index()] = EdgeFact::typed(ZirType::Unit);
}

fn clone_node_kind(
    module: &mut ZirModule,
    kind: NodeKind,
    top_call_ins: &[ValueId],
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> NodeKind {
    match kind {
        NodeKind::Gamma { branches } => {
            let src_brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let cloned_brs: Vec<RegionId> = src_brs
                .iter()
                .map(|&br| clone_child_region(module, br, top_call_ins, val_map))
                .collect();
            let start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
            let len = u32::try_from(cloned_brs.len()).unwrap_or(u32::MAX);
            module.region_pool.extend_from_slice(&cloned_brs);
            NodeKind::Gamma {
                branches: IdSpan::new(start, len),
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let new_body = clone_child_region(module, body, top_call_ins, val_map);
            let src_arms = module.else_arms(arms).unwrap_or(&[]).to_vec();
            let cloned_arms: Vec<ElseArm> = src_arms
                .iter()
                .map(|arm| ElseArm {
                    atom: arm.atom,
                    handler: clone_child_region(module, arm.handler, top_call_ins, val_map),
                })
                .collect();
            let start = u32::try_from(module.else_arm_pool.len()).unwrap_or(u32::MAX);
            let len = u32::try_from(cloned_arms.len()).unwrap_or(u32::MAX);
            module.else_arm_pool.extend_from_slice(&cloned_arms);
            let new_def = default_arm.map(|d| clone_child_region(module, d, top_call_ins, val_map));
            NodeKind::ElseHandle {
                body: new_body,
                arms: IdSpan::new(start, len),
                default_arm: new_def,
            }
        }
        other => other,
    }
}

fn clone_node_into(
    module: &mut ZirModule,
    src_nid: NodeId,
    dst_rid: RegionId,
    top_call_ins: &[ValueId],
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> NodeId {
    let src_node = module.nodes.as_slice()[src_nid.index()];
    let src_span = module.node_spans[src_nid.index()];
    let new_ins: Vec<ValueId> = module
        .node_inputs(src_nid)
        .unwrap_or(&[])
        .iter()
        .map(|&v| val_map.get(&v).copied().unwrap_or(v))
        .collect();
    let new_kind = clone_node_kind(module, src_node.kind, top_call_ins, val_map);
    let in_start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
    let in_len = u32::try_from(new_ins.len()).unwrap_or(u32::MAX);
    module.value_pool.extend_from_slice(&new_ins);
    let src_outs = module.node_outputs(src_nid).unwrap_or(&[]).to_vec();
    let dst_nid = module.nodes.push(Node {
        region: dst_rid,
        kind: new_kind,
        inputs: IdSpan::new(in_start, in_len),
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(src_span);
    crate::closure_defunc::copy_node_remap_info(module, src_nid, dst_nid);
    let mut new_outs = Vec::with_capacity(src_outs.len());
    for (idx, &ov) in src_outs.iter().enumerate() {
        let fact = module.edge_facts[ov.index()].clone();
        let nv = module.values.push(ValueDef {
            origin: ValueOrigin::NodeOutput {
                node: dst_nid,
                index: u32::try_from(idx).unwrap_or(u32::MAX),
            },
            region: dst_rid,
            name: None,
        });
        module.edge_facts.push(fact);
        val_map.insert(ov, nv);
        new_outs.push(nv);
    }
    let out_start = u32::try_from(module.value_pool.len()).unwrap_or(u32::MAX);
    let out_len = u32::try_from(new_outs.len()).unwrap_or(u32::MAX);
    module.value_pool.extend_from_slice(&new_outs);
    if let Some(n) = module.nodes.get_mut(dst_nid) {
        n.outputs = IdSpan::new(out_start, out_len);
    }
    dst_nid
}

fn clone_child_region(
    module: &mut ZirModule,
    src_rid: RegionId,
    top_call_ins: &[ValueId],
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> RegionId {
    let src_reg = module.regions.as_slice()[src_rid.index()].clone();
    let dst_rid = module.regions.push(Region {
        kind: src_reg.kind,
        params: Vec::with_capacity(src_reg.params.len()),
        nodes: Vec::with_capacity(src_reg.nodes.len()),
        results: Vec::with_capacity(src_reg.results.len()),
    });
    let mut new_params = Vec::with_capacity(src_reg.params.len());
    for (idx, &pv) in src_reg.params.iter().enumerate() {
        let fact = module.edge_facts[pv.index()].clone();
        let np = module.values.push(ValueDef {
            origin: ValueOrigin::RegionParam {
                region: dst_rid,
                index: u32::try_from(idx).unwrap_or(u32::MAX),
            },
            region: dst_rid,
            name: None,
        });
        module.edge_facts.push(fact);
        val_map.insert(pv, np);
        new_params.push(np);
    }
    let mut new_nodes = Vec::with_capacity(src_reg.nodes.len());
    for &nid in &src_reg.nodes {
        if let NodeKind::LoadParam { index } = module.nodes.as_slice()[nid.index()].kind {
            let out_vid = module.node_outputs(nid).unwrap_or(&[])[0];
            val_map.insert(out_vid, top_call_ins[index as usize]);
            continue;
        }
        new_nodes.push(clone_node_into(module, nid, dst_rid, top_call_ins, val_map));
    }
    let new_results: Vec<ValueId> = src_reg
        .results
        .iter()
        .map(|&rv| val_map.get(&rv).copied().unwrap_or(rv))
        .collect();
    if let Some(dst_reg) = module.regions.get_mut(dst_rid) {
        dst_reg.params = new_params;
        dst_reg.nodes = new_nodes;
        dst_reg.results = new_results;
    }
    dst_rid
}

fn replace_value_in_subtree(module: &mut ZirModule, rid: RegionId, from: ValueId, to: ValueId) {
    let mut stack = vec![rid];
    while let Some(cur) = stack.pop() {
        let nodes = module.regions.as_slice()[cur.index()].nodes.clone();
        if let Some(reg) = module.regions.get_mut(cur) {
            for rv in &mut reg.results {
                if *rv == from {
                    *rv = to;
                }
            }
        }
        for nid in nodes {
            let node = module.nodes.as_slice()[nid.index()];
            if let Some(range) = node.inputs.checked_range(module.value_pool.len()) {
                for slot in &mut module.value_pool[range] {
                    if *slot == from {
                        *slot = to;
                    }
                }
            }
            push_subtree_children(module, node.kind, &mut stack);
        }
    }
}

fn push_subtree_children(module: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[])),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                stack.push(arm.handler);
            }
            if let Some(def) = default_arm {
                stack.push(def);
            }
        }
        _ => {}
    }
}
