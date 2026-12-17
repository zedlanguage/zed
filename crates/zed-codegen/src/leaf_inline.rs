//! General small leaf-function ZIR inliner (`Wave O15`, `0` `unsafe`).
//! Inlines tiny leaf helpers into call sites during `prepare_module_for_codegen`.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    AliasClass, ApplyTarget, ElseArm, FuncId, IdSpan, Node, NodeId, NodeKind, PrimOp, Region,
    RegionId, ValueDef, ValueId, ValueOrigin, ZirModule,
};

#[path = "leaf_inline_restitute.rs"]
mod leaf_inline_restitute;

use self::leaf_inline_restitute::{
    apply_subst_in_regions, breaks_call_restitution_with_subst, collect_region_gamma_guard_sources,
    resolve_subst,
};
const LARGE_MODULE_INLINE_CAP: usize = 64;
const LARGE_MODULE_NODE_CAP: usize = 2048;
const LARGE_MODULE_LEAF_NODE_CAP: usize = 10;
const MAX_INLINE_NODES: usize = 24;
const MAX_INLINE_REGIONS: usize = 8;
const MAX_INLINE_NODES_PER_CALLER: usize = 256;
const MAX_INLINES_PER_MODULE: usize = 512;

/// Returns `true` when `zir` contains at least one eligible direct call to a
#[must_use]
pub(crate) fn has_eligible_leaf_calls(zir: &ZirModule) -> bool {
    let eligible = collect_eligible_leaves(zir);
    !eligible.is_empty()
        && zir.nodes.iter_enumerated().any(|(_, n)| {
            matches!(
                n.kind,
                NodeKind::Apply { target: ApplyTarget::Direct(f) } if eligible.contains_key(&f)
            )
        })
}

/// Inlines eligible small straight-line leaf calls in place across `zir`,
pub(crate) fn inline_small_leaf_calls(zir: &mut ZirModule) -> usize {
    let eligible = collect_eligible_leaves(zir);
    if eligible.is_empty() {
        return 0;
    }
    let func_bodies: Vec<(FuncId, RegionId)> = zir
        .funcs
        .iter_enumerated()
        .map(|(fid, fdef)| (fid, fdef.body))
        .collect();
    let mut total_inlined = 0usize;
    for (caller_fid, body_rid) in func_bodies {
        let mut caller_budget = MAX_INLINE_NODES_PER_CALLER;
        let mut subst: FastHashMap<ValueId, ValueId> = FastHashMap::default();
        for rid in collect_func_regions(zir, body_rid) {
            if total_inlined >= MAX_INLINES_PER_MODULE || caller_budget == 0 {
                break;
            }
            inline_region_calls(
                zir,
                caller_fid,
                rid,
                &eligible,
                &mut caller_budget,
                &mut total_inlined,
                &mut subst,
            );
        }
        if !subst.is_empty() {
            let all_regs = collect_func_regions(zir, body_rid);
            apply_subst_in_regions(zir, &all_regs, &subst);
        }
    }
    if total_inlined > 0 {
        zir.ddg_ranks.clear();
        for fact in &mut zir.edge_facts {
            fact.alias = AliasClass::Unknown;
        }
    }
    total_inlined
}

fn collect_eligible_leaves(zir: &ZirModule) -> FastHashMap<FuncId, usize> {
    if !zir.keypaths.is_empty() || !zir.remaps.is_empty() {
        return FastHashMap::default();
    }
    let is_large =
        zir.funcs.len() > LARGE_MODULE_INLINE_CAP || zir.nodes.len() > LARGE_MODULE_NODE_CAP;
    let node_cap = if is_large {
        LARGE_MODULE_LEAF_NODE_CAP
    } else {
        MAX_INLINE_NODES
    };
    let mut blocked: FastHashSet<FuncId> = FastHashSet::default();
    blocked.extend(zir.memoized_funcs.iter().copied());
    blocked.extend(zir.cryptosafe_funcs.iter().copied());
    blocked.extend(zir.intrinsics.iter().map(|t| t.func));
    blocked.extend(zir.foreign_imports.iter().map(|f| f.func));
    for e in &zir.c_exports {
        blocked.insert(e.func);
    }
    for t in &zir.linalg_tags {
        blocked.insert(t.func);
    }
    for a in &zir.ad_sites {
        blocked.insert(a.func);
    }
    for tv in &zir.tier_variants {
        blocked.insert(tv.base_func);
        blocked.insert(tv.variant_func);
    }
    let mut out = FastHashMap::default();
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        if !blocked.contains(&fid)
            && let Some(node_count) = measure_leaf_body(zir, fdef.body)
            && node_count <= node_cap
        {
            out.insert(fid, node_count);
        }
    }
    out
}

fn measure_leaf_body(zir: &ZirModule, root: RegionId) -> Option<usize> {
    if zir.regions.get(root)?.params.len() >= 64 {
        return None;
    }
    let mut stack = vec![root];
    let (mut regions_seen, mut nodes_seen) = (0usize, 0usize);
    while let Some(rid) = stack.pop() {
        let reg = zir.regions.get(rid)?;
        regions_seen += 1;
        if regions_seen > MAX_INLINE_REGIONS {
            return None;
        }
        for &nid in &reg.nodes {
            let node = zir.nodes.get(nid)?;
            nodes_seen += 1;
            if nodes_seen > MAX_INLINE_NODES {
                return None;
            }
            match node.kind {
                NodeKind::Const(_) => {}
                NodeKind::Prim(op) if is_inlineable_prim(op) => {}
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(zir.gamma_branches(branches)?);
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for arm in zir.else_arms(arms)? {
                        stack.push(arm.handler);
                    }
                    if let Some(def_rid) = default_arm {
                        stack.push(def_rid);
                    }
                }
                _ => return None,
            }
        }
    }
    Some(nodes_seen)
}

const fn is_inlineable_prim(op: PrimOp) -> bool {
    !matches!(
        op,
        PrimOp::RtCompile
            | PrimOp::StoreOp
            | PrimOp::ParFold
            | PrimOp::DbspApply
            | PrimOp::BoxAllocZeroed
            | PrimOp::WriteHoleSlot
            | PrimOp::GrammarParse
            | PrimOp::GrammarSerialize
            | PrimOp::GrammarParseRecover
            | PrimOp::TupleMake
            | PrimOp::RecordMake
    )
}

fn collect_func_regions(zir: &ZirModule, root: RegionId) -> Vec<RegionId> {
    let mut stack = vec![root];
    let mut visited = vec![false; zir.regions.len()];
    let mut out = Vec::new();
    while let Some(rid) = stack.pop() {
        if visited.get(rid.index()).copied().unwrap_or(true) {
            continue;
        }
        visited[rid.index()] = true;
        if let Some(reg) = zir.regions.get(rid) {
            out.push(rid);
            for &nid in &reg.nodes {
                if let Some(node) = zir.nodes.get(nid)
                    && !matches!(node.kind, NodeKind::ParBool { .. })
                {
                    crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut stack);
                }
            }
        }
    }
    out
}

fn inline_region_calls(
    zir: &mut ZirModule,
    caller_fid: FuncId,
    rid: RegionId,
    eligible: &FastHashMap<FuncId, usize>,
    caller_budget: &mut usize,
    total_inlined: &mut usize,
    subst: &mut FastHashMap<ValueId, ValueId>,
) {
    let old_nodes: Vec<NodeId> = zir
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    let gamma_sources = collect_region_gamma_guard_sources(zir, rid, &old_nodes);
    let mut new_nodes = Vec::with_capacity(old_nodes.len());
    let mut count = 0usize;
    for nid in old_nodes {
        let Some(callee_fid) =
            match_eligible_call(zir, caller_fid, rid, nid, eligible, &gamma_sources, subst)
        else {
            new_nodes.push(nid);
            continue;
        };
        let cost = eligible[&callee_fid];
        if *total_inlined >= MAX_INLINES_PER_MODULE || cost > *caller_budget {
            new_nodes.push(nid);
            continue;
        }
        let spliced = splice_leaf_call(zir, rid, nid, callee_fid, subst);
        new_nodes.extend(spliced);
        new_nodes.push(nid);
        *caller_budget = caller_budget.saturating_sub(cost.max(1));
        *total_inlined += 1;
        count += 1;
    }
    if count > 0
        && let Some(reg) = zir.regions.get_mut(rid)
    {
        reg.nodes = new_nodes;
    }
}

fn match_eligible_call(
    zir: &ZirModule,
    caller_fid: FuncId,
    caller_rid: RegionId,
    nid: NodeId,
    eligible: &FastHashMap<FuncId, usize>,
    gamma_sources: &FastHashSet<NodeId>,
    subst: &FastHashMap<ValueId, ValueId>,
) -> Option<FuncId> {
    let node = zir.nodes.get(nid)?;
    let NodeKind::Apply {
        target: ApplyTarget::Direct(callee_fid),
    } = node.kind
    else {
        return None;
    };
    if callee_fid == caller_fid || !eligible.contains_key(&callee_fid) {
        return None;
    }
    let callee_body = zir.funcs.get(callee_fid)?.body;
    let reg = zir.regions.get(callee_body)?;
    if reg.params.len() != node.inputs.len()
        || reg.results.len() != 1
        || node.outputs.len() != 1
        || breaks_call_restitution_with_subst(
            zir,
            caller_rid,
            nid,
            callee_body,
            gamma_sources,
            subst,
        )
    {
        return None;
    }
    Some(callee_fid)
}

fn splice_leaf_call(
    zir: &mut ZirModule,
    caller_rid: RegionId,
    call_nid: NodeId,
    callee_fid: FuncId,
    subst: &mut FastHashMap<ValueId, ValueId>,
) -> Vec<NodeId> {
    let call_inputs: Vec<ValueId> = zir.node_inputs(call_nid).unwrap_or(&[]).to_vec();
    let call_outputs: Vec<ValueId> = zir.node_outputs(call_nid).unwrap_or(&[]).to_vec();
    let callee_rid = zir.funcs.get(callee_fid).map_or(caller_rid, |f| f.body);
    let callee_reg = zir.regions.get(callee_rid).cloned().unwrap_or(Region {
        kind: zed_zir::RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let mut val_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for (&param_vid, &arg_vid) in callee_reg.params.iter().zip(call_inputs.iter()) {
        val_map.insert(param_vid, resolve_subst(subst, arg_vid));
    }
    let mut spliced = Vec::with_capacity(callee_reg.nodes.len());
    for old_nid in callee_reg.nodes {
        spliced.push(clone_node_into(zir, old_nid, caller_rid, &mut val_map));
    }
    for (&call_out, &callee_res) in call_outputs.iter().zip(callee_reg.results.iter()) {
        subst.insert(
            call_out,
            val_map.get(&callee_res).copied().unwrap_or(callee_res),
        );
    }
    let unit_cid = zir.consts.push(zed_zir::ConstVal::Unit);
    if let Some(n) = zir.nodes.get_mut(call_nid) {
        n.kind = NodeKind::Const(unit_cid);
        n.inputs = IdSpan::EMPTY;
    }
    if let Some(fact) = call_outputs
        .first()
        .and_then(|v| zir.edge_facts.get_mut(v.index()))
    {
        fact.ty = zed_zir::ZirType::Unit;
        fact.domain = None;
        fact.alias = AliasClass::Unknown;
    }
    spliced
}

fn clone_region(
    zir: &mut ZirModule,
    old_rid: RegionId,
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> RegionId {
    let old_reg = zir.regions.get(old_rid).cloned().unwrap_or(Region {
        kind: zed_zir::RegionKind::GammaBranch,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let new_rid = zir.regions.push(Region {
        kind: old_reg.kind,
        params: Vec::with_capacity(old_reg.params.len()),
        nodes: Vec::with_capacity(old_reg.nodes.len()),
        results: Vec::with_capacity(old_reg.results.len()),
    });
    let mut new_params = Vec::with_capacity(old_reg.params.len());
    for (idx, old_pvid) in old_reg.params.iter().copied().enumerate() {
        let origin = ValueOrigin::RegionParam {
            region: new_rid,
            index: idx as u32,
        };
        let new_pvid = clone_value_def(zir, old_pvid, new_rid, origin);
        val_map.insert(old_pvid, new_pvid);
        new_params.push(new_pvid);
    }
    if let Some(r) = zir.regions.get_mut(new_rid) {
        r.params = new_params;
    }
    let mut new_nodes = Vec::with_capacity(old_reg.nodes.len());
    for old_nid in old_reg.nodes {
        new_nodes.push(clone_node_into(zir, old_nid, new_rid, val_map));
    }
    let new_results = old_reg
        .results
        .iter()
        .copied()
        .map(|v| val_map.get(&v).copied().unwrap_or(v))
        .collect();
    if let Some(r) = zir.regions.get_mut(new_rid) {
        r.nodes = new_nodes;
        r.results = new_results;
    }
    new_rid
}

fn clone_node_kind(
    zir: &mut ZirModule,
    kind: NodeKind,
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> NodeKind {
    match kind {
        NodeKind::Gamma { branches } => {
            let old_brs: Vec<RegionId> = zir.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let mut new_brs = Vec::with_capacity(old_brs.len());
            for br in old_brs {
                new_brs.push(clone_region(zir, br, val_map));
            }
            let start = zir.region_pool.len() as u32;
            let len = new_brs.len() as u32;
            zir.region_pool.extend(new_brs);
            NodeKind::Gamma {
                branches: IdSpan::new(start, len),
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let new_body = clone_region(zir, body, val_map);
            let old_arms: Vec<ElseArm> = zir.else_arms(arms).unwrap_or(&[]).to_vec();
            let mut new_arms = Vec::with_capacity(old_arms.len());
            for arm in old_arms {
                new_arms.push(ElseArm {
                    atom: arm.atom,
                    handler: clone_region(zir, arm.handler, val_map),
                });
            }
            let new_default = default_arm.map(|d| clone_region(zir, d, val_map));
            let start = zir.else_arm_pool.len() as u32;
            let len = new_arms.len() as u32;
            zir.else_arm_pool.extend(new_arms);
            NodeKind::ElseHandle {
                body: new_body,
                arms: IdSpan::new(start, len),
                default_arm: new_default,
            }
        }
        other => other,
    }
}

fn clone_node_into(
    zir: &mut ZirModule,
    old_nid: NodeId,
    target_rid: RegionId,
    val_map: &mut FastHashMap<ValueId, ValueId>,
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
    let old_inputs: Vec<ValueId> = zir.node_inputs(old_nid).unwrap_or(&[]).to_vec();
    let old_outputs: Vec<ValueId> = zir.node_outputs(old_nid).unwrap_or(&[]).to_vec();
    let new_kind = clone_node_kind(zir, old_kind, val_map);

    let in_start = zir.value_pool.len() as u32;
    let in_len = old_inputs.len() as u32;
    for v in old_inputs {
        zir.value_pool.push(val_map.get(&v).copied().unwrap_or(v));
    }
    let new_nid = zir.nodes.push(Node {
        region: target_rid,
        kind: new_kind,
        inputs: IdSpan::new(in_start, in_len),
        outputs: IdSpan::EMPTY,
    });
    zir.node_spans.push(old_span);

    let out_start = zir.value_pool.len() as u32;
    let out_len = old_outputs.len() as u32;
    for (idx, old_ovid) in old_outputs.iter().copied().enumerate() {
        let origin = ValueOrigin::NodeOutput {
            node: new_nid,
            index: idx as u32,
        };
        let new_ovid = clone_value_def(zir, old_ovid, target_rid, origin);
        val_map.insert(old_ovid, new_ovid);
        zir.value_pool.push(new_ovid);
    }
    if let Some(n) = zir.nodes.get_mut(new_nid) {
        n.outputs = IdSpan::new(out_start, out_len);
    }
    new_nid
}

fn clone_value_def(
    zir: &mut ZirModule,
    old_vid: ValueId,
    region: RegionId,
    origin: ValueOrigin,
) -> ValueId {
    let name = zir.values.get(old_vid).and_then(|d| d.name);
    let mut fact = zir
        .edge_facts
        .get(old_vid.index())
        .cloned()
        .unwrap_or_default();
    fact.alias = AliasClass::Unknown;
    let new_vid = zir.values.push(ValueDef {
        region,
        origin,
        name,
    });
    zir.edge_facts.push(fact);
    new_vid
}

pub(crate) use crate::ssa_o15b_fast::maybe_inline_leaf_calls;
