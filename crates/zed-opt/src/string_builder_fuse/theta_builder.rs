//! `Theta` loop-carried string/bytes builder fusion (`acc' = acc ++ chunk`).
//!
//! Recognizes uniquely owned (`RC == 1`) loop-carried `Utf8String` accumulators
//! (both direct `Theta` and `Gamma`-guarded `Theta`, across straight-line and
//! `Gamma`-branched appends) and lowers them to amortized `O(n)` `ArrayPush`
//! accumulation on `[Utf8String]` followed by a single exact-size `StrJoin(..., "")`
//! pass after the loop.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ConstId, ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType,
};

use super::chain::insert_nodes_before;
use super::{
    StringBuilderFuseReport, alloc_1out_node, is_empty_str_const, is_str_concat_node, is_str_val,
    neutralize_node, unwrap_gamma_param,
};
use crate::wave_o8_util::{push_child_regions, push_value_pool, rewrite_uses_in_region_tree};

/// Recognized `Theta` string-builder candidate in an enclosing region.
struct ThetaBuilderPlan {
    outer_node: NodeId,
    guard_branches: Option<(RegionId, RegionId)>,
    theta_node: NodeId,
    theta_body: RegionId,
    slot: usize,
    outer_out_idx: usize,
    init_str: ValueId,
}

/// Scans `enclosing` and lowers every eligible `Theta` string-builder loop to
/// amortized `O(n)` `[Utf8String]` `ArrayPush` + single post-loop `StrJoin`.
pub(super) fn fuse_theta_builders_in_region(
    module: &mut ZirModule,
    enclosing: RegionId,
    gamma_parents: &FastHashMap<RegionId, NodeId>,
    report: &mut StringBuilderFuseReport,
) {
    let nodes = module
        .regions
        .get(enclosing)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    for nid in nodes {
        while let Some(plan) = find_theta_builder_plan(module, nid) {
            if apply_theta_builder_plan(module, enclosing, gamma_parents, &plan).is_some() {
                report.theta_builders_fused += 1;
            } else {
                break;
            }
        }
    }
}

fn find_theta_builder_plan(module: &ZirModule, nid: NodeId) -> Option<ThetaBuilderPlan> {
    match module.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Theta { body }) => find_slot_in_theta(module, nid, None, nid, body),
        Some(NodeKind::Gamma { branches }) => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            if brs.len() != 2 {
                return None;
            }
            let (f_br, t_br) = (brs[0], brs[1]);
            let t_nodes = module
                .regions
                .get(t_br)
                .map_or(&[][..], |r| r.nodes.as_slice());
            let (theta_nid, body) = t_nodes.iter().find_map(|&tn| {
                module.nodes.get(tn).and_then(|n| match n.kind {
                    NodeKind::Theta { body } => Some((tn, body)),
                    _ => None,
                })
            })?;
            find_slot_in_theta(module, nid, Some((f_br, t_br)), theta_nid, body)
        }
        _ => None,
    }
}

fn find_slot_in_theta(
    module: &ZirModule,
    outer_node: NodeId,
    guard_branches: Option<(RegionId, RegionId)>,
    theta_node: NodeId,
    theta_body: RegionId,
) -> Option<ThetaBuilderPlan> {
    let t_ins = module.node_inputs(theta_node).unwrap_or(&[]);
    let t_outs = module.node_outputs(theta_node).unwrap_or(&[]);
    let breg = module.regions.get(theta_body)?;
    if breg.params.len() != t_ins.len() || breg.results.len() != t_ins.len() + 1 {
        return None;
    }
    for (slot, &init_str) in t_ins.iter().enumerate() {
        if !is_str_val(module, init_str) {
            continue;
        }
        let acc_param = breg.params[slot];
        let acc_res = breg.results[slot + 1];
        if !verify_append_only_str(module, theta_body, acc_param, acc_res) {
            continue;
        }
        let outer_out_idx = if outer_node == theta_node {
            slot
        } else {
            let (f_br, t_br) = guard_branches?;
            let t_res = module.regions.get(t_br)?.results.as_slice();
            let f_res = module.regions.get(f_br)?.results.as_slice();
            let idx = t_res.iter().position(|&v| v == t_outs[slot])?;
            if f_res.get(idx).copied() != Some(init_str) {
                continue;
            }
            idx
        };
        return Some(ThetaBuilderPlan {
            outer_node,
            guard_branches,
            theta_node,
            theta_body,
            slot,
            outer_out_idx,
            init_str,
        });
    }
    None
}

fn verify_append_only_str(
    module: &ZirModule,
    region: RegionId,
    acc_param: ValueId,
    acc_res: ValueId,
) -> bool {
    let mut tracked = FastHashSet::default();
    tracked.insert(acc_param);
    verify_str_region(module, region, &mut tracked, acc_res).is_some_and(|c| c > 0)
}

fn verify_str_region(
    module: &ZirModule,
    region: RegionId,
    tracked: &mut FastHashSet<ValueId>,
    acc_res: ValueId,
) -> Option<u32> {
    let mut appends = 0_u32;
    let nodes = module
        .regions
        .get(region)
        .map_or(&[][..], |r| r.nodes.as_slice());
    for &nid in nodes {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        let uses_tracked = ins.iter().any(|v| tracked.contains(v));
        if is_str_concat_node(module, nid)
            && tracked.contains(&ins[0])
            && !tracked.contains(&ins[1])
        {
            tracked.insert(outs[0]);
            appends = appends.saturating_add(1);
            continue;
        }
        match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Gamma { .. }) if uses_tracked => return None,
            Some(NodeKind::Gamma { branches }) => {
                let (c, out_idx) = verify_str_gamma(module, branches, tracked)?;
                appends = appends.saturating_add(c);
                if let Some(ri) = out_idx
                    && let Some(&ov) = outs.get(ri)
                {
                    tracked.insert(ov);
                }
            }
            _ if uses_tracked => return None,
            _ => {}
        }
    }
    tracked.contains(&acc_res).then_some(appends)
}

fn verify_str_gamma(
    module: &ZirModule,
    branches: zed_zir::IdSpan,
    outer_tracked: &FastHashSet<ValueId>,
) -> Option<(u32, Option<usize>)> {
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    let mut total = 0_u32;
    let mut out_idx: Option<usize> = None;
    for &br in brs {
        let bres = module
            .regions
            .get(br)
            .map_or(&[][..], |r| r.results.as_slice());
        let mut br_hit = None;
        for (ri, &rv) in bres.iter().enumerate() {
            if outer_tracked.contains(&rv) {
                br_hit = Some(ri);
                break;
            }
            let mut local = outer_tracked.clone();
            if let Some(c) = verify_str_region(module, br, &mut local, rv)
                && c > 0
            {
                total = total.saturating_add(c);
                br_hit = Some(ri);
                break;
            }
        }
        match (br_hit, out_idx) {
            (Some(ri), None) => out_idx = Some(ri),
            (Some(ri), Some(prev)) if ri == prev => {}
            (None, None) => {
                if region_uses_any(module, br, outer_tracked) {
                    return None;
                }
            }
            _ => return None,
        }
    }
    Some((total, out_idx))
}

fn region_uses_any(module: &ZirModule, root: RegionId, targets: &FastHashSet<ValueId>) -> bool {
    let mut stack = vec![(root, false)];
    while let Some((rid, _)) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        if reg.results.iter().any(|v| targets.contains(v)) {
            return true;
        }
        for &nid in &reg.nodes {
            if module
                .node_inputs(nid)
                .is_some_and(|ins| ins.iter().any(|v| targets.contains(v)))
            {
                return true;
            }
            if let Some(n) = module.nodes.get(nid) {
                push_child_regions(module, n.kind, false, &mut stack);
            }
        }
    }
    false
}

fn apply_theta_builder_plan(
    module: &mut ZirModule,
    enclosing: RegionId,
    gamma_parents: &FastHashMap<RegionId, NodeId>,
    plan: &ThetaBuilderPlan,
) -> Option<()> {
    let arr_ty = ZirType::Array(Box::new(ZirType::Str));
    let unwrapped_init = unwrap_gamma_param(module, gamma_parents, plan.init_str);
    let init_elems: Vec<ValueId> = if is_empty_str_const(module, unwrapped_init) {
        Vec::new()
    } else {
        vec![plan.init_str]
    };
    let (init_arr_nid, init_arr_val) = alloc_1out_node(
        module,
        enclosing,
        NodeKind::Prim(PrimOp::ArrayMake),
        &init_elems,
        arr_ty.clone(),
    );
    insert_nodes_before(module, enclosing, plan.outer_node, &[init_arr_nid]);

    // Update Theta input slot -> init_arr_val.
    let mut t_ins = module.node_inputs(plan.theta_node).unwrap_or(&[]).to_vec();
    t_ins[plan.slot] = init_arr_val;
    let in_span = push_value_pool(module, &t_ins);
    if let Some(n) = module.nodes.get_mut(plan.theta_node) {
        n.inputs = in_span;
    }

    // Rewrite body while `acc_param` still carries `ZirType::Str` so `is_str_concat_node` matches.
    let acc_param = module.regions.get(plan.theta_body)?.params[plan.slot];
    let theta_out = module.node_outputs(plan.theta_node).unwrap_or(&[])[plan.slot];
    let unit_cid = module.consts.push(ConstVal::Unit);
    let mut vmap: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    vmap.insert(acc_param, acc_param);
    rewrite_str_body(module, plan.theta_body, &mut vmap, &arr_ty, unit_cid)?;

    // Now retype Theta body param & Theta output to [Utf8String].
    set_val_ty(module, acc_param, arr_ty.clone());
    set_val_ty(module, theta_out, arr_ty.clone());

    // Update Theta body result slot -> mapped chunks result.
    let old_res = module.regions.get(plan.theta_body)?.results[plan.slot + 1];
    let new_res = vmap.get(&old_res).copied().unwrap_or(old_res);
    if let Some(r) = module.regions.get_mut(plan.theta_body) {
        r.results[plan.slot + 1] = new_res;
    }

    let chunks_out = if let Some((f_br, _)) = plan.guard_branches {
        if let Some(r) = module.regions.get_mut(f_br) {
            r.results[plan.outer_out_idx] = init_arr_val;
        }
        let g_out = module.node_outputs(plan.outer_node).unwrap_or(&[])[plan.outer_out_idx];
        set_val_ty(module, g_out, arr_ty);
        g_out
    } else {
        theta_out
    };

    // Materialize final Utf8String via one StrJoin(chunks_out, "") right after outer_node.
    emit_post_loop_join(module, enclosing, plan.outer_node, chunks_out);
    Some(())
}

fn emit_post_loop_join(
    module: &mut ZirModule,
    enclosing: RegionId,
    outer_node: NodeId,
    chunks_out: ValueId,
) {
    let empty_cid = module.consts.push(ConstVal::Str(String::new()));
    let (sep_nid, sep_val) = alloc_1out_node(
        module,
        enclosing,
        NodeKind::Const(empty_cid),
        &[],
        ZirType::Str,
    );
    let (join_nid, join_val) = alloc_1out_node(
        module,
        enclosing,
        NodeKind::Prim(PrimOp::StrJoin),
        &[chunks_out, sep_val],
        ZirType::Str,
    );
    // Rewrite existing uses of chunks_out BEFORE inserting join_nid so join_nid keeps chunks_out.
    rewrite_uses_in_region_tree(module, enclosing, chunks_out, join_val);
    insert_nodes_after(module, enclosing, outer_node, &[sep_nid, join_nid]);
}

fn rewrite_str_body(
    module: &mut ZirModule,
    rid: RegionId,
    vmap: &mut FastHashMap<ValueId, ValueId>,
    arr_ty: &ZirType,
    unit_cid: ConstId,
) -> Option<()> {
    let orig_nodes = module
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    if let Some(r) = module.regions.get_mut(rid) {
        r.nodes.clear();
    }
    for nid in orig_nodes {
        let ins = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        if is_str_concat_node(module, nid)
            && let Some(&cur_arr) = vmap.get(&ins[0])
        {
            let chunk = ins[1];
            let next_arr = if is_empty_str_const(module, chunk) {
                cur_arr
            } else {
                let (pn, pv) = alloc_1out_node(
                    module,
                    rid,
                    NodeKind::Prim(PrimOp::ArrayPush),
                    &[cur_arr, chunk],
                    arr_ty.clone(),
                );
                push_node(module, rid, pn);
                pv
            };
            neutralize_node(module, nid, unit_cid);
            push_node(module, rid, nid);
            vmap.insert(outs[0], next_arr);
            continue;
        }
        if let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) {
            let brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let mut hit_out: Option<usize> = None;
            for &br in &brs {
                let mut local = vmap.clone();
                rewrite_str_body(module, br, &mut local, arr_ty, unit_cid)?;
                let bres = module
                    .regions
                    .get(br)
                    .map_or_else(Vec::new, |r| r.results.clone());
                for (ri, &rv) in bres.iter().enumerate() {
                    if let Some(&mapped) = local.get(&rv) {
                        if let Some(r) = module.regions.get_mut(br) {
                            r.results[ri] = mapped;
                        }
                        hit_out = Some(ri);
                    }
                }
            }
            if let Some(ri) = hit_out
                && let Some(&ov) = outs.get(ri)
            {
                set_val_ty(module, ov, arr_ty.clone());
                vmap.insert(ov, ov);
            }
        }
        push_node(module, rid, nid);
    }
    Some(())
}

fn push_node(module: &mut ZirModule, rid: RegionId, nid: NodeId) {
    if let Some(r) = module.regions.get_mut(rid) {
        r.nodes.push(nid);
    }
}

fn set_val_ty(module: &mut ZirModule, vid: ValueId, ty: ZirType) {
    if let Some(ef) = module.edge_facts.get_mut(vid.index()) {
        *ef = EdgeFact::typed(ty);
    }
}

fn insert_nodes_after(module: &mut ZirModule, rid: RegionId, anchor: NodeId, new_nodes: &[NodeId]) {
    if let Some(r) = module.regions.get_mut(rid) {
        let pos = r
            .nodes
            .iter()
            .position(|&n| n == anchor)
            .map_or(r.nodes.len(), |i| i + 1);
        r.nodes.splice(pos..pos, new_nodes.iter().copied());
    }
}
