//! Counted `0..<hi` indexable-producer deforestation (`Wave O24`).
//!
//! Eliminates unconditional `for i in 0..<hi { elem(i) }` `ArrayPush` loops
//! when the produced array `mid` is exclusively read via `ArrayLen(mid)` and
//! bounds-handled `ArrayGet(mid, idx)` (e.g., 2-input zipped pipelines such as
//! `zip_dot(make_a(n), make_b(n))`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule, ZirType,
};

use crate::inline_small_clone::{apply_subst_in_region_tree, push_child_regions};

use super::clone::{
    clone_region_nodes_full, clone_single_node_full, collect_subtree_regions, const_i64_of,
    handler_is_param_free, insert_nodes_before, sanitize_cloned_fact, topo_reorder_region_nodes,
};
use super::hoist::{ArrayPushProducer, subtree_is_pure_no_load_param, subtree_may_fail};
use super::hoist_parfold_emit::{
    alloc_passthrough_branch, emit_binop_in, emit_const_in, emit_gamma_2way,
};
use super::role_scan::value_in_keypaths;

struct IndexableProducer {
    prod: ArrayPushProducer,
    hi_val: ValueId,
    iv_param: ValueId,
    elem_val: ValueId,
    elem_nodes: Vec<NodeId>,
    elem_fact: EdgeFact,
}

enum MidReadUse {
    Len(RegionId, NodeId, ValueId),
    ElseGet(RegionId, NodeId, ValueId, RegionId, ValueId, Box<EdgeFact>),
}

/// Attempts to deforest an unconditional `0..<hi` `ArrayPushProducer` whose
/// output is exclusively consumed by `ArrayLen` and `ElseHandle(ArrayGet)`.
pub(super) fn try_deforest_indexable_producer(
    module: &mut ZirModule,
    root: RegionId,
    all_regions: &[RegionId],
    uses: &FastHashMap<ValueId, u32>,
    prod: ArrayPushProducer,
    pure_funcs: &[bool],
) -> bool {
    match_indexable_producer(module, uses, prod, pure_funcs)
        .and_then(|ip| {
            let reads = collect_exclusive_len_get_reads(module, all_regions, ip.prod.mid_val)?;
            rewrite_indexable_producer(module, root, &ip, &reads)
        })
        .is_some()
}

fn match_indexable_producer(
    module: &ZirModule,
    uses: &FastHashMap<ValueId, u32>,
    prod: ArrayPushProducer,
    pure_funcs: &[bool],
) -> Option<IndexableProducer> {
    let outs = module.node_outputs(prod.outer_node)?;
    if !prod.is_source_free_or_range
        || outs
            .iter()
            .any(|&ov| ov != prod.mid_val && uses.get(&ov).copied().unwrap_or(0) != 0)
    {
        return None;
    }
    let g = prod.guarded.as_ref()?;
    let hi_val = match module.nodes.get(g.gamma_nid)?.kind {
        NodeKind::Gamma { branches }
            if module.gamma_branches(branches) == Some(&[g.br_zero, g.br_run]) =>
        {
            match_gt_zero_bound(module, *module.node_inputs(g.gamma_nid)?.first()?)?
        }
        _ => return None,
    };
    let breg = module.regions.get(prod.prod_body)?;
    let ValueOrigin::NodeOutput { node: pn, index: 0 } = module
        .values
        .get(*breg.results.get(1 + prod.theta_arr_slot)?)?
        .origin
    else {
        return None;
    };
    let elem_val = module
        .nodes
        .get(pn)
        .filter(|n| n.kind == NodeKind::Prim(PrimOp::ArrayPush) && n.region == prod.prod_body)
        .and_then(|_| module.node_inputs(pn)?.get(1).copied())?;
    let iv_param = find_counted_iv_slot(module, &prod, g.br_run, g.gamma_nid, hi_val)
        .and_then(|iv_slot| breg.params.get(iv_slot).copied())?;
    let elem_nodes = collect_elem_slice_in_body(
        module,
        (prod.prod_body, [g.br_zero, g.br_run]),
        (elem_val, iv_param),
        &breg.params,
        pure_funcs,
    )?;
    let elem_fact = sanitize_cloned_fact(module.edge_fact(elem_val));
    Some(IndexableProducer {
        prod,
        hi_val,
        iv_param,
        elem_val,
        elem_nodes,
        elem_fact,
    })
}

fn match_gt_zero_bound(module: &ZirModule, pred: ValueId) -> Option<ValueId> {
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(pred)?.origin else {
        return None;
    };
    match (
        module.nodes.get(node).map(|n| n.kind),
        module.node_inputs(node),
    ) {
        (Some(NodeKind::Prim(PrimOp::Lt)), Some(&[a, b])) if const_i64_of(module, a) == Some(0) => {
            Some(b)
        }
        (Some(NodeKind::Prim(PrimOp::Gt)), Some(&[a, b])) if const_i64_of(module, b) == Some(0) => {
            Some(a)
        }
        _ => None,
    }
}

fn resolve_branch_val(
    module: &ZirModule,
    br_run: RegionId,
    gamma_nid: NodeId,
    v: ValueId,
) -> ValueId {
    let g_fwd = module
        .node_inputs(gamma_nid)
        .and_then(|i| i.get(1..))
        .unwrap_or(&[]);
    module
        .regions
        .get(br_run)
        .and_then(|r| r.params.iter().position(|&p| p == v))
        .and_then(|fi| g_fwd.get(fi).copied())
        .unwrap_or(v)
}

fn find_counted_iv_slot(
    module: &ZirModule,
    prod: &ArrayPushProducer,
    br_run: RegionId,
    gamma_nid: NodeId,
    hi_val: ValueId,
) -> Option<usize> {
    let (t_ins, breg, cont_val) = module
        .node_inputs(prod.prod_theta)
        .zip(module.regions.get(prod.prod_body))
        .and_then(|(ti, br)| br.results.first().copied().map(|c| (ti, br, c)))?;
    let mut hi_aliases: FastHashSet<ValueId> = [hi_val].into_iter().collect();
    for (s, &tin) in t_ins.iter().enumerate() {
        if resolve_branch_val(module, br_run, gamma_nid, tin) == hi_val
            && let Some(&bp) = breg.params.get(s)
        {
            hi_aliases.insert(bp);
        }
    }
    for (slot, &tin) in t_ins.iter().enumerate() {
        if slot == prod.theta_arr_slot {
            continue;
        }
        let init = resolve_branch_val(module, br_run, gamma_nid, tin);
        if const_i64_of(module, init) != Some(0) {
            continue;
        }
        let Some((&iv_p, &iv_next)) = breg.params.get(slot).zip(breg.results.get(1 + slot)) else {
            continue;
        };
        if is_iv_plus_one(module, iv_p, iv_next)
            && is_lt_hi(module, cont_val, iv_p, iv_next, &hi_aliases)
        {
            return Some(slot);
        }
    }
    None
}

fn is_iv_plus_one(module: &ZirModule, iv_p: ValueId, next_v: ValueId) -> bool {
    matches!(module.values.get(next_v).map(|d| d.origin), Some(ValueOrigin::NodeOutput { node, index: 0 })
        if module.nodes.get(node).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::Add))
            && matches!(module.node_inputs(node), Some(&[a, b])
                if (a == iv_p && const_i64_of(module, b) == Some(1))
                    || (b == iv_p && const_i64_of(module, a) == Some(1))))
}

fn is_lt_hi(
    module: &ZirModule,
    cont: ValueId,
    iv_p: ValueId,
    next_v: ValueId,
    hi_aliases: &FastHashSet<ValueId>,
) -> bool {
    let Some(ValueOrigin::NodeOutput { node, index: 0 }) =
        module.values.get(cont).map(|d| d.origin)
    else {
        return false;
    };
    let same_next = |v: ValueId| v == next_v || is_iv_plus_one(module, iv_p, v);
    match (
        module.nodes.get(node).map(|n| n.kind),
        module.node_inputs(node),
    ) {
        (Some(NodeKind::Prim(PrimOp::Lt)), Some(&[a, b])) => {
            same_next(a) && hi_aliases.contains(&b)
        }
        (Some(NodeKind::Prim(PrimOp::Gt)), Some(&[a, b])) => {
            hi_aliases.contains(&a) && same_next(b)
        }
        _ => false,
    }
}

fn collect_elem_slice_in_body(
    module: &ZirModule,
    (body, dead_regs): (RegionId, [RegionId; 2]),
    (elem_val, iv_param): (ValueId, ValueId),
    all_body_params: &[ValueId],
    pure_funcs: &[bool],
) -> Option<Vec<NodeId>> {
    let forbidden: FastHashSet<ValueId> = all_body_params
        .iter()
        .copied()
        .filter(|&p| p != iv_param)
        .collect();
    let (mut need, mut visited_vals) = (FastHashSet::default(), FastHashSet::default());
    let mut work = vec![elem_val];
    while let Some(v) = work.pop() {
        if !visited_vals.insert(v) {
            continue;
        }
        if forbidden.contains(&v)
            || module
                .values
                .get(v)
                .is_some_and(|d| dead_regs.contains(&d.region))
        {
            return None;
        }
        if v == iv_param {
            continue;
        }
        let Some((node, nd)) = module.values.get(v).and_then(|d| match d.origin {
            ValueOrigin::NodeOutput { node, .. } => module
                .nodes
                .get(node)
                .filter(|nd| nd.region == body)
                .map(|nd| (node, nd)),
            _ => None,
        }) else {
            continue;
        };
        if need.insert(node) {
            work.extend_from_slice(module.node_inputs(node).unwrap_or(&[]));
            let mut sub_regs = Vec::new();
            push_child_regions(module, nd.kind, &mut sub_regs);
            for sr in sub_regs {
                if !subtree_is_pure_no_load_param(module, sr, pure_funcs) {
                    return None;
                }
                for r in collect_subtree_regions(module, sr) {
                    if let Some(reg) = module.regions.get(r) {
                        for &cn in &reg.nodes {
                            work.extend_from_slice(module.node_inputs(cn).unwrap_or(&[]));
                        }
                        work.extend_from_slice(&reg.results);
                    }
                }
            }
        }
    }
    (!subtree_may_fail(module, body, None, Some(&need))).then(|| {
        let nodes = module.regions.get(body).map_or(&[][..], |r| &r.nodes[..]);
        nodes.iter().copied().filter(|n| need.contains(n)).collect()
    })
}

fn collect_exclusive_len_get_reads(
    module: &ZirModule,
    all_regions: &[RegionId],
    mid: ValueId,
) -> Option<Vec<MidReadUse>> {
    if value_in_keypaths(module, mid) {
        return None;
    }
    let mut reads = Vec::new();
    let mut skip_regions: FastHashSet<RegionId> = FastHashSet::default();
    for (rid, reg) in all_regions
        .iter()
        .filter_map(|&r| Some((r, module.regions.get(r)?)))
    {
        if reg.results.contains(&mid) {
            return None;
        }
        for &nid in &reg.nodes {
            if let Some(NodeKind::ElseHandle {
                body,
                arms,
                default_arm: None,
            }) = module.nodes.get(nid).map(|nd| nd.kind)
                && let Some((idx_val, fb)) = match_else_array_get(module, body, arms, mid)
                && let Some(out) = module.node_outputs(nid).and_then(|o| o.first().copied())
            {
                skip_regions.insert(body);
                let out_fact = sanitize_cloned_fact(module.edge_fact(out));
                reads.push(MidReadUse::ElseGet(
                    rid,
                    nid,
                    idx_val,
                    fb,
                    out,
                    Box::new(out_fact),
                ));
            }
        }
    }
    for (rid, reg) in all_regions
        .iter()
        .filter(|r| !skip_regions.contains(*r))
        .filter_map(|&r| Some((r, module.regions.get(r)?)))
    {
        for (nid, kind) in reg
            .nodes
            .iter()
            .filter_map(|&n| Some((n, module.nodes.get(n)?.kind)))
        {
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if !ins.contains(&mid) {
                continue;
            }
            if kind == NodeKind::Prim(PrimOp::ArrayLen) && ins == [mid] {
                reads.push(MidReadUse::Len(
                    rid,
                    nid,
                    module.node_outputs(nid).and_then(|o| o.first().copied())?,
                ));
            } else {
                return None;
            }
        }
    }
    (!reads.is_empty()).then_some(reads)
}

fn match_else_array_get(
    module: &ZirModule,
    body: RegionId,
    arms: IdSpan,
    mid: ValueId,
) -> Option<(ValueId, RegionId)> {
    let (handler, breg) = module
        .else_arms(arms)
        .filter(|a| a.len() == 1)
        .map(|a| a[0].handler)
        .zip(module.regions.get(body))?;
    if !handler_is_param_free(module, handler) {
        return None;
    }
    let mut found = None;
    for &nid in &breg.nodes {
        if module.nodes.get(nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::ArrayGet)) {
            return None;
        }
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        if found.is_some()
            || ins.len() != 2
            || ins[0] != mid
            || !module
                .edge_fact(ins[1])
                .is_some_and(|f| f.ty == ZirType::Int)
        {
            return None;
        }
        found = module
            .node_outputs(nid)
            .and_then(|o| o.first().copied())
            .map(|o| (ins[1], o));
    }
    found
        .filter(|&(_, get_out)| breg.results.len() == 1 && breg.results[0] == get_out)
        .map(|(idx_val, _)| (idx_val, handler))
}

fn rewrite_indexable_producer(
    module: &mut ZirModule,
    root: RegionId,
    ip: &IndexableProducer,
    reads: &[MidReadUse],
) -> Option<()> {
    let prod_rid = ip.prod.region;
    let (z_n, z_v) = emit_const_in(module, prod_rid, ConstVal::Int(Int::from(0)), ZirType::Int);
    let (cmp_n, cmp_v) = emit_binop_in(module, prod_rid, PrimOp::Lt, z_v, ip.hi_val, ZirType::Bool);
    let (br_f, br_t) = (
        alloc_passthrough_branch(module, &[z_v]),
        alloc_passthrough_branch(module, &[ip.hi_val]),
    );
    let int_f = [EdgeFact::typed(ZirType::Int)];
    let (len_n, len_outs) = emit_gamma_2way(module, prod_rid, cmp_v, &[], br_f, br_t, &int_f);
    let len_v = len_outs[0];
    insert_nodes_before(module, prod_rid, ip.prod.outer_node, &[z_n, cmp_n, len_n]);
    let mut subst: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut dead_by_reg: FastHashMap<RegionId, FastHashSet<NodeId>> = FastHashMap::default();
    dead_by_reg
        .entry(prod_rid)
        .or_default()
        .extend([ip.prod.outer_node, ip.prod.init_arr_node]);

    for r in reads {
        match r {
            MidReadUse::Len(region, nid, out) => {
                subst.insert(*out, len_v);
                dead_by_reg.entry(*region).or_default().insert(*nid);
            }
            MidReadUse::ElseGet(region, else_nid, idx_val, fallback_reg, out, out_fact) => {
                let rep = emit_checked_elem_read(
                    module,
                    *region,
                    *else_nid,
                    *idx_val,
                    len_v,
                    *fallback_reg,
                    ip,
                    (**out_fact).clone(),
                )?;
                subst.insert(*out, rep);
                dead_by_reg.entry(*region).or_default().insert(*else_nid);
            }
        }
    }
    for (&rid, dead) in &dead_by_reg {
        if let Some(reg) = module.regions.get_mut(rid) {
            reg.nodes.retain(|n| !dead.contains(n));
        }
    }
    apply_subst_in_region_tree(module, root, &subst);
    for rid in dead_by_reg.into_keys() {
        topo_reorder_region_nodes(module, rid);
    }
    Some(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits bounds-checked element computation replacing one ElseHandle(ArrayGet)"
)]
fn emit_checked_elem_read(
    module: &mut ZirModule,
    rid: RegionId,
    else_nid: NodeId,
    idx_val: ValueId,
    len_v: ValueId,
    fallback_reg: RegionId,
    ip: &IndexableProducer,
    out_fact: EdgeFact,
) -> Option<ValueId> {
    let (z_n, z_v) = emit_const_in(module, rid, ConstVal::Int(Int::from(0)), ZirType::Int);
    let (ge_n, ge_v) = emit_binop_in(module, rid, PrimOp::Ge, idx_val, z_v, ZirType::Bool);
    let (lt_n, lt_v) = emit_binop_in(module, rid, PrimOp::Lt, idx_val, len_v, ZirType::Bool);
    let (inb_n, inb_v) = emit_binop_in(module, rid, PrimOp::And, ge_v, lt_v, ZirType::Bool);
    let br_f = alloc_passthrough_branch(module, &[]);
    let mut fb_map = FastHashMap::default();
    let (fb_nodes, fb_res) =
        clone_region_nodes_full(module, fallback_reg, br_f, false, &[], &mut fb_map)?;
    if let Some(rf) = module.regions.get_mut(br_f) {
        (rf.nodes, rf.results) = (fb_nodes, fb_res);
    }
    let br_t = alloc_passthrough_branch(module, &[]);
    let mut elem_map: FastHashMap<ValueId, ValueId> =
        [(ip.iv_param, idx_val)].into_iter().collect();
    let mut t_nodes = Vec::with_capacity(ip.elem_nodes.len());
    for &sn in &ip.elem_nodes {
        t_nodes.push(clone_single_node_full(module, sn, br_t, &mut elem_map)?);
    }
    let mapped_elem = elem_map.get(&ip.elem_val).copied().unwrap_or(ip.elem_val);
    if let Some(rt) = module.regions.get_mut(br_t) {
        (rt.nodes, rt.results) = (t_nodes, vec![mapped_elem]);
    }

    let fact = if out_fact.ty == ZirType::Unknown {
        ip.elem_fact.clone()
    } else {
        out_fact
    };
    let (g_n, g_outs) = emit_gamma_2way(module, rid, inb_v, &[], br_f, br_t, &[fact]);
    insert_nodes_before(module, rid, else_nid, &[z_n, ge_n, lt_n, inb_n, g_n]);
    Some(g_outs[0])
}
