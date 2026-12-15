//! Exclusive intermediate-ownership verifier, pre-guard matcher, and zero-based
//! `0..<n` `for`-range scalarizer backing [`super::hoist`] (`Wave O24`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::{
    EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::inline_small_clone::{apply_subst_in_region_tree, push_child_regions};

use super::clone::{collect_subtree_regions, compute_subtree_uses, const_i64_of};
use super::hoist::{ArrayPushProducer, CountedStreamConsumer, find_sole_theta_only};
use super::hoist_consumer::match_counted_stream_consumer;
use super::role_scan::value_in_keypaths;
use super::simplify::set_node_input_at;

pub(super) fn collect_exclusive_consumers(
    module: &ZirModule,
    all_regions: &[RegionId],
    uses: &FastHashMap<ValueId, u32>,
    prod: &ArrayPushProducer,
    enable_horizontal: bool,
    pure_funcs: &[bool],
) -> Option<Vec<CountedStreamConsumer>> {
    if value_in_keypaths(module, prod.mid_val) {
        return None;
    }
    let reg = module.regions.get(prod.region)?;
    let mut consumers = Vec::new();
    let mut owned_cons_nodes: FastHashSet<NodeId> = FastHashSet::default();
    let mut owned_len_nodes: FastHashSet<NodeId> = FastHashSet::default();
    let mut owned_cmp_nodes: FastHashSet<NodeId> = FastHashSet::default();

    for &nid in &reg.nodes {
        if nid == prod.outer_node {
            continue;
        }
        if let Some(cons) =
            match_counted_stream_consumer(module, uses, prod.region, prod.mid_val, nid, pure_funcs)
        {
            if node_depends_on_in_region(module, prod.region, prod.outer_node, &cons) {
                return None;
            }
            owned_cons_nodes.insert(cons.outer_node);
            owned_len_nodes.insert(cons.pre_len_node);
            owned_cmp_nodes.insert(cons.pre_cmp_node);
            consumers.push(cons);
        }
    }
    if consumers.is_empty() || (!enable_horizontal && consumers.len() >= 2) {
        return None;
    }
    verify_mid_exclusively_owned(
        module,
        all_regions,
        prod.region,
        prod.mid_val,
        (&owned_cons_nodes, &owned_len_nodes, &owned_cmp_nodes),
    )
    .then_some(consumers)
}

fn node_depends_on_in_region(
    module: &ZirModule,
    rid: RegionId,
    forbidden_nid: NodeId,
    cons: &CountedStreamConsumer,
) -> bool {
    let mut work: Vec<ValueId> = cons.acc_slots.iter().map(|s| s.init_val).collect();
    work.extend_from_slice(&cons.captured_outer_vals);
    for &(_, ov) in &cons.invariant_param_map {
        work.push(ov);
    }
    let mut seen: FastHashSet<NodeId> = FastHashSet::default();
    while let Some(v) = work.pop() {
        let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(v).map(|d| d.origin)
        else {
            continue;
        };
        if node == forbidden_nid {
            return true;
        }
        if module.nodes.get(node).map(|n| n.region) == Some(rid) && seen.insert(node) {
            work.extend_from_slice(module.node_inputs(node).unwrap_or(&[]));
        }
    }
    false
}

fn verify_mid_exclusively_owned(
    module: &ZirModule,
    all_regions: &[RegionId],
    rid: RegionId,
    mid: ValueId,
    (owned_cons, owned_lens, owned_cmps): (
        &FastHashSet<NodeId>,
        &FastHashSet<NodeId>,
        &FastHashSet<NodeId>,
    ),
) -> bool {
    let mut cons_subregions: FastHashSet<RegionId> = FastHashSet::default();
    for &cn in owned_cons {
        if let Some(node) = module.nodes.get(cn) {
            let mut seeds = Vec::new();
            push_child_regions(module, node.kind, &mut seeds);
            for s in seeds {
                cons_subregions.extend(collect_subtree_regions(module, s));
            }
        }
    }
    let len_vals: FastHashSet<ValueId> = owned_lens
        .iter()
        .filter_map(|&n| module.node_outputs(n).and_then(|o| o.first()).copied())
        .collect();
    let cmp_vals: FastHashSet<ValueId> = owned_cmps
        .iter()
        .filter_map(|&n| module.node_outputs(n).and_then(|o| o.first()).copied())
        .collect();
    if len_vals.iter().any(|&v| value_in_keypaths(module, v))
        || cmp_vals.iter().any(|&v| value_in_keypaths(module, v))
    {
        return false;
    }
    for &crid in all_regions {
        if cons_subregions.contains(&crid) {
            continue;
        }
        let Some(creg) = module.regions.get(crid) else {
            continue;
        };
        if creg
            .results
            .iter()
            .any(|v| *v == mid || len_vals.contains(v) || cmp_vals.contains(v))
        {
            return false;
        }
        for &unid in &creg.nodes {
            if matches!(
                module.nodes.get(unid).map(|n| n.kind),
                Some(NodeKind::Return)
            ) {
                continue;
            }
            for (slot, &iv) in module.node_inputs(unid).unwrap_or(&[]).iter().enumerate() {
                let bad_mid = iv == mid
                    && (crid != rid || !(owned_cons.contains(&unid) || owned_lens.contains(&unid)));
                let bad_len = len_vals.contains(&iv)
                    && (crid != rid || !(owned_cons.contains(&unid) || owned_cmps.contains(&unid)));
                let bad_cmp = cmp_vals.contains(&iv)
                    && (crid != rid || !owned_cons.contains(&unid) || slot != 0);
                if bad_mid || bad_len || bad_cmp {
                    return false;
                }
            }
        }
    }
    true
}

pub(super) fn match_consumer_pre_guard(
    module: &ZirModule,
    rid: RegionId,
    mid: ValueId,
    pred_v: ValueId,
) -> Option<(NodeId, NodeId, ValueId)> {
    let ValueOrigin::NodeOutput {
        node: cmp_nid,
        index: 0,
    } = module.values.get(pred_v)?.origin
    else {
        return None;
    };
    if module.nodes.get(cmp_nid)?.region != rid {
        return None;
    }
    let cins = module.node_inputs(cmp_nid)?;
    if cins.len() != 2 {
        return None;
    }
    let len_v = match module.nodes.get(cmp_nid)?.kind {
        NodeKind::Prim(PrimOp::Lt) if const_i64_of(module, cins[0]) == Some(0) => cins[1],
        NodeKind::Prim(PrimOp::Gt) if const_i64_of(module, cins[1]) == Some(0) => cins[0],
        _ => return None,
    };
    let ValueOrigin::NodeOutput {
        node: len_nid,
        index: 0,
    } = module.values.get(len_v)?.origin
    else {
        return None;
    };
    let lnode = module.nodes.get(len_nid)?;
    (lnode.region == rid
        && lnode.kind == NodeKind::Prim(PrimOp::ArrayLen)
        && module.node_inputs(len_nid) == Some(&[mid]))
    .then_some((len_nid, cmp_nid, len_v))
}

pub(super) fn equal_init_vals(module: &ZirModule, a: ValueId, b: ValueId) -> bool {
    if a == b {
        return true;
    }
    let (
        Some(ValueOrigin::NodeOutput { node: na, .. }),
        Some(ValueOrigin::NodeOutput { node: nb, .. }),
    ) = (
        module.values.get(a).map(|d| d.origin),
        module.values.get(b).map(|d| d.origin),
    )
    else {
        return false;
    };
    match (
        module.nodes.get(na).map(|n| n.kind),
        module.nodes.get(nb).map(|n| n.kind),
    ) {
        (Some(NodeKind::Const(ca)), Some(NodeKind::Const(cb))) => {
            module.const_val(ca) == module.const_val(cb)
        }
        _ => false,
    }
}

pub(super) fn scalarize_zero_based_for_ranges(module: &mut ZirModule, root: RegionId) {
    let regions = collect_subtree_regions(module, root);
    let uses = compute_subtree_uses(module, &regions);
    let mut subst: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for &rid in &regions {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            let _ = try_scalarize_range_for(module, rid, nid, &uses, &mut subst);
        }
    }
    if !subst.is_empty() {
        apply_subst_in_region_tree(module, root, &subst);
    }
}

struct RangeScalarizeMatch {
    fi: usize,
    lo_v: ValueId,
    hi_v: ValueId,
    len_out: ValueId,
    rg_pairs: Vec<(ValueId, ValueId)>,
    carriers: [ValueId; 4],
}

fn find_scalarizable_range_slot(
    module: &ZirModule,
    rid: RegionId,
    gamma_nid: NodeId,
    uses: &FastHashMap<ValueId, u32>,
) -> Option<RangeScalarizeMatch> {
    let NodeKind::Gamma { branches } = module.nodes.get(gamma_nid)?.kind else {
        return None;
    };
    let &[br_zero, br_run] = module.gamma_branches(branches)? else {
        return None;
    };
    let g_ins = module.node_inputs(gamma_nid)?;
    let (theta_nid, tb) = find_sole_theta_only(module, br_run)?;
    let (zreg, rreg, tb_reg) = (
        module.regions.get(br_zero)?,
        module.regions.get(br_run)?,
        module.regions.get(tb)?,
    );
    let (t_ins, t_outs) = (
        module.node_inputs(theta_nid)?,
        module.node_outputs(theta_nid)?,
    );
    for (fi, &fv) in g_ins.get(1..)?.iter().enumerate() {
        let ValueOrigin::NodeOutput {
            node: rng_nid,
            index: 0,
        } = module.values.get(fv)?.origin
        else {
            continue;
        };
        if module.nodes.get(rng_nid)?.region != rid
            || module.nodes.get(rng_nid)?.kind
                != NodeKind::Prim(PrimOp::RangeMake { inclusive: false })
        {
            continue;
        }
        let &[lo_v, hi_v] = module.node_inputs(rng_nid)? else {
            continue;
        };
        if const_i64_of(module, lo_v) != Some(0) || uses.get(&fv).copied() != Some(2) {
            continue;
        }
        let (pz, pr) = (*zreg.params.get(fi)?, *rreg.params.get(fi)?);
        let Some(t_slot) = t_ins.iter().position(|&v| v == pr) else {
            continue;
        };
        let (src_p, tout_v) = (*tb_reg.params.get(t_slot)?, *t_outs.get(t_slot)?);
        if uses.get(&pz).copied().unwrap_or(0) != 0
            || uses.get(&pr).copied() != Some(1)
            || uses.get(&tout_v).copied().unwrap_or(0) != 0
            || tb_reg.results.get(1 + t_slot) != Some(&src_p)
        {
            continue;
        }
        let len_nid = module.regions.get(rid)?.nodes.iter().copied().find(|&n| {
            module.nodes.get(n).map(|x| x.kind) == Some(NodeKind::Prim(PrimOp::RangeLen))
                && module.node_inputs(n) == Some(&[fv])
        })?;
        let len_out = *module.node_outputs(len_nid)?.first()?;
        if range_len_guarded_exclusively(module, g_ins, (br_zero, br_run), len_out, uses).is_none()
        {
            continue;
        }
        return Some(RangeScalarizeMatch {
            fi,
            lo_v,
            hi_v,
            len_out,
            rg_pairs: collect_exclusive_range_gets(module, tb, src_p)?,
            carriers: [pz, pr, src_p, tout_v],
        });
    }
    None
}

fn range_len_guarded_exclusively(
    module: &ZirModule,
    g_ins: &[ValueId],
    (br_zero, br_run): (RegionId, RegionId),
    len_out: ValueId,
    uses: &FastHashMap<ValueId, u32>,
) -> Option<()> {
    let ValueOrigin::NodeOutput { node: pn, index: 0 } = module.values.get(*g_ins.first()?)?.origin
    else {
        return None;
    };
    let pred_ok = match (module.nodes.get(pn)?.kind, module.node_inputs(pn)?) {
        (NodeKind::Prim(PrimOp::Lt), &[a, b]) => const_i64_of(module, a) == Some(0) && b == len_out,
        (NodeKind::Prim(PrimOp::Gt), &[a, b]) => a == len_out && const_i64_of(module, b) == Some(0),
        _ => false,
    };
    let zreg = pred_ok.then(|| module.regions.get(br_zero)).flatten()?;
    let mut fwd = 0u32;
    for (k, &v) in g_ins[1..].iter().enumerate() {
        if v == len_out {
            if zreg
                .params
                .get(k)
                .is_none_or(|p| uses.get(p).copied().unwrap_or(0) != 0)
            {
                return None;
            }
            fwd += 1;
        }
    }
    let in_run = compute_subtree_uses(module, &collect_subtree_regions(module, br_run))
        .get(&len_out)
        .copied()
        .unwrap_or(0);
    (uses.get(&len_out).copied() == Some(1 + fwd + in_run)).then_some(())
}

pub(super) fn try_scalarize_range_for(
    module: &mut ZirModule,
    rid: RegionId,
    gamma_nid: NodeId,
    uses: &FastHashMap<ValueId, u32>,
    subst: &mut FastHashMap<ValueId, ValueId>,
) -> Option<()> {
    let m = find_scalarizable_range_slot(module, rid, gamma_nid, uses)?;
    subst.insert(m.len_out, m.hi_v);
    for (rg_out, idx_v) in m.rg_pairs {
        subst.insert(rg_out, idx_v);
    }
    set_node_input_at(module, gamma_nid, 1 + m.fi, m.lo_v);
    for vid in m.carriers {
        if let Some(f) = module.edge_fact_mut(vid) {
            *f = EdgeFact::typed(ZirType::Int);
        }
    }
    Some(())
}

pub(super) fn collect_exclusive_range_gets(
    module: &ZirModule,
    tb: RegionId,
    src_p: ValueId,
) -> Option<Vec<(ValueId, ValueId)>> {
    let mut out = Vec::new();
    for rid in collect_subtree_regions(module, tb) {
        let reg = module.regions.get(rid)?;
        for &nid in &reg.nodes {
            let kind = module.nodes.get(nid)?.kind;
            if matches!(kind, NodeKind::Return) {
                continue;
            }
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if !ins.contains(&src_p) {
                continue;
            }
            if kind == NodeKind::Prim(PrimOp::RangeGet) && ins.len() == 2 && ins[0] == src_p {
                out.push((*module.node_outputs(nid)?.first()?, ins[1]));
            } else {
                return None;
            }
        }
    }
    Some(out)
}

fn type_may_contain_atom(ty: &ZirType, target: Option<SymId>) -> bool {
    match ty {
        ZirType::Unknown | ZirType::Atom(None) => true,
        ZirType::Atom(Some(s)) => target.is_none_or(|t| t == *s),
        ZirType::Union(arms) => arms.iter().any(|a| type_may_contain_atom(a, target)),
        _ => false,
    }
}

pub(super) fn elem_type_cannot_trigger_else(
    module: &ZirModule,
    mid: ValueId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
) -> bool {
    let Some(ZirType::Array(elem_ty)) = module.edge_fact(mid).map(|f| &f.ty) else {
        return false;
    };
    if default_arm.is_some() {
        return !type_may_contain_atom(elem_ty, None);
    }
    module.else_arms(arms).is_some_and(|es| {
        es.iter()
            .all(|a| !type_may_contain_atom(elem_ty, Some(a.atom)))
    })
}

pub(super) fn verify_mid_inside_cons_body(
    module: &ZirModule,
    cons_body: RegionId,
    mid_aliases: &FastHashSet<ValueId>,
    allowed_get_nodes: &FastHashSet<NodeId>,
) -> bool {
    let mut aliases = mid_aliases.clone();
    let sub_regions = collect_subtree_regions(module, cons_body);
    for &rid in &sub_regions {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(NodeKind::Gamma { branches }) = module.nodes.get(nid).map(|n| n.kind) {
                    let ins = module.node_inputs(nid).unwrap_or(&[]);
                    for (fi, &iv) in ins.iter().skip(1).enumerate() {
                        if aliases.contains(&iv) {
                            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                                if let Some(&bp) =
                                    module.regions.get(br).and_then(|r| r.params.get(fi))
                                {
                                    aliases.insert(bp);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    for &rid in &sub_regions {
        let Some(reg) = module.regions.get(rid) else {
            return false;
        };
        for &nid in &reg.nodes {
            if allowed_get_nodes.contains(&nid) {
                continue;
            }
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            if matches!(kind, NodeKind::Return) {
                continue;
            }
            for (slot, &iv) in module.node_inputs(nid).unwrap_or(&[]).iter().enumerate() {
                if aliases.contains(&iv)
                    && !matches!(
                        (kind, slot),
                        (NodeKind::Prim(PrimOp::ArrayLen), 0) | (NodeKind::Gamma { .. }, 1..)
                    )
                {
                    return false;
                }
            }
        }
    }
    true
}
