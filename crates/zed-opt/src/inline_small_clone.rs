//! Region cloning, edge substitution, and tuple/record projection folding
//! helpers for [`crate::inline_small`] (`Wave O12`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, Node, NodeId, NodeKind, PrimOp, Region, RegionId, RegionKind,
    ValueDef, ValueId, ValueOrigin, ZirModule,
};

use crate::inline_small::InlineSmallStats;
use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;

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
            out.extend(default_arm);
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}

pub(crate) fn alloc_value_pub(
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

fn clone_single_node(
    module: &mut ZirModule,
    src_nid: NodeId,
    dst_rid: RegionId,
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> Option<NodeId> {
    let src_node = *module.nodes.get(src_nid)?;
    let span = module.node_span(src_nid).unwrap_or(Span::synthetic());
    let src_in: Vec<ValueId> = module.node_inputs(src_nid).unwrap_or(&[]).to_vec();
    let src_out: Vec<ValueId> = module.node_outputs(src_nid).unwrap_or(&[]).to_vec();

    let new_kind = match src_node.kind {
        NodeKind::Gamma { branches } => {
            let brs: Vec<RegionId> = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
            let mut new_brs = Vec::with_capacity(brs.len());
            for br_rid in brs {
                new_brs.push(clone_gamma_branch(module, br_rid, val_map)?);
            }
            let start = module.region_pool.len() as u32;
            module.region_pool.extend_from_slice(&new_brs);
            NodeKind::Gamma {
                branches: IdSpan::new(start, new_brs.len() as u32),
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => crate::inline_small_else::clone_else_handle(module, body, arms, default_arm, val_map)?,
        other => other,
    };

    let in_start = module.value_pool.len() as u32;
    for v in src_in {
        module
            .value_pool
            .push(val_map.get(&v).copied().unwrap_or(v));
    }
    let in_span = IdSpan::new(in_start, (module.value_pool.len() as u32) - in_start);

    let new_nid = module.nodes.push(Node {
        region: dst_rid,
        kind: new_kind,
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);

    let out_start = module.value_pool.len() as u32;
    for (idx, old_out) in src_out.iter().enumerate() {
        let fact = module.edge_fact(*old_out).cloned().unwrap_or_default();
        let name = module.values.get(*old_out).and_then(|d| d.name);
        let fresh = alloc_value_pub(
            module,
            dst_rid,
            ValueOrigin::NodeOutput {
                node: new_nid,
                index: idx as u32,
            },
            name,
            fact,
        );
        module.value_pool.push(fresh);
        val_map.insert(*old_out, fresh);
    }
    if let Some(n) = module.nodes.get_mut(new_nid) {
        n.outputs = IdSpan::new(out_start, src_out.len() as u32);
    }
    Some(new_nid)
}

pub(crate) fn clone_region_nodes(
    module: &mut ZirModule,
    src_rid: RegionId,
    dst_rid: RegionId,
    is_top_callee_body: bool,
    top_inputs: &[ValueId],
    val_map: &mut FastHashMap<ValueId, ValueId>,
) -> Option<(Vec<NodeId>, Vec<ValueId>)> {
    let src_reg = module.regions.get(src_rid)?;
    let src_nodes = src_reg.nodes.clone();
    let src_results = src_reg.results.clone();
    let mut created = Vec::with_capacity(src_nodes.len());

    for src_nid in src_nodes {
        let kind = module.nodes.get(src_nid)?.kind;
        if is_top_callee_body
            && let NodeKind::LoadParam { index } = kind
            && let Some(&arg_vid) = top_inputs.get(index as usize)
            && let Some(&out_vid) = module.node_outputs(src_nid).and_then(|o| o.first())
        {
            val_map.insert(out_vid, arg_vid);
            continue;
        }
        created.push(clone_single_node(module, src_nid, dst_rid, val_map)?);
    }

    let mapped_results: Vec<ValueId> = src_results
        .into_iter()
        .map(|r| val_map.get(&r).copied().unwrap_or(r))
        .collect();
    Some((created, mapped_results))
}

fn clone_gamma_branch(
    module: &mut ZirModule,
    src_br: RegionId,
    outer_map: &FastHashMap<ValueId, ValueId>,
) -> Option<RegionId> {
    let src_params = module.regions.get(src_br)?.params.clone();
    let new_br = module.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::with_capacity(src_params.len()),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let mut local_map = outer_map.clone();
    let mut new_params = Vec::with_capacity(src_params.len());
    for (idx, old_p) in src_params.into_iter().enumerate() {
        let fact = module.edge_fact(old_p).cloned().unwrap_or_default();
        let name = module.values.get(old_p).and_then(|d| d.name);
        let fresh = alloc_value_pub(
            module,
            new_br,
            ValueOrigin::RegionParam {
                region: new_br,
                index: idx as u32,
            },
            name,
            fact,
        );
        local_map.insert(old_p, fresh);
        new_params.push(fresh);
    }
    let (nodes, results) = clone_region_nodes(module, src_br, new_br, false, &[], &mut local_map)?;
    if let Some(r) = module.regions.get_mut(new_br) {
        r.params = new_params;
        r.nodes = nodes;
        r.results = results;
    }
    Some(new_br)
}

pub(crate) fn resolve_subst(subst: &FastHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    let mut steps = 0usize;
    while let Some(&next) = subst.get(&v) {
        if next == v || steps >= 64 {
            break;
        }
        v = next;
        steps += 1;
    }
    v
}

pub(crate) fn apply_subst_in_region_tree(
    module: &mut ZirModule,
    root: RegionId,
    subst: &FastHashMap<ValueId, ValueId>,
) {
    let mut work = vec![root];
    while let Some(rid) = work.pop() {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            if let Some(node) = module.nodes.get(nid).copied() {
                if let Some(range) = node.inputs.checked_range(module.value_pool.len()) {
                    for slot in &mut module.value_pool[range] {
                        *slot = resolve_subst(subst, *slot);
                    }
                }
                push_child_regions(module, node.kind, &mut work);
            }
        }
        if let Some(reg_mut) = module.regions.get_mut(rid) {
            for r in &mut reg_mut.results {
                *r = resolve_subst(subst, *r);
            }
        }
    }
}

fn const_atom_sym(module: &ZirModule, vid: ValueId) -> Option<SymId> {
    match module.values.get(vid)?.origin {
        ValueOrigin::NodeOutput { node, .. } => match module.nodes.get(node)?.kind {
            NodeKind::Const(cid) => match module.const_val(cid) {
                Some(ConstVal::Atom(sym)) => Some(*sym),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

fn collect_all_regions(module: &ZirModule, body: RegionId) -> Vec<RegionId> {
    let mut all = Vec::new();
    let mut work = vec![body];
    while let Some(rid) = work.pop() {
        all.push(rid);
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    push_child_regions(module, node.kind, &mut work);
                }
            }
        }
    }
    all
}

fn prune_dead_tuple_record_nodes(
    module: &mut ZirModule,
    all_regions: &[RegionId],
    folded_nodes: &FastHashSet<NodeId>,
    stats: &mut InlineSmallStats,
) {
    let mut uses: FastHashMap<ValueId, u32> = FastHashMap::default();
    for &rid in all_regions {
        if let Some(reg) = module.regions.get(rid) {
            for &r in &reg.results {
                *uses.entry(r).or_insert(0) += 1;
            }
            for &nid in &reg.nodes {
                if !folded_nodes.contains(&nid)
                    && let Some(ins) = module.node_inputs(nid)
                {
                    for &v in ins {
                        *uses.entry(v).or_insert(0) += 1;
                    }
                }
            }
        }
    }
    for &rid in all_regions {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        let mut kept = Vec::with_capacity(nodes.len());
        for nid in nodes {
            if folded_nodes.contains(&nid) {
                stats.dce_removed += 1;
                continue;
            }
            let dead_pure = module.nodes.get(nid).is_some_and(|n| {
                matches!(
                    n.kind,
                    NodeKind::Prim(
                        PrimOp::TupleMake
                            | PrimOp::RecordMake
                            | PrimOp::TupleGet(_)
                            | PrimOp::RecordGet(_)
                    )
                )
            }) && module
                .node_outputs(nid)
                .is_some_and(|outs| outs.iter().all(|v| uses.get(v).copied().unwrap_or(0) == 0));
            if dead_pure {
                stats.dce_removed += 1;
                continue;
            }
            kept.push(nid);
        }
        if let Some(reg_mut) = module.regions.get_mut(rid) {
            reg_mut.nodes = kept;
        }
    }
}

pub(crate) fn fold_projections_and_dce_in_func(
    module: &mut ZirModule,
    body: RegionId,
    stats: &mut InlineSmallStats,
) {
    let all_regions = collect_all_regions(module, body);
    let mut subst: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut folded_nodes: FastHashSet<NodeId> = FastHashSet::default();

    for &rid in &all_regions {
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            let Some(((kind, &base_in), &out_vid)) = module
                .nodes
                .get(nid)
                .map(|n| n.kind)
                .zip(module.node_inputs(nid).and_then(|i| i.first()))
                .zip(module.node_outputs(nid).and_then(|o| o.first()))
            else {
                continue;
            };
            let base = resolve_subst(&subst, base_in);
            let Some(ValueOrigin::NodeOutput { node: def_n, .. }) =
                module.values.get(base).map(|d| d.origin)
            else {
                continue;
            };
            match kind {
                NodeKind::Prim(PrimOp::TupleGet(idx))
                    if module.nodes.get(def_n).map(|n| n.kind)
                        == Some(NodeKind::Prim(PrimOp::TupleMake)) =>
                {
                    if let Some(&elem) = module.node_inputs(def_n).and_then(|m| m.get(idx as usize))
                    {
                        subst.insert(out_vid, resolve_subst(&subst, elem));
                        folded_nodes.insert(nid);
                        stats.folded_tuple_gets += 1;
                    }
                }
                NodeKind::Prim(PrimOp::RecordGet(field))
                    if module.nodes.get(def_n).map(|n| n.kind)
                        == Some(NodeKind::Prim(PrimOp::RecordMake)) =>
                {
                    if let Some(m_ins) = module.node_inputs(def_n) {
                        for pair in m_ins.as_chunks::<2>().0 {
                            if const_atom_sym(module, pair[0]) == Some(field) {
                                subst.insert(out_vid, resolve_subst(&subst, pair[1]));
                                folded_nodes.insert(nid);
                                stats.folded_record_gets += 1;
                                break;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    if !subst.is_empty() {
        apply_subst_in_region_tree(module, body, &subst);
    }
    prune_dead_tuple_record_nodes(module, &all_regions, &folded_nodes, stats);
}

pub(crate) fn commit_inlined_module(module: &mut ZirModule) {
    let mut batch = RewriteBatch::new(module, 0);
    if let Ok(compacted) = compact_module(module, &mut batch) {
        *module = compacted;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::Span;
    use zed_zir::EdgeFact;
    use zed_zir::builder::{ModuleBuilder, ParamSpec};

    #[test]
    fn clone_handles_load_param_gamma_params_and_const_atom_none() {
        let sp = Span::synthetic();
        let mut b = ModuleBuilder::new();
        let pspec = [ParamSpec {
            name: Some(SymId(2)),
            fact: EdgeFact::default(),
        }];
        let (_, body, _) = b.begin_function(SymId(1), &pspec, false, sp).expect("fn");
        let (_, lp) = b
            .emit_load_param(body, 0, EdgeFact::default(), sp)
            .expect("lp");
        let (br, br_ps) = b
            .create_region(RegionKind::GammaBranch, &pspec)
            .expect("br");
        b.set_region_results(br, &br_ps).expect("br res");
        let (_, g_outs) = b
            .emit_gamma(body, lp, &[lp], &[br], &[EdgeFact::default()], sp)
            .expect("gamma");
        let (_, c_int) = b
            .emit_const(body, ConstVal::Bool(true), EdgeFact::default(), sp)
            .expect("const");
        b.set_region_results(body, &g_outs).expect("res");
        let mut module = b.finish();

        assert_eq!(const_atom_sym(&module, br_ps[0]), None);
        assert_eq!(const_atom_sym(&module, lp), None);
        assert_eq!(const_atom_sym(&module, c_int), None);

        let mut cyc = FastHashMap::default();
        cyc.insert(lp, lp);
        cyc.insert(c_int, br_ps[0]);
        cyc.insert(br_ps[0], g_outs[0]);
        assert_eq!(resolve_subst(&cyc, lp), lp);
        assert_eq!(resolve_subst(&cyc, c_int), g_outs[0]);

        let dst = module.regions.push(Region {
            kind: RegionKind::Function,
            params: Vec::new(),
            nodes: Vec::new(),
            results: Vec::new(),
        });
        let mut vmap = FastHashMap::default();
        let (created, res) =
            clone_region_nodes(&mut module, body, dst, true, &[c_int], &mut vmap).expect("clone");
        assert!(!created.is_empty());
        assert_eq!(res.len(), 1);
        assert!(
            clone_region_nodes(&mut module, RegionId(999), dst, false, &[], &mut vmap).is_none()
        );
        let mut kids = Vec::new();
        push_child_regions(
            &module,
            NodeKind::ElseHandle {
                body,
                arms: IdSpan::EMPTY,
                default_arm: Some(br),
            },
            &mut kids,
        );
        assert_eq!(kids, vec![body, br]);
        assert!(clone_single_node(&mut module, NodeId(999), dst, &mut vmap).is_none());
        assert!(clone_gamma_branch(&mut module, RegionId(999), &vmap).is_none());
        apply_subst_in_region_tree(&mut module, RegionId(999), &cyc);
        assert_eq!(
            collect_all_regions(&module, RegionId(999)),
            vec![RegionId(999)]
        );
        prune_dead_tuple_record_nodes(
            &mut module,
            &[RegionId(999)],
            &FastHashSet::default(),
            &mut InlineSmallStats::default(),
        );
    }
}
