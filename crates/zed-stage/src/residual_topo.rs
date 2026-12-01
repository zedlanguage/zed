//! Region topological ordering and defining-region dead-branch pruning helpers
//! for [`crate::ResidualZir`].

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;
use zed_zir::{NodeId, NodeKind, ParamSpec, Region, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::residual::StageTag;

pub(crate) fn param_specs_for(module: &ZirModule, params: &[ValueId]) -> Vec<ParamSpec> {
    params
        .iter()
        .map(|&p| ParamSpec {
            name: module.values.get(p).and_then(|d| d.name),
            fact: module.edge_fact(p).cloned().unwrap_or_default(),
        })
        .collect()
}

pub(crate) fn find_region_return_span(module: &ZirModule, reg: &Region) -> Option<Span> {
    reg.nodes.iter().find_map(|&nid| {
        module
            .nodes
            .get(nid)
            .filter(|n| matches!(n.kind, NodeKind::Return))
            .and_then(|_| module.node_span(nid))
    })
}

/// Marks every [`ValueId`] whose *defining* region belongs to `dead_root` (or
/// any transitively nested child region inside `dead_root`) as
/// [`StageTag::Pruned`], never corrupting captured outer definitions.
pub(crate) fn mark_dead_region_subtree_pruned(
    module: &ZirModule,
    dead_root: RegionId,
    side_table: &mut DenseMap<ValueId, StageTag>,
) {
    let mut rstack = vec![dead_root];
    while let Some(rid) = rstack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &pvid in &reg.params {
            if module.values.get(pvid).is_some_and(|d| d.region == rid) {
                let _ = side_table.insert(pvid, StageTag::Pruned);
            }
        }
        for &nid in &reg.nodes {
            for &ovid in module.node_outputs(nid).unwrap_or(&[]) {
                if module.values.get(ovid).is_some_and(|d| d.region == rid) {
                    let _ = side_table.insert(ovid, StageTag::Pruned);
                }
            }
            if let Some(node) = module.nodes.get(nid) {
                push_child_regions(module, node.kind, &mut rstack);
            }
        }
    }
}

pub(crate) fn push_child_regions(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches } => {
            out.extend(
                module
                    .gamma_branches(branches)
                    .unwrap_or(&[])
                    .iter()
                    .copied(),
            );
        }
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => out.push(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for a in module.else_arms(arms).unwrap_or(&[]) {
                out.push(a.handler);
            }
            if let Some(d) = default_arm {
                out.push(d);
            }
        }
        _ => {}
    }
}

/// Topologically orders `region.nodes` by intra-region data dependencies
/// (including lexical captures inside nested child regions), preserving source
/// order as deterministic tie-breaker in `O((V_r + E_r) log V_r)`.
pub(crate) fn topo_order_region_nodes(module: &ZirModule, rid: RegionId) -> Vec<NodeId> {
    let Some(reg) = module.regions.get(rid) else {
        return Vec::new();
    };
    let n = reg.nodes.len();
    if n <= 1 {
        return reg.nodes.clone();
    }
    let mut node_slot: FastHashMap<NodeId, usize> = FastHashMap::default();
    for (slot, &nid) in reg.nodes.iter().enumerate() {
        node_slot.insert(nid, slot);
    }
    let mut in_deg = vec![0u32; n];
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut seen_pred: FastHashSet<usize> = FastHashSet::default();
    for (slot, &nid) in reg.nodes.iter().enumerate() {
        seen_pred.clear();
        collect_region_node_preds(module, rid, nid, &node_slot, &mut seen_pred);
        for &p_slot in &seen_pred {
            if p_slot != slot {
                adj[p_slot].push(slot);
                in_deg[slot] = in_deg[slot].saturating_add(1);
            }
        }
    }
    let mut ready: BinaryHeap<Reverse<usize>> = BinaryHeap::new();
    for (slot, &deg) in in_deg.iter().enumerate() {
        if deg == 0 {
            ready.push(Reverse(slot));
        }
    }
    let mut ordered = Vec::with_capacity(n);
    while let Some(Reverse(slot)) = ready.pop() {
        ordered.push(reg.nodes[slot]);
        for &succ in &adj[slot] {
            in_deg[succ] = in_deg[succ].saturating_sub(1);
            if in_deg[succ] == 0 {
                ready.push(Reverse(succ));
            }
        }
    }
    if ordered.len() < n {
        for (slot, &deg) in in_deg.iter().enumerate() {
            if deg > 0 {
                ordered.push(reg.nodes[slot]);
            }
        }
    }
    ordered
}

fn collect_region_node_preds(
    module: &ZirModule,
    owner_rid: RegionId,
    root_nid: NodeId,
    node_slot: &FastHashMap<NodeId, usize>,
    out_preds: &mut FastHashSet<usize>,
) {
    let mut record_val = |vid: ValueId| {
        if let Some(def) = module.values.get(vid)
            && def.region == owner_rid
            && let ValueOrigin::NodeOutput { node, .. } = def.origin
            && let Some(&slot) = node_slot.get(&node)
        {
            out_preds.insert(slot);
        }
    };
    for &inp in module.node_inputs(root_nid).unwrap_or(&[]) {
        record_val(inp);
    }
    let mut rstack = Vec::new();
    if let Some(node) = module.nodes.get(root_nid) {
        push_child_regions(module, node.kind, &mut rstack);
    }
    while let Some(sub_rid) = rstack.pop() {
        let Some(sub) = module.regions.get(sub_rid) else {
            continue;
        };
        for &res in &sub.results {
            record_val(res);
        }
        for &snid in &sub.nodes {
            for &inp in module.node_inputs(snid).unwrap_or(&[]) {
                record_val(inp);
            }
            if let Some(sn) = module.nodes.get(snid) {
                push_child_regions(module, sn.kind, &mut rstack);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use zed_hash::FastHashMap;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PrimOp, RegionKind, ZirType};

    use super::*;
    use crate::residual::build_residual_zir;

    #[test]
    fn out_of_order_region_nodes_fold_topologically_through_spliced_gamma() {
        let mut interner = Interner::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let mut b = ModuleBuilder::new();
        let (_, body, _) = b
            .begin_function(interner.intern("ooo"), &[], true, Span::synthetic())
            .expect("fn");
        let (n_c1, c1) = b
            .emit_const(
                body,
                ConstVal::Int(Int::from(10)),
                int_f.clone(),
                Span::synthetic(),
            )
            .expect("c1");
        let (n_c2, c2) = b
            .emit_const(
                body,
                ConstVal::Int(Int::from(20)),
                int_f.clone(),
                Span::synthetic(),
            )
            .expect("c2");
        let (n_tr, c_tr) = b
            .emit_const(body, ConstVal::Bool(true), bool_f, Span::synthetic())
            .expect("tr");
        let (else_r, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("else");
        let (_, dead_v) = b
            .emit_const(
                else_r,
                ConstVal::Int(Int::from(99)),
                int_f.clone(),
                Span::synthetic(),
            )
            .expect("dead");
        b.set_region_results(else_r, &[dead_v]).expect("else res");
        let (then_r, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("then");
        let (_, sum_inner) = b
            .emit_prim(
                then_r,
                PrimOp::Add,
                &[c1, c2],
                int_f.clone(),
                Span::synthetic(),
            )
            .expect("inner add");
        b.set_region_results(then_r, &[sum_inner])
            .expect("then res");
        let (n_g, g_outs) = b
            .emit_gamma(
                body,
                c_tr,
                &[],
                &[else_r, then_r],
                std::slice::from_ref(&int_f),
                Span::synthetic(),
            )
            .expect("gamma");
        let (n_fin, fin) = b
            .emit_prim(
                body,
                PrimOp::Add,
                &[g_outs[0], c1],
                int_f,
                Span::synthetic(),
            )
            .expect("fin");
        b.set_region_results(body, &[fin]).expect("res");
        let mut module = b.finish();
        // Reverse `region.nodes` to verify topological ordering handles arbitrary arena order.
        if let Some(reg) = module.regions.get_mut(body) {
            reg.nodes = vec![n_fin, n_g, n_tr, n_c2, n_c1];
        }
        let ordered = topo_order_region_nodes(&module, body);
        let pos = |id: NodeId| ordered.iter().position(|&x| x == id).expect("present");
        assert!(pos(n_c1) < pos(n_g));
        assert!(pos(n_c2) < pos(n_g));
        assert!(pos(n_tr) < pos(n_g));
        assert!(pos(n_g) < pos(n_fin));

        let res = build_residual_zir(&module, &FastHashMap::default(), &interner).expect("fold ok");
        assert_eq!(res.pruned_branches, 1);
        assert_eq!(
            res.side_table.get(fin),
            Some(&StageTag::StaticConst(ConstVal::Int(Int::from(40))))
        );

        // Cover missing-region, cyclic fallback, nested dead-subtree pruning, and Return span.
        assert!(topo_order_region_nodes(&module, RegionId(999)).is_empty());
        let mut mb = ModuleBuilder::new();
        let (_, rb, _) = mb
            .begin_function(interner.intern("ret_fn"), &[], true, Span::synthetic())
            .expect("fn");
        let (_, cv) = mb
            .emit_const(
                rb,
                ConstVal::Int(Int::from(1)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .expect("c");
        let _ = mb.emit_return(rb, &[cv], Span::synthetic()).expect("ret");
        mb.set_region_results(rb, &[cv]).expect("res");
        let mut rm = mb.finish();
        assert!(find_region_return_span(&rm, rm.regions.get(rb).expect("reg")).is_some());
        if let Some(reg) = rm.regions.get_mut(rb) {
            reg.nodes.push(reg.nodes[0]);
        }
        assert_eq!(topo_order_region_nodes(&rm, rb).len(), 3);

        // Nested dead gamma inside pruned outer branch exercises child-region recursion.
        let mut nb = ModuleBuilder::new();
        let (_, outer, _) = nb
            .begin_function(interner.intern("nested_dead"), &[], true, Span::synthetic())
            .expect("fn");
        let (_, ct) = nb
            .emit_const(
                outer,
                ConstVal::Bool(true),
                EdgeFact::typed(ZirType::Bool),
                Span::synthetic(),
            )
            .expect("t");
        let (dead_outer, _) = nb.create_region(RegionKind::GammaBranch, &[]).expect("do");
        let (dead_inner_f, _) = nb.create_region(RegionKind::GammaBranch, &[]).expect("dif");
        let (_, dif_v) = nb
            .emit_const(
                dead_inner_f,
                ConstVal::Int(Int::from(1)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .expect("v1");
        nb.set_region_results(dead_inner_f, &[dif_v]).expect("r");
        let (dead_inner_t, _) = nb.create_region(RegionKind::GammaBranch, &[]).expect("dit");
        let (_, dit_v) = nb
            .emit_const(
                dead_inner_t,
                ConstVal::Int(Int::from(2)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .expect("v2");
        nb.set_region_results(dead_inner_t, &[dit_v]).expect("r");
        let (_, ig_outs) = nb
            .emit_gamma(
                dead_outer,
                ct,
                &[],
                &[dead_inner_f, dead_inner_t],
                &[EdgeFact::typed(ZirType::Int)],
                Span::synthetic(),
            )
            .expect("ig");
        nb.set_region_results(dead_outer, &ig_outs).expect("do res");
        let nm = nb.finish();
        let mut st = DenseMap::new();
        mark_dead_region_subtree_pruned(&nm, dead_outer, &mut st);
        assert_eq!(st.get(dif_v), Some(&StageTag::Pruned));
        assert_eq!(st.get(dit_v), Some(&StageTag::Pruned));
        mark_dead_region_subtree_pruned(&nm, RegionId(999), &mut st);
    }
}
