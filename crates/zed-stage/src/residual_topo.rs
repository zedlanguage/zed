//! Region topological ordering and defining-region dead-branch pruning helpers
//! for [`crate::ResidualZir`].

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_ds::{BitSet, DenseMap, Id};
use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;
use zed_zir::{
    KeyStep, NodeId, NodeKind, ParamSpec, Region, RegionId, ValueId, ValueOrigin, ZirModule,
};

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
            out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::ParBool { branches, .. } => {
            out.extend_from_slice(module.par_bool_branches(branches).unwrap_or(&[]));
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

/// Precomputed `O(V + E)` inter-region capture and keypath producer dependencies
/// for a [`ZirModule`], eliminating descendant-region re-walks during
/// per-region topological ordering.
#[derive(Default)]
pub(crate) struct ModuleTopoDeps {
    extra_preds: DenseMap<NodeId, Vec<NodeId>>,
}

impl ModuleTopoDeps {
    /// Precomputes intra-region capture and keypath dependencies across the
    /// entire `module` in one `O(V + E)` iterative pass.
    pub(crate) fn build(module: &ZirModule) -> Self {
        let mut extra_preds: DenseMap<NodeId, Vec<NodeId>> = DenseMap::new();
        let region_kp_deps = collect_keypath_deps(module, &mut extra_preds);
        let r_count = module.regions.len();
        let mut child_links: Vec<Vec<(NodeId, RegionId)>> = vec![Vec::new(); r_count];
        let mut has_parent = BitSet::with_capacity(r_count);
        let mut any_child = false;
        let mut children = Vec::new();
        for (rid, reg) in module.regions.iter_enumerated() {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    children.clear();
                    push_child_regions(module, node.kind, &mut children);
                    for &child in &children {
                        if child.index() < r_count {
                            child_links[rid.index()].push((nid, child));
                            has_parent.insert(child.index());
                            any_child = true;
                        }
                    }
                }
            }
        }
        if any_child {
            let roots = collect_capture_roots(module, &has_parent);
            walk_capture_deps(
                module,
                &child_links,
                &region_kp_deps,
                &roots,
                &mut extra_preds,
            );
        }
        Self { extra_preds }
    }
}

fn push_dep(deps: &mut DenseMap<NodeId, Vec<NodeId>>, consumer: NodeId, producer: NodeId) {
    if consumer == producer {
        return;
    }
    if let Some(list) = deps.get_mut(consumer) {
        if list.last() != Some(&producer) {
            list.push(producer);
        }
    } else {
        deps.insert(consumer, vec![producer]);
    }
}

fn collect_keypath_deps(
    module: &ZirModule,
    extra_preds: &mut DenseMap<NodeId, Vec<NodeId>>,
) -> DenseMap<RegionId, Vec<ValueId>> {
    if module.keypaths.is_empty() {
        return DenseMap::new();
    }
    let mut region_deps: DenseMap<RegionId, Vec<ValueId>> =
        DenseMap::with_capacity(module.regions.len());
    for kp in &module.keypaths {
        let Some(owner) = module.values.get(kp.value) else {
            continue;
        };
        let owner_rid = owner.region;
        let owner_nid = match owner.origin {
            ValueOrigin::NodeOutput { node, .. } => Some(node),
            ValueOrigin::RegionParam { .. } => None,
        };
        let mut handle_dep = |dep_vid: ValueId| {
            if let Some(list) = region_deps.get_mut(owner_rid) {
                list.push(dep_vid);
            } else {
                region_deps.insert(owner_rid, vec![dep_vid]);
            }
            if let Some(cnid) = owner_nid
                && let Some(def) = module.values.get(dep_vid)
                && def.region == owner_rid
                && let ValueOrigin::NodeOutput { node: def_nid, .. } = def.origin
            {
                push_dep(extra_preds, cnid, def_nid);
            }
        };
        if let Some(src_vid) = kp.source {
            handle_dep(src_vid);
        }
        for step in kp.keypath.as_slice() {
            if let KeyStep::DynamicKey(dv) = step {
                handle_dep(*dv);
            }
        }
    }
    region_deps
}

fn collect_capture_roots(module: &ZirModule, has_parent: &BitSet) -> Vec<RegionId> {
    let r_count = module.regions.len();
    let mut roots = Vec::with_capacity(module.funcs.len());
    let mut queued = BitSet::with_capacity(r_count);
    for (_, func) in module.funcs.iter_enumerated() {
        if func.body.index() < r_count && queued.insert(func.body.index()) {
            roots.push(func.body);
        }
    }
    for (rid, _) in module.regions.iter_enumerated() {
        if !has_parent.contains(rid.index()) && queued.insert(rid.index()) {
            roots.push(rid);
        }
    }
    roots
}

enum CaptureFrame {
    Enter(RegionId, Option<(RegionId, NodeId)>),
    Exit(Option<RegionId>),
}

fn walk_capture_deps(
    module: &ZirModule,
    child_links: &[Vec<(NodeId, RegionId)>],
    region_kp_deps: &DenseMap<RegionId, Vec<ValueId>>,
    roots: &[RegionId],
    extra_preds: &mut DenseMap<NodeId, Vec<NodeId>>,
) {
    let r_count = module.regions.len();
    let mut visited = BitSet::with_capacity(r_count);
    let mut active_owner = vec![u32::MAX; r_count];
    let mut stack = Vec::new();
    for &root in roots {
        if !visited.insert(root.index()) {
            continue;
        }
        stack.push(CaptureFrame::Enter(root, None));
        while let Some(frame) = stack.pop() {
            match frame {
                CaptureFrame::Enter(rid, parent_owner) => {
                    if let Some((p_rid, owner_nid)) = parent_owner {
                        active_owner[p_rid.index()] = owner_nid.0;
                    }
                    stack.push(CaptureFrame::Exit(parent_owner.map(|(p, _)| p)));
                    scan_region_captures(module, rid, region_kp_deps, &active_owner, extra_preds);
                    for &(owner_nid, child_rid) in child_links[rid.index()].iter().rev() {
                        if visited.insert(child_rid.index()) {
                            stack.push(CaptureFrame::Enter(child_rid, Some((rid, owner_nid))));
                        }
                    }
                }
                CaptureFrame::Exit(Some(p_rid)) => active_owner[p_rid.index()] = u32::MAX,
                CaptureFrame::Exit(None) => {}
            }
        }
    }
}

fn scan_region_captures(
    module: &ZirModule,
    rid: RegionId,
    region_kp_deps: &DenseMap<RegionId, Vec<ValueId>>,
    active_owner: &[u32],
    extra_preds: &mut DenseMap<NodeId, Vec<NodeId>>,
) {
    let Some(reg) = module.regions.get(rid) else {
        return;
    };
    let mut record = |vid: ValueId| {
        if let Some(def) = module.values.get(vid)
            && def.region != rid
            && let ValueOrigin::NodeOutput { node: def_nid, .. } = def.origin
            && let Some(&owner_raw) = active_owner.get(def.region.index())
            && owner_raw != u32::MAX
        {
            push_dep(extra_preds, NodeId(owner_raw), def_nid);
        }
    };
    for &nid in &reg.nodes {
        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            record(inp);
        }
    }
    for &res in &reg.results {
        record(res);
    }
    if let Some(kdeps) = region_kp_deps.get(rid) {
        for &dep in kdeps {
            record(dep);
        }
    }
}

/// Topologically orders `region.nodes` using precomputed `O(V + E)` control
/// capture and keypath dependencies, preserving source order as deterministic
/// tie-breaker (`O(V_r + E_r)` when already ordered).
pub(crate) fn topo_order_region_nodes_with_deps(
    module: &ZirModule,
    rid: RegionId,
    deps: &ModuleTopoDeps,
) -> Vec<NodeId> {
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
    let mut already_ordered = true;
    for (slot, &nid) in reg.nodes.iter().enumerate() {
        for_each_local_pred(module, rid, nid, &node_slot, deps, |p_slot| {
            if p_slot > slot {
                already_ordered = false;
            }
        });
        if !already_ordered {
            break;
        }
    }
    if already_ordered {
        return reg.nodes.clone();
    }
    kahn_topo_order(module, rid, reg, &node_slot, deps)
}

fn kahn_topo_order(
    module: &ZirModule,
    rid: RegionId,
    reg: &Region,
    node_slot: &FastHashMap<NodeId, usize>,
    deps: &ModuleTopoDeps,
) -> Vec<NodeId> {
    let n = reg.nodes.len();
    let mut in_deg = vec![0u32; n];
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut seen_pred: FastHashSet<usize> = FastHashSet::default();
    for (slot, &nid) in reg.nodes.iter().enumerate() {
        seen_pred.clear();
        for_each_local_pred(module, rid, nid, node_slot, deps, |p_slot| {
            if p_slot != slot && seen_pred.insert(p_slot) {
                adj[p_slot].push(slot);
                in_deg[slot] = in_deg[slot].saturating_add(1);
            }
        });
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

fn for_each_local_pred(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    node_slot: &FastHashMap<NodeId, usize>,
    deps: &ModuleTopoDeps,
    mut f: impl FnMut(usize),
) {
    for &inp in module.node_inputs(nid).unwrap_or(&[]) {
        if let Some(def) = module.values.get(inp)
            && def.region == rid
            && let ValueOrigin::NodeOutput { node, .. } = def.origin
            && let Some(&slot) = node_slot.get(&node)
        {
            f(slot);
        }
    }
    if let Some(extra) = deps.extra_preds.get(nid) {
        for &def_nid in extra {
            if let Some(&slot) = node_slot.get(&def_nid) {
                f(slot);
            }
        }
    }
}

#[cfg(test)]
pub(crate) fn topo_order_region_nodes(module: &ZirModule, rid: RegionId) -> Vec<NodeId> {
    let deps = ModuleTopoDeps::build(module);
    topo_order_region_nodes_with_deps(module, rid, &deps)
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_zir::{
        ConstVal, EdgeFact, KeyPath, KeyStep, LineageTransform, ModuleBuilder, OriginDescriptor,
        PrimOp, RegionKind, ValueKeyPath, ZirType,
    };

    use super::*;

    #[test]
    fn topo_deps_handles_nested_captures_keypaths_returns_and_dead_subtrees() {
        let mut interner = Interner::new();
        let (int_f, bf, sp) = (
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        );
        let mut b = ModuleBuilder::new();
        let (_, body, ps) = b
            .begin_function(
                interner.intern("kp"),
                &[ParamSpec::new(int_f.clone())],
                true,
                sp,
            )
            .unwrap();
        let ci = |b: &mut ModuleBuilder, r, k| {
            b.emit_const(r, ConstVal::Int(Int::from(k)), int_f.clone(), sp)
                .unwrap()
        };
        let (n_c1, c1) = ci(&mut b, body, 10);
        let (n_c2, c2) = ci(&mut b, body, 20);
        let (n_tr, c_tr) = b.emit_const(body, ConstVal::Bool(true), bf, sp).unwrap();
        let gr = |b: &mut ModuleBuilder| b.create_region(RegionKind::GammaBranch, &[]).unwrap().0;
        let (else_r, dead_in, then_r, _) = (gr(&mut b), gr(&mut b), gr(&mut b), gr(&mut b));
        let (_, dead_v) = ci(&mut b, dead_in, 9);
        b.set_region_results(dead_in, &[dead_v]).unwrap();
        let f1 = std::slice::from_ref(&int_f);
        let (_, dg) = b.emit_gamma(else_r, c_tr, &[], &[dead_in], f1, sp).unwrap();
        b.set_region_results(else_r, &dg).unwrap();
        let (_, isum) = b
            .emit_prim(then_r, PrimOp::Add, &[c1, c2], int_f.clone(), sp)
            .unwrap();
        b.set_region_results(then_r, &[isum]).unwrap();
        let (n_g, g_outs) = b
            .emit_gamma(body, c_tr, &[], &[else_r, then_r], f1, sp)
            .unwrap();
        let (n_fin, fin) = b
            .emit_prim(body, PrimOp::Add, &[g_outs[0], c1], int_f, sp)
            .unwrap();
        let mk_kp = |v, s, d| {
            let steps = KeyPath::from_steps(vec![KeyStep::DynamicKey(d)]);
            ValueKeyPath::derived(
                v,
                s,
                LineageTransform::Preserve,
                steps,
                OriginDescriptor::synthetic(),
            )
        };
        b.attach_keypath(mk_kp(fin, c2, c1)).unwrap();
        b.attach_keypath(mk_kp(ps[0], c1, c1)).unwrap();
        b.emit_return(body, &[fin], sp).unwrap();
        b.set_region_results(body, &[fin]).unwrap();
        let mut m = b.finish();
        assert!(find_region_return_span(&m, m.regions.get(body).unwrap()).is_some());
        m.regions.get_mut(body).unwrap().nodes = vec![n_fin, n_g, n_tr, n_c2, n_c1];
        let ord = topo_order_region_nodes(&m, body);
        let pos = |id: NodeId| ord.iter().position(|&x| x == id).unwrap();
        assert!(pos(n_c1) < pos(n_g) && pos(n_c2) < pos(n_g) && pos(n_g) < pos(n_fin));
        m.keypaths.push(mk_kp(c2, fin, c2));
        assert_eq!(topo_order_region_nodes(&m, body).len(), 5);
        assert!(topo_order_region_nodes(&m, RegionId(999)).is_empty());
        let mut st = DenseMap::new();
        mark_dead_region_subtree_pruned(&m, else_r, &mut st);
        assert_eq!(st.get(dead_v), Some(&StageTag::Pruned));
        mark_dead_region_subtree_pruned(&m, RegionId(999), &mut st);
    }
}
