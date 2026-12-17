//! Certified `O(V + E)` `StaticPlacement::RegionArena` connected-component planner
//! for the Unified Memory Plan (`design/05-10` §3.3, UMP-3B).

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_hash::{Digest, Domain, Hasher};

use crate::ir::{NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ValueOrigin, ZirModule};
use crate::memory_plan::{StaticMemoryPlan, StaticPlacement};
use crate::memory_plan_arena_tree::{Dsu, RegionTree};
use crate::memory_plan_ops::{
    escapes_container_elements, is_fresh_alloc_prim, is_linear_cow_mutator,
};
use crate::rc_borrow::value_needs_rc;
use crate::rc_model::{ModuleRcPlan, RcOp};

/// Domain-separation version tag for [`RegionArenaPlan::digest`] BLAKE3 commitments.
pub const REGION_ARENA_PLAN_HASH_TAG: &str = "zed.zir.region_arena_plan.v1";

/// One connected component of non-escaping heap allocations placed in a region's bump arena.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ArenaComponent {
    /// Enclosing region whose exit releases every value in [`Self::values`] in `O(1)`.
    pub enclosing_region: RegionId,
    /// Deterministic sorted list of [`ValueId`]s promoted to `RegionArena { enclosing_region }`.
    pub values: Vec<ValueId>,
}

/// Result of [`plan_region_arenas`]: certified arena components and per-region value lists.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RegionArenaPlan {
    /// Connected allocation components promoted to [`StaticPlacement::RegionArena`].
    pub components: Vec<ArenaComponent>,
    /// Per-region list of [`ValueId`]s allocated in that region's bump arena.
    pub region_arenas: DenseMap<RegionId, Vec<ValueId>>,
    /// Total number of [`ValueId`]s promoted to [`StaticPlacement::RegionArena`].
    pub promoted_values: usize,
}

impl RegionArenaPlan {
    /// Computes a deterministic domain-separated BLAKE3-256 digest of this arena plan.
    #[must_use]
    pub fn digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Zir);
        h.write_str(REGION_ARENA_PLAN_HASH_TAG);
        h.write_u64(self.components.len() as u64);
        for comp in &self.components {
            h.write_u32(comp.enclosing_region.index() as u32);
            h.write_u64(comp.values.len() as u64);
            for &vid in &comp.values {
                h.write_u32(vid.index() as u32);
            }
        }
        h.finish()
    }
}

/// Returns `true` iff `op` stores, aliases, or projects heap-valued elements between inputs and outputs.
#[must_use]
pub const fn prim_links_heap_values(op: PrimOp) -> bool {
    escapes_container_elements(NodeKind::Prim(op))
        || matches!(
            op,
            PrimOp::ArrayConcat
                | PrimOp::BytesConcat
                | PrimOp::SeqConcat
                | PrimOp::SetUnion
                | PrimOp::SetInter
                | PrimOp::SetDiff
                | PrimOp::MapKeys
                | PrimOp::MapValues
                | PrimOp::MapImage
                | PrimOp::ArraySlice
                | PrimOp::TupleGet(_)
                | PrimOp::ArrayGet
                | PrimOp::RecordGet(_)
                | PrimOp::MapGet
        )
}

/// Returns `true` iff `vid` originates from a fresh heap allocation node eligible for arena placement.
#[must_use]
pub fn is_arena_fresh_alloc(module: &ZirModule, vid: ValueId) -> bool {
    let Some(vdef) = module.values.get(vid) else {
        return false;
    };
    let ValueOrigin::NodeOutput { node, index: 0 } = vdef.origin else {
        return false;
    };
    module.nodes.get(node).is_some_and(|n| {
        matches!(
            n.kind,
            NodeKind::Prim(op) if is_fresh_alloc_prim(op) || is_linear_cow_mutator(op)
        ) || matches!(n.kind, NodeKind::Lambda { .. })
    })
}

fn classify_initial_values(
    module: &ZirModule,
    tree: &RegionTree,
) -> (Vec<bool>, Vec<bool>, Vec<bool>) {
    let nv = module.values.len();
    let (mut is_rc, mut is_fresh, mut escapes) =
        (vec![false; nv], vec![false; nv], vec![false; nv]);
    for (vid, vdef) in module.values.iter_enumerated() {
        let idx = vid.index();
        if !value_needs_rc(module, vid) {
            continue;
        }
        is_rc[idx] = true;
        let ridx = vdef.region.index();
        if ridx >= tree.in_crypto.len() || tree.in_crypto[ridx] || tree.in_par[ridx] {
            escapes[idx] = true;
        } else if is_arena_fresh_alloc(module, vid) {
            is_fresh[idx] = true;
        } else {
            escapes[idx] = is_non_fresh_escaping_origin(module, vdef.origin);
        }
    }
    (is_rc, is_fresh, escapes)
}

fn is_non_fresh_escaping_origin(module: &ZirModule, origin: ValueOrigin) -> bool {
    match origin {
        ValueOrigin::RegionParam { region, .. } => module
            .regions
            .get(region)
            .is_none_or(|r| r.kind == RegionKind::Function),
        ValueOrigin::NodeOutput { node, .. } => matches!(
            module.nodes.get(node).map(|n| n.kind),
            None | Some(
                NodeKind::Const(_)
                    | NodeKind::Apply { .. }
                    | NodeKind::PortCall { .. }
                    | NodeKind::ParBool { .. }
                    | NodeKind::ParFork { .. }
                    | NodeKind::DagSchedule { .. }
                    | NodeKind::Return
            )
        ),
    }
}

fn union_slice_pairs(dsu: &mut Dsu, is_rc: &[bool], a: &[ValueId], b: &[ValueId]) {
    for (&va, &vb) in a.iter().zip(b.iter()) {
        if is_rc[va.index()] && is_rc[vb.index()] {
            dsu.union(va.index(), vb.index());
        }
    }
}

fn link_node_edges(
    module: &ZirModule,
    tree: &RegionTree,
    rid: RegionId,
    nid: NodeId,
    is_rc: &[bool],
    dsu: &mut Dsu,
    escapes: &mut [bool],
) {
    let Some(node) = module.nodes.get(nid) else {
        return;
    };
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    let ridx = rid.index();
    let blocked = ridx >= tree.in_crypto.len() || tree.in_crypto[ridx] || tree.in_par[ridx];
    for &iv in ins {
        if !is_rc[iv.index()] {
            continue;
        }
        if blocked {
            escapes[iv.index()] = true;
        }
    }
    link_kind_edges(module, node.kind, ins, outs, is_rc, dsu, escapes);
}

fn link_kind_edges(
    module: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    outs: &[ValueId],
    is_rc: &[bool],
    dsu: &mut Dsu,
    escapes: &mut [bool],
) {
    match kind {
        NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::Return
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. } => {
            for &iv in ins {
                if is_rc[iv.index()] {
                    escapes[iv.index()] = true;
                }
            }
        }
        NodeKind::Prim(op) if prim_links_heap_values(op) => {
            for &ov in outs {
                if is_rc[ov.index()] {
                    for &iv in ins {
                        if is_rc[iv.index()] {
                            dsu.union(iv.index(), ov.index());
                        }
                    }
                }
            }
        }
        NodeKind::Lambda { body, .. } => {
            if let Some(&lam_out) = outs.first()
                && is_rc[lam_out.index()]
            {
                for &iv in ins {
                    if is_rc[iv.index()] {
                        dsu.union(iv.index(), lam_out.index());
                    }
                }
                if let Some(reg) = module.regions.get(body) {
                    for &rv in &reg.results {
                        if is_rc[rv.index()] {
                            dsu.union(rv.index(), lam_out.index());
                        }
                    }
                }
            }
        }
        NodeKind::Gamma { branches } => {
            let fwd = if ins.len() > 1 { &ins[1..] } else { &[] };
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                if let Some(reg) = module.regions.get(br) {
                    union_slice_pairs(dsu, is_rc, fwd, &reg.params);
                    union_slice_pairs(dsu, is_rc, &reg.results, outs);
                }
            }
        }
        NodeKind::Theta { body } => {
            if let Some(reg) = module.regions.get(body) {
                let tail = if reg.results.len() > 1 {
                    &reg.results[1..]
                } else {
                    &[]
                };
                union_slice_pairs(dsu, is_rc, ins, &reg.params);
                union_slice_pairs(dsu, is_rc, tail, &reg.params);
                union_slice_pairs(dsu, is_rc, tail, outs);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            if let Some(reg) = module.regions.get(body) {
                union_slice_pairs(dsu, is_rc, ins, &reg.params);
                union_slice_pairs(dsu, is_rc, &reg.results, outs);
            }
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                if let Some(hreg) = module.regions.get(arm.handler) {
                    union_slice_pairs(dsu, is_rc, &hreg.results, outs);
                }
            }
            if let Some(dr) = default_arm
                && let Some(dreg) = module.regions.get(dr)
            {
                union_slice_pairs(dsu, is_rc, &dreg.results, outs);
            }
        }
        NodeKind::LoadParam { .. } | NodeKind::Const(_) | NodeKind::Prim(_) => {}
    }
}

fn validate_component_containment(
    module: &ZirModule,
    tree: &RegionTree,
    is_rc: &[bool],
    dsu: &mut Dsu,
    comp_members: &[Vec<ValueId>],
    comp_min_reg: &[Option<RegionId>],
    comp_escaped: &mut [bool],
) {
    for (root, members) in comp_members.iter().enumerate() {
        if members.is_empty() || comp_escaped[root] {
            continue;
        }
        let Some(enclosing) = comp_min_reg[root] else {
            continue;
        };
        for &vid in members {
            let Some(vdef) = module.values.get(vid) else {
                continue;
            };
            let def_reg = vdef.region;
            let crosses_theta = tree.nearest_theta[def_reg.index()]
                .is_some_and(|t| tree.depth[t.index()] > tree.depth[enclosing.index()]);
            if !tree.is_ancestor(enclosing, def_reg) || crosses_theta {
                comp_escaped[root] = true;
                break;
            }
        }
    }
    for (rid, reg) in module.regions.iter_enumerated() {
        for &rv in &reg.results {
            if is_rc[rv.index()] {
                let root = dsu.find(rv.index());
                if let Some(enclosing) = comp_min_reg[root]
                    && tree.is_ancestor(rid, enclosing)
                {
                    comp_escaped[root] = true;
                }
            }
        }
        for &nid in &reg.nodes {
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                if is_rc[iv.index()] {
                    let root = dsu.find(iv.index());
                    if let Some(enclosing) = comp_min_reg[root]
                        && !tree.is_ancestor(enclosing, rid)
                    {
                        comp_escaped[root] = true;
                    }
                }
            }
        }
    }
}

fn build_region_arena_plan(
    comp_members: Vec<Vec<ValueId>>,
    comp_min_reg: &[Option<RegionId>],
    comp_escaped: &[bool],
    is_fresh: &[bool],
    mem_plan: &mut StaticMemoryPlan,
) -> RegionArenaPlan {
    let mut plan = RegionArenaPlan::default();
    for (root, members) in comp_members.into_iter().enumerate() {
        if members.is_empty() || comp_escaped[root] {
            continue;
        }
        let Some(enclosing_region) = comp_min_reg[root] else {
            continue;
        };
        let mut promoted = Vec::new();
        for vid in members {
            if is_fresh[vid.index()] && mem_plan.placement(vid) == StaticPlacement::Heap {
                mem_plan
                    .value_placement
                    .insert(vid, StaticPlacement::RegionArena { enclosing_region });
                promoted.push(vid);
            }
        }
        if !promoted.is_empty() {
            plan.promoted_values += promoted.len();
            mem_plan.stats.region_arena_values += promoted.len();
            if let Some(vals) = plan.region_arenas.get_mut(enclosing_region) {
                vals.extend_from_slice(&promoted);
            } else {
                plan.region_arenas
                    .insert(enclosing_region, promoted.clone());
            }
            plan.components.push(ArenaComponent {
                enclosing_region,
                values: promoted,
            });
        }
    }
    plan
}

/// Computes the certified `O(V + E)` [`RegionArenaPlan`] post-pass over `(module, rc_plan)`
/// and promotes qualifying `Heap` allocations in `mem_plan` to [`StaticPlacement::RegionArena`].
pub fn plan_region_arenas(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    mem_plan: &mut StaticMemoryPlan,
) -> RegionArenaPlan {
    let nv = module.values.len();
    let tree = RegionTree::build(module);
    let (is_rc, is_fresh, mut escapes) = classify_initial_values(module, &tree);
    let mut dsu = Dsu::new(nv);

    for (rid, reg) in module.regions.iter_enumerated() {
        if reg.kind == RegionKind::Function {
            for &rv in &reg.results {
                if is_rc[rv.index()] {
                    escapes[rv.index()] = true;
                }
            }
        }
        for &nid in &reg.nodes {
            link_node_edges(module, &tree, rid, nid, &is_rc, &mut dsu, &mut escapes);
            if let Some(nops) = rc_plan.node(nid) {
                for &op in &nops.pre {
                    if let RcOp::TryReuse { from, target_node } = op
                        && let Some(&ov) = module.node_outputs(target_node).and_then(|o| o.first())
                        && is_rc[from.index()]
                        && is_rc[ov.index()]
                    {
                        dsu.union(from.index(), ov.index());
                    }
                }
            }
        }
    }

    let mut comp_escaped = vec![false; nv];
    let mut comp_min_reg: Vec<Option<RegionId>> = vec![None; nv];
    let mut comp_members: Vec<Vec<ValueId>> = vec![Vec::new(); nv];
    for idx in 0..nv {
        if !is_rc[idx] {
            continue;
        }
        let vid = ValueId(idx as u32);
        let root = dsu.find(idx);
        comp_escaped[root] |= escapes[idx];
        let Some(vdef) = module.values.get(vid) else {
            continue;
        };
        let def_reg = vdef.region;
        if comp_min_reg[root].is_none_or(|c| tree.depth[def_reg.index()] < tree.depth[c.index()]) {
            comp_min_reg[root] = Some(def_reg);
        }
        comp_members[root].push(vid);
    }

    validate_component_containment(
        module,
        &tree,
        &is_rc,
        &mut dsu,
        &comp_members,
        &comp_min_reg,
        &mut comp_escaped,
    );
    build_region_arena_plan(
        comp_members,
        &comp_min_reg,
        &comp_escaped,
        &is_fresh,
        mem_plan,
    )
}
