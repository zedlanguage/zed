//! Certified `O(V + E)` `StaticPlacement::RegionArena` connected-component planner
//! for the Unified Memory Plan (`design/05-10` §3.3, UMP-3B).

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_hash::{Digest, Domain, Hasher};

use crate::ir::{NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ValueOrigin, ZirModule};
use crate::memory_plan::classify::{is_fresh_unique_node_output, prim_links_slot0_only};
use crate::memory_plan::{StaticMemoryPlan, StaticPlacement};
use crate::memory_plan_arena_tree::{Dsu, RegionTree};
use crate::memory_plan_ops::{escapes_container_elements, is_linear_cow_mutator};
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
                | PrimOp::BytesSlice
                | PrimOp::SeqSlice
                | PrimOp::StrSlice
                | PrimOp::ArrayPop
                | PrimOp::TupleGet(_)
                | PrimOp::ArrayGet
                | PrimOp::RecordGet(_)
                | PrimOp::MapGet
                | PrimOp::AtomPayload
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
    let Some(n) = module.nodes.get(node) else {
        return false;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    let outs = module.node_outputs(node).unwrap_or(&[]);
    is_fresh_unique_node_output(module, n.kind, ins, outs)
        || matches!(n.kind, NodeKind::Prim(op) if is_linear_cow_mutator(op))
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

struct ArenaGraph {
    is_rc: Vec<bool>,
    is_fresh: Vec<bool>,
    escapes: Vec<bool>,
    dsu: Dsu,
}

impl ArenaGraph {
    fn new(module: &ZirModule, tree: &RegionTree) -> Self {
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
        Self {
            is_rc,
            is_fresh,
            escapes,
            dsu: Dsu::new(nv),
        }
    }

    fn union_if_rc(&mut self, a: ValueId, b: ValueId) {
        if self.is_rc[a.index()] && self.is_rc[b.index()] {
            self.dsu.union(a.index(), b.index());
        }
    }

    fn union_pairs(&mut self, a: &[ValueId], b: &[ValueId]) {
        for (&va, &vb) in a.iter().zip(b.iter()) {
            self.union_if_rc(va, vb);
        }
    }

    fn link_rc_ops(&mut self, module: &ZirModule, ops: &[RcOp]) {
        for &op in ops {
            match op {
                RcOp::TryReuse { from, target_node } => {
                    if let Some(&ov) = module.node_outputs(target_node).and_then(|o| o.first()) {
                        self.union_if_rc(from, ov);
                    }
                }
                RcOp::DismantleTake { agg, dst, .. } => self.union_if_rc(agg, dst),
                RcOp::Restitute { value, .. }
                    if value.index() < self.escapes.len() && self.is_rc[value.index()] =>
                {
                    self.escapes[value.index()] = true;
                }
                _ => {}
            }
        }
    }

    fn link_node(&mut self, module: &ZirModule, tree: &RegionTree, rid: RegionId, nid: NodeId) {
        let Some(node) = module.nodes.get(nid) else {
            return;
        };
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        let ridx = rid.index();
        let blocked = ridx >= tree.in_crypto.len() || tree.in_crypto[ridx] || tree.in_par[ridx];
        if blocked {
            for &iv in ins {
                if self.is_rc[iv.index()] {
                    self.escapes[iv.index()] = true;
                }
            }
        }
        self.link_kind(module, rid, node.kind, ins, outs);
    }

    fn link_kind(
        &mut self,
        module: &ZirModule,
        rid: RegionId,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[ValueId],
    ) {
        match kind {
            NodeKind::Apply { .. }
            | NodeKind::PortCall { .. }
            | NodeKind::Return
            | NodeKind::ParBool { .. }
            | NodeKind::ParFork { .. }
            | NodeKind::DagSchedule { .. } => {
                for &iv in ins {
                    if self.is_rc[iv.index()] {
                        self.escapes[iv.index()] = true;
                    }
                }
            }
            NodeKind::Prim(PrimOp::WriteHoleSlot) => {
                for &cell in [ins.first()].into_iter().flatten() {
                    for &iv in &ins[1..] {
                        self.union_if_rc(cell, iv);
                    }
                }
            }
            NodeKind::Prim(op) if prim_links_heap_values(op) => {
                let srcs = if prim_links_slot0_only(op) {
                    &ins[..ins.len().min(1)]
                } else {
                    ins
                };
                for &ov in outs {
                    for &iv in srcs {
                        self.union_if_rc(iv, ov);
                    }
                }
            }
            NodeKind::LoadParam { index } => {
                if let Some(pv) = module
                    .regions
                    .get(rid)
                    .and_then(|r| r.params.get(index as usize))
                    .copied()
                {
                    for &ov in outs {
                        self.union_if_rc(pv, ov);
                    }
                }
            }
            NodeKind::Const(_) | NodeKind::Prim(_) => {}
            _ => self.link_structured(module, kind, ins, outs),
        }
    }

    fn link_structured(
        &mut self,
        module: &ZirModule,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[ValueId],
    ) {
        match kind {
            NodeKind::Lambda { body, .. } => {
                if let Some(&lo) = outs.first() {
                    for &iv in ins {
                        self.union_if_rc(iv, lo);
                    }
                    for reg in [module.regions.get(body)].into_iter().flatten() {
                        for &rv in &reg.results {
                            self.union_if_rc(rv, lo);
                        }
                    }
                }
            }
            NodeKind::Gamma { branches } => {
                let fwd = if ins.len() > 1 { &ins[1..] } else { &[] };
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    for reg in [module.regions.get(br)].into_iter().flatten() {
                        self.union_pairs(fwd, &reg.params);
                        self.union_pairs(&reg.results, outs);
                    }
                }
            }
            NodeKind::Theta { body } => {
                for reg in [module.regions.get(body)].into_iter().flatten() {
                    let tail = if reg.results.len() > 1 {
                        &reg.results[1..]
                    } else {
                        &[]
                    };
                    self.union_pairs(ins, &reg.params);
                    self.union_pairs(tail, &reg.params);
                    self.union_pairs(tail, outs);
                }
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                for reg in [module.regions.get(body)].into_iter().flatten() {
                    self.union_pairs(ins, &reg.params);
                    self.union_pairs(&reg.results, outs);
                }
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    for hreg in [module.regions.get(arm.handler)].into_iter().flatten() {
                        self.union_pairs(&hreg.results, outs);
                    }
                }
                if let Some(dr) = default_arm
                    && let Some(dreg) = module.regions.get(dr)
                {
                    self.union_pairs(&dreg.results, outs);
                }
            }
            _ => {}
        }
    }

    fn validate_containment(
        &mut self,
        module: &ZirModule,
        tree: &RegionTree,
        comp_members: &[Vec<ValueId>],
        comp_min_reg: &[Option<RegionId>],
        comp_escaped: &mut [bool],
    ) {
        for (root, members) in comp_members.iter().enumerate() {
            let Some(enc) = comp_min_reg[root] else {
                continue;
            };
            if members.is_empty() || comp_escaped[root] {
                continue;
            }
            for &vid in members {
                let Some(vdef) = module.values.get(vid) else {
                    continue;
                };
                let crosses_theta = tree.nearest_theta[vdef.region.index()]
                    .is_some_and(|t| tree.depth[t.index()] > tree.depth[enc.index()]);
                if !tree.is_ancestor(enc, vdef.region) || crosses_theta {
                    comp_escaped[root] = true;
                    break;
                }
            }
        }
        for (rid, reg) in module.regions.iter_enumerated() {
            for &rv in &reg.results {
                if self.is_rc[rv.index()] {
                    let root = self.dsu.find(rv.index());
                    if comp_min_reg[root].is_some_and(|enc| tree.is_ancestor(rid, enc)) {
                        comp_escaped[root] = true;
                    }
                }
            }
            for &nid in &reg.nodes {
                for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                    if self.is_rc[iv.index()] {
                        let root = self.dsu.find(iv.index());
                        if comp_min_reg[root].is_some_and(|enc| !tree.is_ancestor(enc, rid)) {
                            comp_escaped[root] = true;
                        }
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
        let Some(enclosing_region) = comp_min_reg[root] else {
            continue;
        };
        if members.is_empty() || comp_escaped[root] {
            continue;
        }
        let mut promoted = Vec::new();
        for vid in members {
            if is_fresh[vid.index()] && mem_plan.placement(vid) == StaticPlacement::Heap {
                let pl = StaticPlacement::RegionArena { enclosing_region };
                mem_plan.value_placement.insert(vid, pl);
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
    let mut g = ArenaGraph::new(module, &tree);

    for (rid, reg) in module.regions.iter_enumerated() {
        if reg.kind == RegionKind::Function {
            for &rv in &reg.results {
                if g.is_rc[rv.index()] {
                    g.escapes[rv.index()] = true;
                }
            }
        }
        if let Some(rplan) = rc_plan.region(rid) {
            g.link_rc_ops(module, &rplan.entry_ops);
            g.link_rc_ops(module, &rplan.exit_ops);
        }
        for &nid in &reg.nodes {
            g.link_node(module, &tree, rid, nid);
            if let Some(nops) = rc_plan.node(nid) {
                g.link_rc_ops(module, &nops.pre);
                g.link_rc_ops(module, &nops.post);
            }
        }
    }

    let mut comp_escaped = vec![false; nv];
    let mut comp_min_reg: Vec<Option<RegionId>> = vec![None; nv];
    let mut comp_members: Vec<Vec<ValueId>> = vec![Vec::new(); nv];
    for idx in 0..nv {
        if !g.is_rc[idx] {
            continue;
        }
        let vid = ValueId(idx as u32);
        let root = g.dsu.find(idx);
        comp_escaped[root] |= g.escapes[idx];
        let Some(vdef) = module.values.get(vid) else {
            continue;
        };
        let def_reg = vdef.region;
        if comp_min_reg[root].is_none_or(|c| tree.depth[def_reg.index()] < tree.depth[c.index()]) {
            comp_min_reg[root] = Some(def_reg);
        }
        comp_members[root].push(vid);
    }

    g.validate_containment(
        module,
        &tree,
        &comp_members,
        &comp_min_reg,
        &mut comp_escaped,
    );
    build_region_arena_plan(
        comp_members,
        &comp_min_reg,
        &comp_escaped,
        &g.is_fresh,
        mem_plan,
    )
}
