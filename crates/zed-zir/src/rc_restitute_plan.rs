//! Pre-insertion planning of `Gamma` outer-capture ownership moves and §2.4.1
//! outcome-conditioned argument restitution (`ElseHandle` and `Gamma` tag guards).

use std::collections::{BTreeMap, BTreeSet};

use zed_ds::DenseMap;
use zed_intern::SymId;

use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::rc_borrow::{BorrowPlan, value_needs_rc};
use crate::rc_liveness::{LastUseSite, ModuleLiveness, collect_child_regions};
use crate::rc_outcomes::{ModuleOutcomes, RestitutedCallSite, detect_gamma_tag_guard};
use crate::rc_plan::OwnershipMode;
use crate::rc_restitute_else::plan_else_node;
use crate::rc_restitute_gamma::try_gamma_tag_restitution;

/// Single restituted value entry scheduled at the entry of a handler or branch region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RestituteEntry {
    pub(crate) value: ValueId,
    pub(crate) source_node: NodeId,
    pub(crate) tag: SymId,
}

/// Complete pre-insertion ownership-transfer and restitution plan for `plan_module_rc`.
#[derive(Clone, Debug, Default)]
pub(crate) struct RestitutionPlan {
    /// Outer-captured values moved `Owned` into a `Gamma` or `ElseHandle` node.
    pub(crate) moved_outer: BTreeMap<NodeId, Vec<ValueId>>,
    /// Outer values entering a region as `Owned` (from enclosing `Gamma` or `ElseHandle` body).
    pub(crate) region_owned_outer: DenseMap<RegionId, Vec<ValueId>>,
    /// Values entering a handler/branch region via `RcOp::Restitute` in `entry_ops`.
    pub(crate) region_restituted: DenseMap<RegionId, Vec<RestituteEntry>>,
    /// Values whose ownership in a child region is dead (consumed by `ElseBody` or `Gamma`
    /// source call and NOT restituted into this particular arm/branch).
    pub(crate) region_dead_values: DenseMap<RegionId, BTreeSet<ValueId>>,
    /// `(source_node, value)` pairs whose post-source use is strictly inside a restituted
    /// `Gamma` branch, so `source_node` moves `value` owned with zero `Dup`.
    pub(crate) gamma_source_moves: BTreeMap<NodeId, BTreeSet<ValueId>>,
    /// `(gamma_node, value)` pairs already moved at `source_node` so `gamma_node` neither
    /// tallies nor drops `value` in its parent region.
    pub(crate) gamma_consumed_by_source: BTreeMap<NodeId, BTreeSet<ValueId>>,
    /// Active restituting call/primitive sites recorded on [`crate::ModuleRcPlan`].
    pub(crate) restituted_calls: BTreeMap<NodeId, RestitutedCallSite>,
}

impl RestitutionPlan {
    pub(crate) fn is_owned_outer(&self, rid: RegionId, vid: ValueId) -> bool {
        self.region_owned_outer
            .get(rid)
            .is_some_and(|vs| vs.contains(&vid))
    }

    pub(crate) fn is_restituted_in(&self, rid: RegionId, vid: ValueId) -> bool {
        self.region_restituted
            .get(rid)
            .is_some_and(|rs| rs.iter().any(|r| r.value == vid))
    }

    pub(crate) fn is_dead_in(&self, rid: RegionId, vid: ValueId) -> bool {
        self.region_dead_values
            .get(rid)
            .is_some_and(|s| s.contains(&vid))
    }
}

/// Computes `Gamma` outer-capture moves and §2.4.1 restitution plans in a single
/// top-down preorder pass (`O(V + E)`), upgrading restituted `ElseHandle` forwarded
/// parameter modes in `borrows` where applicable.
pub(crate) fn plan_restitutions(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    borrows: &mut BorrowPlan,
    outcomes: &ModuleOutcomes,
) -> RestitutionPlan {
    let mut plan = RestitutionPlan {
        region_owned_outer: DenseMap::with_capacity(module.regions.len()),
        region_restituted: DenseMap::with_capacity(module.regions.len()),
        region_dead_values: DenseMap::with_capacity(module.regions.len()),
        ..RestitutionPlan::default()
    };
    for (rid, _) in module.regions.iter_enumerated() {
        plan.region_owned_outer.insert(rid, Vec::new());
        plan.region_restituted.insert(rid, Vec::new());
        plan.region_dead_values.insert(rid, BTreeSet::new());
    }

    for &rid in liveness.region_postorder.iter().rev() {
        plan_region_restitutions(module, rid, liveness, borrows, outcomes, &mut plan);
    }
    plan
}

/// Computes local [`LastUseSite`] within `rid` for outer values that entered `rid`
/// as `Owned` or `Restitute` (since `liveness.last_use` tracks only defining-region sites).
pub(crate) fn compute_local_outer_last_use(
    module: &ZirModule,
    rid: RegionId,
    liveness: &ModuleLiveness,
    tracked: &[ValueId],
) -> BTreeMap<ValueId, LastUseSite> {
    let mut out = BTreeMap::new();
    if tracked.is_empty() {
        return out;
    }
    let tracked_set: BTreeSet<ValueId> = tracked.iter().copied().collect();
    for &v in &tracked_set {
        out.insert(v, LastUseSite::Unused);
    }
    let Some(region) = module.regions.get(rid) else {
        return out;
    };
    let Some(reg_live) = liveness.region(rid) else {
        return out;
    };
    for &res in &region.results {
        if tracked_set.contains(&res) {
            out.insert(res, LastUseSite::RegionExit);
        }
    }
    let mut child_buf = Vec::new();
    for (pos_u, &nid) in reg_live.node_order.iter().enumerate().rev() {
        let site = LastUseSite::Node {
            node: nid,
            pos: u32::try_from(pos_u).unwrap_or(u32::MAX),
        };
        for &inp in module.node_inputs(nid).unwrap_or(&[]) {
            if out.get(&inp) == Some(&LastUseSite::Unused) {
                out.insert(inp, site);
            }
        }
        if let Some(node) = module.nodes.get(nid) {
            child_buf.clear();
            let _ = collect_child_regions(module, node.kind, &mut child_buf);
            for &child in &child_buf {
                if let Some(cl) = liveness.region(child) {
                    for &ov in &cl.outer_live_in {
                        if out.get(&ov) == Some(&LastUseSite::Unused) {
                            out.insert(ov, site);
                        }
                    }
                }
            }
        }
    }
    out
}

pub(crate) fn is_live_after_in(
    module: &ZirModule,
    rid: RegionId,
    liveness: &ModuleLiveness,
    outer_last: &BTreeMap<ValueId, LastUseSite>,
    vid: ValueId,
    pos: u32,
) -> bool {
    let site = if module.values.get(vid).is_some_and(|d| d.region == rid) {
        liveness.last_use(vid)
    } else {
        outer_last.get(&vid).copied().unwrap_or(LastUseSite::Unused)
    };
    match site {
        LastUseSite::Unused => false,
        LastUseSite::Node { pos: last, .. } => last > pos,
        LastUseSite::RegionExit => true,
    }
}

pub(crate) fn register_restituted_call(
    plan: &mut RestitutionPlan,
    call_nid: NodeId,
    slot: usize,
    tags: &[SymId],
    unhandled_drops: Vec<(ValueId, SymId)>,
) {
    let entry = plan
        .restituted_calls
        .entry(call_nid)
        .or_insert_with(|| RestitutedCallSite {
            slot_mask: 0,
            tags: Vec::new(),
            unhandled_drops: Vec::new(),
        });
    entry.slot_mask |= 1u64 << slot;
    for &t in tags {
        if !entry.tags.contains(&t) {
            entry.tags.push(t);
        }
    }
    for drop_pair in unhandled_drops {
        if !entry.unhandled_drops.contains(&drop_pair) {
            entry.unhandled_drops.push(drop_pair);
        }
    }
}

pub(crate) fn node_children_mention(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    nid: NodeId,
    vid: ValueId,
) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return false;
    };
    let mut children = Vec::new();
    let _ = collect_child_regions(module, node.kind, &mut children);
    children.iter().any(|&c| {
        liveness
            .region(c)
            .is_some_and(|r| r.outer_live_in.binary_search(&vid).is_ok())
    })
}

fn collect_owned_in_region(
    module: &ZirModule,
    rid: RegionId,
    borrows: &BorrowPlan,
    plan: &RestitutionPlan,
) -> (BTreeSet<ValueId>, Vec<ValueId>) {
    let mut owned = BTreeSet::new();
    let mut outer_owned = Vec::new();
    let pmodes = borrows.region_params(rid);
    for (idx, &p) in module
        .regions
        .get(rid)
        .into_iter()
        .flat_map(|r| r.params.iter())
        .enumerate()
    {
        if value_needs_rc(module, p) && pmodes.get(idx).copied() == Some(OwnershipMode::Owned) {
            owned.insert(p);
        }
    }
    for &nid in module
        .regions
        .get(rid)
        .into_iter()
        .flat_map(|r| r.nodes.iter())
    {
        for &ov in module.node_outputs(nid).unwrap_or(&[]) {
            if value_needs_rc(module, ov) {
                owned.insert(ov);
            }
        }
    }
    for &v in plan
        .region_owned_outer
        .get(rid)
        .into_iter()
        .flat_map(|vs| vs.iter())
    {
        owned.insert(v);
        outer_owned.push(v);
    }
    for r in plan
        .region_restituted
        .get(rid)
        .into_iter()
        .flat_map(|rs| rs.iter())
    {
        owned.insert(r.value);
        outer_owned.push(r.value);
    }
    outer_owned.sort_unstable();
    outer_owned.dedup();
    (owned, outer_owned)
}

fn plan_region_restitutions(
    module: &ZirModule,
    rid: RegionId,
    liveness: &ModuleLiveness,
    borrows: &mut BorrowPlan,
    outcomes: &ModuleOutcomes,
    plan: &mut RestitutionPlan,
) {
    let Some(reg_live) = liveness.region(rid) else {
        return;
    };
    let node_order = reg_live.node_order.clone();
    let (owned_in_rid, outer_owned_list) = collect_owned_in_region(module, rid, borrows, plan);
    if owned_in_rid.is_empty() {
        return;
    }
    let outer_last = compute_local_outer_last_use(module, rid, liveness, &outer_owned_list);
    let mut pos_of: BTreeMap<NodeId, usize> = BTreeMap::new();
    for (p, &nid) in node_order.iter().enumerate() {
        pos_of.insert(nid, p);
    }

    for (pos_u, &nid) in node_order.iter().enumerate() {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        let pos = u32::try_from(pos_u).unwrap_or(u32::MAX);
        match node.kind {
            NodeKind::Gamma { branches } => {
                plan_gamma_node(
                    module,
                    rid,
                    nid,
                    pos,
                    branches,
                    &node_order,
                    &pos_of,
                    &owned_in_rid,
                    &outer_last,
                    liveness,
                    borrows,
                    outcomes,
                    plan,
                );
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                plan_else_node(
                    module,
                    rid,
                    nid,
                    pos,
                    body,
                    arms,
                    default_arm,
                    &owned_in_rid,
                    &outer_last,
                    liveness,
                    borrows,
                    outcomes,
                    plan,
                );
            }
            _ => {}
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "Gamma planner evaluates Shape 2 tag-guard restitution and outer-capture ownership transfer"
)]
fn plan_gamma_node(
    module: &ZirModule,
    rid: RegionId,
    nid: NodeId,
    pos: u32,
    branches: crate::ir::IdSpan,
    node_order: &[NodeId],
    pos_of: &BTreeMap<NodeId, usize>,
    owned_in_rid: &BTreeSet<ValueId>,
    outer_last: &BTreeMap<ValueId, LastUseSite>,
    liveness: &ModuleLiveness,
    borrows: &mut BorrowPlan,
    outcomes: &ModuleOutcomes,
    plan: &mut RestitutionPlan,
) {
    let brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let mut already_restituted = BTreeSet::new();

    if let Some(guard) = detect_gamma_tag_guard(module, outcomes, nid, branches)
        && let Some(&src_pos) = pos_of.get(&guard.source_node)
        && src_pos < pos as usize
    {
        try_gamma_tag_restitution(
            module,
            rid,
            nid,
            pos,
            src_pos,
            guard,
            &brs,
            &inputs,
            node_order,
            owned_in_rid,
            outer_last,
            liveness,
            borrows,
            outcomes,
            plan,
            &mut already_restituted,
        );
    }

    let mut outer_cands = BTreeSet::new();
    for &br in &brs {
        if let Some(bl) = liveness.region(br) {
            for &ov in &bl.outer_live_in {
                if owned_in_rid.contains(&ov)
                    && !inputs.contains(&ov)
                    && !already_restituted.contains(&ov)
                    && !is_live_after_in(module, rid, liveness, outer_last, ov, pos)
                {
                    outer_cands.insert(ov);
                }
            }
        }
    }
    for ov in outer_cands {
        if brs
            .iter()
            .any(|&br| region_demands_owned(module, liveness, borrows, br, ov))
        {
            plan.moved_outer.entry(nid).or_default().push(ov);
            for &br in &brs {
                if let Some(slot) = plan.region_owned_outer.get_mut(br) {
                    slot.push(ov);
                }
            }
        }
    }
}

pub(crate) fn region_demands_owned(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    borrows: &BorrowPlan,
    root_rid: RegionId,
    ov: ValueId,
) -> bool {
    let mut stack = vec![root_rid];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        if reg.results.contains(&ov) {
            return true;
        }
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            let modes = borrows.node_inputs(nid);
            if ins
                .iter()
                .enumerate()
                .any(|(s, &x)| x == ov && modes.get(s).copied() == Some(OwnershipMode::Owned))
            {
                return true;
            }
            match node.kind {
                NodeKind::Gamma { branches } => {
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        if liveness
                            .region(br)
                            .is_some_and(|r| r.outer_live_in.binary_search(&ov).is_ok())
                        {
                            stack.push(br);
                        }
                    }
                }
                NodeKind::ElseHandle { body, .. }
                    if liveness
                        .region(body)
                        .is_some_and(|r| r.outer_live_in.binary_search(&ov).is_ok()) =>
                {
                    stack.push(body);
                }
                _ => {}
            }
        }
    }
    false
}
