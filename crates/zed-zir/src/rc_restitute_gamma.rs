//! Shape 2 (`Gamma` tag-guard) outcome-conditioned argument restitution planning (§2.4.1).

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::FastHashMap;

use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::rc_borrow::BorrowPlan;
use crate::rc_liveness::{LastUseSite, ModuleLiveness, collect_child_regions};
use crate::rc_outcomes::{GammaTagGuard, ModuleOutcomes};
use crate::rc_plan::OwnershipMode;
use crate::rc_restitute_plan::{
    RestituteEntry, RestitutionPlan, is_live_after_in, register_restituted_call,
};

/// Per-region `O(V + E)` schedule and value-use index for non-interference
/// queries between `source_node` and a `Gamma` tag guard (`O(log deg)` per check).
pub(crate) struct RegionUseIndex {
    pos_of: FastHashMap<NodeId, usize>,
    child_owner_pos: FastHashMap<RegionId, usize>,
    direct_uses: FastHashMap<ValueId, Vec<usize>>,
    child_uses: FastHashMap<ValueId, Vec<usize>>,
}

impl RegionUseIndex {
    pub(crate) fn build(module: &ZirModule, node_order: &[NodeId]) -> Self {
        let mut pos_of = FastHashMap::default();
        pos_of.reserve(node_order.len());
        let mut child_owner_pos = FastHashMap::default();
        let mut direct_uses: FastHashMap<ValueId, Vec<usize>> = FastHashMap::default();
        let mut children = Vec::new();
        for (pos, &nid) in node_order.iter().enumerate() {
            pos_of.insert(nid, pos);
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                let list = direct_uses.entry(iv).or_default();
                if list.last() != Some(&pos) {
                    list.push(pos);
                }
            }
            if let Some(node) = module.nodes.get(nid) {
                if let NodeKind::LoadParam { index } = node.kind
                    && let Some(&pv) = module
                        .regions
                        .get(node.region)
                        .and_then(|r| r.params.get(index as usize))
                {
                    let list = direct_uses.entry(pv).or_default();
                    if list.last() != Some(&pos) {
                        list.push(pos);
                    }
                }
                children.clear();
                let _ = collect_child_regions(module, node.kind, &mut children);
                for &c in &children {
                    child_owner_pos.insert(c, pos);
                }
            }
        }
        Self {
            pos_of,
            child_owner_pos,
            direct_uses,
            child_uses: FastHashMap::default(),
        }
    }

    #[inline]
    pub(crate) fn pos_of(&self, nid: NodeId) -> Option<usize> {
        self.pos_of.get(&nid).copied()
    }

    pub(crate) fn used_strictly_between(
        &mut self,
        rid: RegionId,
        liveness: &ModuleLiveness,
        vid: ValueId,
        src_pos: usize,
        gamma_pos: usize,
    ) -> bool {
        if self
            .direct_uses
            .get(&vid)
            .is_some_and(|ps| has_pos_between(ps, src_pos, gamma_pos))
        {
            return true;
        }
        if self.child_owner_pos.is_empty() {
            return false;
        }
        let child_owner_pos = &self.child_owner_pos;
        let ps = self.child_uses.entry(vid).or_insert_with(|| {
            let hits = liveness.collect_child_uses_for_tracked(rid, &[vid]);
            let mut positions: Vec<usize> = hits
                .keys()
                .filter_map(|c| child_owner_pos.get(c).copied())
                .collect();
            positions.sort_unstable();
            positions.dedup();
            positions
        });
        has_pos_between(ps, src_pos, gamma_pos)
    }
}

#[inline]
fn has_pos_between(positions: &[usize], lo_excl: usize, hi_excl: usize) -> bool {
    let idx = positions.partition_point(|&p| p <= lo_excl);
    positions.get(idx).is_some_and(|&p| p < hi_excl)
}

#[expect(
    clippy::too_many_arguments,
    reason = "Shape 2 Gamma tag-guard restitution checks exclusivity between source_node and Gamma branches"
)]
pub(crate) fn try_gamma_tag_restitution(
    module: &ZirModule,
    rid: RegionId,
    gamma_nid: NodeId,
    gamma_pos: u32,
    src_pos: usize,
    guard: GammaTagGuard,
    brs: &[RegionId],
    gamma_inputs: &[ValueId],
    use_idx: &mut RegionUseIndex,
    owned_in_rid: &BTreeSet<ValueId>,
    outer_last: &BTreeMap<ValueId, LastUseSite>,
    liveness: &ModuleLiveness,
    borrows: &mut BorrowPlan,
    outcomes: &ModuleOutcomes,
    plan: &mut RestitutionPlan,
    already_restituted: &mut BTreeSet<ValueId>,
) {
    let src_inputs = module.node_inputs(guard.source_node).unwrap_or(&[]);
    let src_modes = borrows.node_inputs(guard.source_node).to_vec();
    let matched_br = brs[guard.matched_branch];
    let other_br = brs[guard.other_branch];

    for (slot, &v) in src_inputs.iter().enumerate() {
        if !is_gamma_slot_eligible(
            module,
            rid,
            slot,
            v,
            gamma_pos,
            src_pos,
            guard,
            src_inputs,
            &src_modes,
            gamma_inputs,
            use_idx,
            owned_in_rid,
            outer_last,
            liveness,
            outcomes,
        ) {
            continue;
        }
        let fwd_slots: Vec<usize> = gamma_inputs
            .iter()
            .skip(1)
            .enumerate()
            .filter_map(|(s, &x)| (x == v).then_some(s))
            .collect();
        if fwd_slots.is_empty() {
            try_gamma_outer_restitution(
                guard,
                slot,
                v,
                gamma_nid,
                matched_br,
                other_br,
                liveness,
                plan,
                already_restituted,
            );
        } else if fwd_slots.len() == 1 {
            try_record_gamma_restitute_fwd(
                module,
                guard,
                slot,
                fwd_slots[0],
                v,
                gamma_nid,
                matched_br,
                other_br,
                liveness,
                borrows,
                plan,
                already_restituted,
            );
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "commits outer-capture Gamma tag-guard restitution when exclusively live in matched_br"
)]
fn try_gamma_outer_restitution(
    guard: GammaTagGuard,
    slot: usize,
    v: ValueId,
    gamma_nid: NodeId,
    matched_br: RegionId,
    other_br: RegionId,
    liveness: &ModuleLiveness,
    plan: &mut RestitutionPlan,
    already_restituted: &mut BTreeSet<ValueId>,
) {
    let in_matched = liveness.region_subtree_uses(matched_br, v);
    let in_other = liveness.region_subtree_uses(other_br, v);
    if in_matched && !in_other {
        record_gamma_restitute_outer(
            guard,
            slot,
            v,
            gamma_nid,
            matched_br,
            plan,
            already_restituted,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks single-owned-slot, sole-tag, and non-interference conditions for Gamma restitution"
)]
fn is_gamma_slot_eligible(
    module: &ZirModule,
    rid: RegionId,
    slot: usize,
    v: ValueId,
    gamma_pos: u32,
    src_pos: usize,
    guard: GammaTagGuard,
    src_inputs: &[ValueId],
    src_modes: &[OwnershipMode],
    gamma_inputs: &[ValueId],
    use_idx: &mut RegionUseIndex,
    owned_in_rid: &BTreeSet<ValueId>,
    outer_last: &BTreeMap<ValueId, LastUseSite>,
    liveness: &ModuleLiveness,
    outcomes: &ModuleOutcomes,
) -> bool {
    if slot >= 64
        || src_modes.get(slot).copied() != Some(OwnershipMode::Owned)
        || !owned_in_rid.contains(&v)
        || is_live_after_in(module, rid, liveness, outer_last, v, gamma_pos)
        || gamma_inputs.first() == Some(&v)
    {
        return false;
    }
    if src_inputs.iter().filter(|&&x| x == v).count() != 1 {
        return false;
    }
    if outcomes.node_untouched_tags(module, guard.source_node, slot) != vec![guard.tag] {
        return false;
    }
    !use_idx.used_strictly_between(rid, liveness, v, src_pos, gamma_pos as usize)
}

fn record_gamma_restitute_outer(
    guard: GammaTagGuard,
    slot: usize,
    v: ValueId,
    gamma_nid: NodeId,
    matched_br: RegionId,
    plan: &mut RestitutionPlan,
    already_restituted: &mut BTreeSet<ValueId>,
) {
    already_restituted.insert(v);
    plan.gamma_source_moves
        .entry(guard.source_node)
        .or_default()
        .insert(v);
    plan.gamma_consumed_by_source
        .entry(gamma_nid)
        .or_default()
        .insert(v);
    plan.push_restituted(
        matched_br,
        RestituteEntry {
            value: v,
            source_node: guard.source_node,
            tag: guard.tag,
        },
    );
    register_restituted_call(plan, guard.source_node, slot, &[guard.tag], Vec::new());
}

#[expect(
    clippy::too_many_arguments,
    reason = "validates and commits forwarded-param Gamma tag-guard restitution"
)]
fn try_record_gamma_restitute_fwd(
    module: &ZirModule,
    guard: GammaTagGuard,
    slot: usize,
    fslot: usize,
    v: ValueId,
    gamma_nid: NodeId,
    matched_br: RegionId,
    other_br: RegionId,
    liveness: &ModuleLiveness,
    borrows: &mut BorrowPlan,
    plan: &mut RestitutionPlan,
    already_restituted: &mut BTreeSet<ValueId>,
) {
    let m_used = liveness
        .region(matched_br)
        .is_some_and(|r| r.live_in_params.contains(fslot));
    let o_used = liveness
        .region(other_br)
        .is_some_and(|r| r.live_in_params.contains(fslot));
    let in_any_outer =
        liveness.region_subtree_uses(matched_br, v) || liveness.region_subtree_uses(other_br, v);
    if !m_used || o_used || in_any_outer {
        return;
    }
    let (Some(&mp), Some(&op)) = (
        module
            .regions
            .get(matched_br)
            .and_then(|r| r.params.get(fslot)),
        module
            .regions
            .get(other_br)
            .and_then(|r| r.params.get(fslot)),
    ) else {
        return;
    };

    already_restituted.insert(v);
    plan.gamma_source_moves
        .entry(guard.source_node)
        .or_default()
        .insert(v);
    plan.gamma_consumed_by_source
        .entry(gamma_nid)
        .or_default()
        .insert(v);
    if let Some(modes) = borrows.node_input_modes.get_mut(gamma_nid)
        && let Some(m) = modes.get_mut(fslot + 1)
    {
        *m = OwnershipMode::Borrowed;
    }
    if let Some(modes) = borrows.region_param_modes.get_mut(matched_br)
        && let Some(m) = modes.get_mut(fslot)
    {
        *m = OwnershipMode::Borrowed;
    }
    if let Some(modes) = borrows.region_param_modes.get_mut(other_br)
        && let Some(m) = modes.get_mut(fslot)
    {
        *m = OwnershipMode::Borrowed;
    }
    plan.push_restituted(
        matched_br,
        RestituteEntry {
            value: mp,
            source_node: guard.source_node,
            tag: guard.tag,
        },
    );
    if let Some(dead) = plan.region_dead_values.get_mut(other_br) {
        dead.insert(op);
    }
    register_restituted_call(plan, guard.source_node, slot, &[guard.tag], Vec::new());
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::Span;

    use super::*;
    use crate::builder::{ModuleBuilder, ParamSpec};
    use crate::ir::PrimOp;
    use crate::rc_liveness::analyze_liveness;
    use crate::{EdgeFact, ZirType};

    fn ok<T, E: std::fmt::Debug>(r: Result<T, E>) -> T {
        r.expect("valid test ZIR")
    }

    #[test]
    fn region_use_index_covers_load_param_dup_uses_and_empty_children() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let mut b = ModuleBuilder::new();
        let (_, rid, ps) = ok(b.begin_function(
            interner.intern("f"),
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            true,
            sp,
        ));
        let (n0, v0) = ok(b.emit_prim(rid, PrimOp::Add, &[ps[0], ps[0]], int_f.clone(), sp));
        let (n1, v1) = ok(b.emit_load_param(rid, 0, int_f.clone(), sp));
        let (n2, v2) = ok(b.emit_prim(rid, PrimOp::Add, &[v0, v1], int_f, sp));
        ok(b.set_region_results(rid, &[v2]));
        let module = b.finish();
        let liveness = ok(analyze_liveness(&module));
        let order = [n0, n1, n2];
        let mut idx = RegionUseIndex::build(&module, &order);
        assert!(
            idx.pos_of(n1) == Some(1)
                && idx.used_strictly_between(rid, &liveness, ps[0], 0, 2)
                && !idx.used_strictly_between(rid, &liveness, ps[1], 0, 2)
                && !has_pos_between(&[0, 2], 0, 2)
        );
    }
}
