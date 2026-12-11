//! Whole-loop and recursive Perceus reuse pairing, static `AliasClass::Unique`
//! greatest-fixpoint proof, §2.4.1 restitution / §2.4.2 dismantle composition,
//! and `FrameCallable` `TryReuse` scrubbing (`O(V + E)`).

use zed_ds::{DenseMap, Id};

use crate::facts::AliasClass;
use crate::ir::{ApplyTarget, NodeKind, RegionKind, ValueId, ZirModule};
use crate::rc_borrow::value_needs_rc;
use crate::rc_model::ModuleRcPlan;
use crate::rc_plan::OwnershipMode;
use crate::rc_reuse::{RcOp, ReuseLayout, alloc_layout};

pub(crate) use super::pair_wire::compute_region_scopes;
use super::pair_wire::{mark_atom_passthrough_reads, mark_not_unique, wire_uniqueness_edges};
use super::{ClosureAllocMode, FrameCallableSite, ReuseDispatchKind, ReuseScope, ReuseSitePlan};

/// Scrubs any [`RcOp::TryReuse`] whose `from` source is a stack-allocated
/// [`ClosureAllocMode::FrameCallable`] (`REFCOUNT_FRAME = -1`),
/// replacing it with `RcOp::Drop(from)` (a runtime no-op on `REFCOUNT_FRAME`).
pub(crate) fn scrub_frame_callable_reuses(
    rc_plan: &mut ModuleRcPlan,
    closure_sites: &[FrameCallableSite],
) {
    if closure_sites
        .iter()
        .all(|c| c.alloc_mode != ClosureAllocMode::FrameCallable)
    {
        return;
    }
    let mut is_frame = vec![false; rc_plan.inferred_alias.len().max(1)];
    for cs in closure_sites {
        if cs.alloc_mode == ClosureAllocMode::FrameCallable {
            let idx = cs.lambda_value.index();
            if idx >= is_frame.len() {
                is_frame.resize(idx + 1, false);
            }
            is_frame[idx] = true;
        }
    }
    for (_, nops) in rc_plan.node_ops.iter_mut() {
        for op in &mut nops.pre {
            if let RcOp::TryReuse { from, .. } = *op
                && is_frame.get(from.index()).copied().unwrap_or(false)
            {
                *op = RcOp::Drop(from);
            }
        }
    }
}

/// Classifies every [`RcOp::TryReuse`] in `rc_plan` into a [`ReuseSitePlan`]
/// with enclosing scope, static vs dynamic `rc == 1` dispatch, and composition flags.
pub(crate) fn classify_reuse_sites(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    closure_sites: &[FrameCallableSite],
) -> Vec<ReuseSitePlan> {
    let static_unique = prove_static_uniqueness(module, rc_plan, layouts, closure_sites);
    let region_scopes = compute_region_scopes(module);
    let dismantled = collect_dismantled_values(rc_plan);
    let region_restituted = compute_region_restituted_mask(module, rc_plan);
    let mut sites = Vec::new();

    for (rid, rplan) in rc_plan.regions.iter() {
        let scope = region_scopes
            .get(rid.index())
            .copied()
            .unwrap_or(ReuseScope::AcyclicRegion);
        let region_has_restitution = region_restituted.get(rid.index()).copied().unwrap_or(false);
        for &nid in &rplan.node_order {
            let Some(nops) = rc_plan.node(nid) else {
                continue;
            };
            for &op in &nops.pre {
                if let RcOp::TryReuse { from, target_node } = op
                    && let (Some(from_layout), Some(target_layout)) = (
                        layouts.get(from).copied().flatten(),
                        alloc_layout(module, target_node),
                    )
                {
                    let dispatch = if static_unique.get(from.index()).copied().unwrap_or(false)
                        && !rc_plan.callee_restitute.is_restitutable_value(rid, from)
                    {
                        ReuseDispatchKind::StaticUnconditionalInPlace
                    } else {
                        ReuseDispatchKind::DynamicCheckRcOne
                    };
                    sites.push(ReuseSitePlan {
                        region: rid,
                        from,
                        target_node,
                        from_layout,
                        target_layout,
                        size_class: from_layout.size_class(),
                        scope,
                        dispatch,
                        composes_with_dismantle: dismantled
                            .get(from.index())
                            .copied()
                            .unwrap_or(false),
                        respects_restitution: region_has_restitution,
                    });
                }
            }
        }
    }
    sites
}

/// Independently proves `static_unique[vid] == true` via an `O(V + E)`
/// greatest-fixpoint worklist (dual: seed `not_unique = true`, propagate forward).
pub(crate) fn prove_static_uniqueness(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    closure_sites: &[FrameCallableSite],
) -> Vec<bool> {
    let v_len = module.values.len();
    let mut not_unique = vec![false; v_len];
    let mut fwd_edges: Vec<Vec<ValueId>> = vec![Vec::new(); v_len];
    let mut queue: Vec<ValueId> = Vec::new();

    seed_non_unique_base(module, rc_plan, closure_sites, &mut not_unique, &mut queue);
    wire_uniqueness_edges(module, rc_plan, &mut not_unique, &mut fwd_edges, &mut queue);
    mark_atom_passthrough_reads(module, layouts, &mut not_unique, &mut queue);

    while let Some(v) = queue.pop() {
        for &dst in &fwd_edges[v.index()] {
            mark_not_unique(dst, &mut not_unique, &mut queue);
        }
    }

    not_unique.into_iter().map(|nu| !nu).collect()
}

fn seed_non_unique_base(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    closure_sites: &[FrameCallableSite],
    not_unique: &mut [bool],
    queue: &mut Vec<ValueId>,
) {
    for (vid, _) in module.values.iter_enumerated() {
        if !value_needs_rc(module, vid)
            || matches!(
                rc_plan.alias(vid),
                AliasClass::Shared | AliasClass::Borrowed
            )
        {
            mark_not_unique(vid, not_unique, queue);
        }
    }
    for cs in closure_sites {
        if cs.alloc_mode == ClosureAllocMode::FrameCallable {
            mark_not_unique(cs.lambda_value, not_unique, queue);
        }
    }
    for (_, rplan) in rc_plan.regions.iter() {
        for &op in rplan.entry_ops.iter().chain(rplan.exit_ops.iter()) {
            if let RcOp::Dup(v) = op {
                mark_not_unique(v, not_unique, queue);
            }
        }
    }
    for (_, nops) in rc_plan.node_ops.iter() {
        for &op in nops.pre.iter().chain(nops.post.iter()) {
            if let RcOp::Dup(v) = op {
                mark_not_unique(v, not_unique, queue);
            }
        }
    }
    seed_non_unique_params(module, rc_plan, not_unique, queue);
}

fn seed_non_unique_params(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    not_unique: &mut [bool],
    queue: &mut Vec<ValueId>,
) {
    let mut direct_call_count = vec![0usize; module.funcs.len()];
    for (_, node) in module.nodes.iter_enumerated() {
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } = node.kind
            && let Some(slot) = direct_call_count.get_mut(callee.index())
        {
            *slot += 1;
        }
    }
    for (fid, func) in module.funcs.iter_enumerated() {
        let external = func.exported
            || module.entry == Some(fid)
            || direct_call_count.get(fid.index()).copied().unwrap_or(0) == 0;
        if let Some(reg) = module.regions.get(func.body) {
            let modes = rc_plan
                .region(func.body)
                .map_or(&[][..], |rp| rp.param_modes.as_slice());
            for (slot, &pv) in reg.params.iter().enumerate() {
                if external || modes.get(slot).copied() != Some(OwnershipMode::Owned) {
                    mark_not_unique(pv, not_unique, queue);
                }
            }
        }
    }
    for (_, reg) in module.regions.iter_enumerated() {
        if matches!(
            reg.kind,
            RegionKind::Lambda
                | RegionKind::ParBoolBranch
                | RegionKind::ParForkBranch
                | RegionKind::DagChunk
        ) {
            for &pv in &reg.params {
                mark_not_unique(pv, not_unique, queue);
            }
        } else if reg.kind == RegionKind::ElseHandler
            && let Some(&atom_p) = reg.params.first()
        {
            mark_not_unique(atom_p, not_unique, queue);
        }
    }
}

pub(crate) fn collect_dismantled_values(rc_plan: &ModuleRcPlan) -> Vec<bool> {
    let mut dismantled = vec![false; rc_plan.inferred_alias.len().max(1)];
    for (_, nops) in rc_plan.node_ops.iter() {
        for &op in nops.pre.iter().chain(nops.post.iter()) {
            if let RcOp::DismantleTake { agg, .. } | RcOp::DropResidual { agg, .. } = op {
                let idx = agg.index();
                if idx >= dismantled.len() {
                    dismantled.resize(idx + 1, false);
                }
                dismantled[idx] = true;
            }
        }
    }
    dismantled
}

/// Precomputes in strictly `O(V + E)` time whether each region contains any
/// §2.4.1 outcome-restituted ops or calls.
pub(crate) fn compute_region_restituted_mask(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
) -> Vec<bool> {
    let mut has_rest = vec![false; module.regions.len()];
    for (rid, rplan) in rc_plan.regions.iter() {
        if rplan
            .entry_ops
            .iter()
            .any(|op| matches!(op, RcOp::Restitute { .. }))
            && let Some(slot) = has_rest.get_mut(rid.index())
        {
            *slot = true;
        }
    }
    for &nid in rc_plan.restituted_calls.keys() {
        if let Some(node) = module.nodes.get(nid)
            && let Some(slot) = has_rest.get_mut(node.region.index())
        {
            *slot = true;
        }
    }
    has_rest
}

#[cfg(test)]
mod tests {
    use super::{collect_dismantled_values, scrub_frame_callable_reuses};
    use crate::ir::{NodeId, RegionId, ValueId};
    use crate::rc_model::{ModuleRcPlan, NodeRcOps};
    use crate::rc_reuse::RcOp;
    use crate::reuse_loop::{ClosureAllocMode, FrameCallableSite, REFCOUNT_FRAME};

    #[test]
    fn scrub_frame_callable_reuses_rewrites_try_reuse_to_drop_and_grows_tables() {
        let mut rc = ModuleRcPlan::default();
        let mut nops = NodeRcOps::default();
        nops.pre.push(RcOp::TryReuse {
            from: ValueId(5),
            target_node: NodeId(2),
        });
        nops.post.push(RcOp::DropResidual {
            agg: ValueId(7),
            remaining_mask: 1,
        });
        rc.node_ops.insert(NodeId(2), nops);
        let sites = vec![FrameCallableSite {
            region: RegionId(0),
            lambda_node: NodeId(1),
            lambda_value: ValueId(5),
            alloc_mode: ClosureAllocMode::FrameCallable,
            refcount_sentinel: Some(REFCOUNT_FRAME),
        }];
        scrub_frame_callable_reuses(&mut rc, &sites);
        assert_eq!(
            rc.node(NodeId(2)).map(|n| &n.pre[..]),
            Some(&[RcOp::Drop(ValueId(5))][..])
        );
        let dismantled = collect_dismantled_values(&rc);
        assert!(dismantled[7]);
    }
}
