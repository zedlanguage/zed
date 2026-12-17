//! Callee profitability screening, per-function elision counting, and isolation
//! masks backing [`super::analyze`] and [`super`].

#![forbid(unsafe_code)]

use zed_ds::{BitSet, Id};
use zed_hash::FastHashSet;
use zed_zir::{
    ApplyTarget, FuncId, ModuleRcPlan, NodeKind, PrimOp, RcOp, RegionId, StaticMemoryPlan, ValueId,
    ZirModule,
};

pub(super) fn count_func_nodes(module: &ZirModule, body: RegionId) -> usize {
    let mut stack = vec![body];
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        let nodes = module.regions.get(rid).map_or(&[][..], |r| &r.nodes);
        count += nodes.len();
        for &nid in nodes {
            let kind = module.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
            crate::inline_small_clone::push_child_regions(module, kind, &mut stack);
        }
    }
    count
}

/// Counts certified static Perceus elisions inside `body`'s region tree in `O(|body|)`.
pub(super) fn count_func_elisions(
    module: &ZirModule,
    plan: &StaticMemoryPlan,
    body: RegionId,
) -> usize {
    let mut stack = vec![body];
    let mut total = 0usize;
    while let Some(rid) = stack.pop() {
        let re = plan.region_elision(rid);
        total += (re.unique_entry_drop_mask.count_ones()
            + re.shared_entry_drop_mask.count_ones()
            + re.unique_exit_drop_mask.count_ones()
            + re.shared_exit_drop_mask.count_ones()) as usize;
        for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            let ne = plan.node_elision(nid);
            total += usize::from(ne.elide_cow_check)
                + usize::from(ne.unconditional_reuse)
                + usize::from(ne.unconditional_dismantle)
                + (ne.unique_pre_drop_mask.count_ones()
                    + ne.unique_post_drop_mask.count_ones()
                    + ne.shared_pre_drop_mask.count_ones()
                    + ne.shared_post_drop_mask.count_ones()) as usize;
            let kind = module.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
            crate::inline_small_clone::push_child_regions(module, kind, &mut stack);
        }
    }
    total
}

fn is_cow_mutator(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::ArrayPush
            | PrimOp::ArraySet
            | PrimOp::MapSet
            | PrimOp::MapRemove
            | PrimOp::SetInsert
            | PrimOp::SetRemove
            | PrimOp::RecordWith(_)
    )
}

/// Checks whether parameter `param_idx` of `fid` participates in a Perceus CoW, reuse,
/// dismantle, drop, or transitive direct call inside `fid`'s body (`O(|callee|)`).
pub(super) fn callee_benefits_from_unique_param(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    fid: FuncId,
    param_idx: usize,
) -> bool {
    let body_rid = module.funcs.get(fid).map_or(RegionId(0), |f| f.body);
    let mut tracked: FastHashSet<ValueId> = FastHashSet::default();
    let pvid = module
        .regions
        .get(body_rid)
        .and_then(|r| r.params.get(param_idx).copied())
        .unwrap_or(ValueId(0));
    tracked.insert(pvid);
    let mut stack = vec![body_rid];
    while let Some(rid) = stack.pop() {
        if let Some(rp) = rc.region(rid)
            && rp
                .entry_ops
                .iter()
                .chain(rp.exit_ops.iter())
                .any(|op| matches!(op, RcOp::Drop(v) if tracked.contains(v)))
        {
            return true;
        }
        let params = module.regions.get(rid).map_or(&[][..], |r| &r.params);
        for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            let kind = module.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            let outs = module.node_outputs(nid).unwrap_or(&[]);
            if matches!(kind, NodeKind::Prim(op) if is_cow_mutator(op))
                && ins.first().is_some_and(|v| tracked.contains(v))
            {
                return true;
            }
            if let Some(nops) = rc.node(nid)
                && nops.pre.iter().chain(nops.post.iter()).any(|op| {
                    matches!(
                        *op,
                        RcOp::TryReuse { from, .. }
                            | RcOp::DismantleTake { agg: from, .. }
                            | RcOp::Drop(from)
                            if tracked.contains(&from)
                    )
                })
            {
                return true;
            }
            propagate_tracked(module, params, kind, pvid, ins, outs, &mut tracked);
            if matches!(
                kind,
                NodeKind::Apply {
                    target: ApplyTarget::Direct(_)
                }
            ) && ins.iter().any(|v| tracked.contains(v))
            {
                return true;
            }
            crate::inline_small_clone::push_child_regions(module, kind, &mut stack);
        }
    }
    false
}

fn propagate_tracked(
    module: &ZirModule,
    reg_params: &[ValueId],
    kind: NodeKind,
    pvid: ValueId,
    ins: &[ValueId],
    outs: &[ValueId],
    tracked: &mut FastHashSet<ValueId>,
) {
    if let NodeKind::LoadParam { index } = kind
        && reg_params.get(index as usize).copied() == Some(pvid)
    {
        for &ov in outs {
            tracked.insert(ov);
        }
    }
    if let NodeKind::Theta { body } = kind {
        let bparams = module.regions.get(body).map_or(&[][..], |r| &r.params);
        for (&iv, &bp) in ins.iter().zip(bparams.iter()) {
            if tracked.contains(&iv) {
                tracked.insert(bp);
            }
        }
    }
    if let NodeKind::Gamma { branches } = kind {
        for &br in module.gamma_branches(branches).unwrap_or(&[]) {
            let bparams = module.regions.get(br).map_or(&[][..], |r| &r.params);
            for (&iv, &bp) in ins.iter().skip(1).zip(bparams.iter()) {
                if tracked.contains(&iv) {
                    tracked.insert(bp);
                }
            }
        }
    }
}

pub(super) fn build_forbidden_mask(module: &ZirModule) -> (BitSet, BitSet, BitSet) {
    let nf = module.funcs.len();
    let mut crypto = BitSet::with_capacity(nf);
    for &fid in &module.cryptosafe_funcs {
        crypto.insert(fid.index());
    }
    let mut memo = BitSet::with_capacity(nf);
    for &fid in &module.memoized_funcs {
        memo.insert(fid.index());
    }
    let mut special = BitSet::with_capacity(nf);
    for tv in &module.tier_variants {
        special.insert(tv.base_func.index());
        special.insert(tv.variant_func.index());
    }
    for t in &module.intrinsics {
        special.insert(t.func.index());
    }
    (crypto, memo, special)
}
