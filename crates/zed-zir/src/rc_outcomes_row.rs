//! Iterative per-parameter 2-point row evaluator (`Present < Spent`) over
//! RVSDG regions for §2.4.1 outcome-conditioned argument restitution.

use std::collections::BTreeSet;

use zed_ds::DenseMap;
use zed_intern::SymId;

use crate::ir::{
    ApplyTarget, ConstVal, FuncId, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId,
    ValueOrigin, ZirModule,
};
use crate::rc_borrow::BorrowPlan;
use crate::rc_liveness::ModuleLiveness;
use crate::rc_outcomes::{FuncOutcomeSummary, extract_prim_untouched};
use crate::rc_outcomes_atoms::AtomSet;
use crate::rc_outcomes_join::{
    else_body_transfers_owned, join_else_present, join_gamma_present, value_live_after_node_in,
};
use crate::rc_plan::OwnershipMode;
use crate::rc_restitute_plan::region_demands_owned;

pub(crate) struct RowEvalCtx<'a> {
    pub(crate) module: &'a ZirModule,
    pub(crate) liveness: &'a ModuleLiveness,
    pub(crate) borrows: &'a BorrowPlan,
    pub(crate) region_atoms: &'a DenseMap<RegionId, AtomSet>,
    pub(crate) funcs: &'a DenseMap<FuncId, FuncOutcomeSummary>,
}

enum RowStep {
    Enter(RegionId, ValueId),
    JoinGamma(Vec<RegionId>),
    JoinElse {
        body: RegionId,
        arms: Vec<(SymId, RegionId)>,
        arm_uses: Vec<bool>,
        default_arm: Option<RegionId>,
        def_uses: bool,
    },
}

/// Evaluates a single formal parameter's 2-point row (`Present < Spent`) over
/// `root_rid` iteratively (zero native recursion), returning every return atom
/// tag on which `tracked_vid` is statically proven untouched (`Present`).
pub(crate) fn eval_param_row_region(
    ctx: &RowEvalCtx<'_>,
    root_rid: RegionId,
    tracked_vid: ValueId,
) -> BTreeSet<SymId> {
    let mut work = vec![RowStep::Enter(root_rid, tracked_vid)];
    let mut results: Vec<BTreeSet<SymId>> = Vec::new();

    while let Some(step) = work.pop() {
        match step {
            RowStep::Enter(rid, vid) => {
                enter_param_region(ctx, rid, vid, &mut work, &mut results);
            }
            RowStep::JoinGamma(branches) => {
                let n = branches.len();
                let start = results.len().saturating_sub(n);
                let br_present: Vec<BTreeSet<SymId>> = results.drain(start..).collect();
                results.push(join_gamma_present(ctx.region_atoms, &branches, &br_present));
            }
            RowStep::JoinElse {
                body,
                arms,
                arm_uses,
                default_arm,
                def_uses,
            } => {
                let count = 1 + arms.len() + usize::from(default_arm.is_some());
                let start = results.len().saturating_sub(count);
                let parts: Vec<BTreeSet<SymId>> = results.drain(start..).collect();
                results.push(join_else_present(
                    ctx.region_atoms,
                    body,
                    &arms,
                    &arm_uses,
                    default_arm,
                    def_uses,
                    &parts,
                ));
            }
        }
    }
    results.pop().unwrap_or_default()
}

fn enter_param_region(
    ctx: &RowEvalCtx<'_>,
    rid: RegionId,
    vid: ValueId,
    work: &mut Vec<RowStep>,
    results: &mut Vec<BTreeSet<SymId>>,
) {
    let Some(region) = ctx.module.regions.get(rid) else {
        results.push(BTreeSet::new());
        return;
    };
    if region.results.len() != 1 {
        results.push(BTreeSet::new());
        return;
    }
    let res = region.results[0];
    if res == vid {
        results.push(BTreeSet::new());
        return;
    }
    let Some(def) = ctx.module.values.get(res) else {
        results.push(BTreeSet::new());
        return;
    };
    let ValueOrigin::NodeOutput {
        node: res_nid,
        index: 0,
    } = def.origin
    else {
        results.push(BTreeSet::new());
        return;
    };
    if def.region != rid {
        let is_outer_atom = matches!(
            ctx.module.nodes.get(res_nid).map(|n| n.kind),
            Some(NodeKind::Const(cid)) if matches!(ctx.module.const_val(cid), Some(ConstVal::Atom(_)))
        );
        if !is_outer_atom {
            results.push(BTreeSet::new());
            return;
        }
    }
    for &nid in &region.nodes {
        if nid != res_nid && non_result_node_spends(ctx, rid, nid, vid) {
            results.push(BTreeSet::new());
            return;
        }
    }
    eval_result_node_row(ctx, rid, res_nid, vid, work, results);
}

fn non_result_node_spends(ctx: &RowEvalCtx<'_>, rid: RegionId, nid: NodeId, vid: ValueId) -> bool {
    let Some(node) = ctx.module.nodes.get(nid) else {
        return true;
    };
    let inputs = ctx.module.node_inputs(nid).unwrap_or(&[]);
    let modes = ctx.borrows.node_inputs(nid);
    match node.kind {
        NodeKind::Prim(_) | NodeKind::Apply { .. } => {
            inputs.iter().enumerate().any(|(slot, &inp)| {
                inp == vid && modes.get(slot).copied() == Some(OwnershipMode::Owned)
            })
        }
        NodeKind::LoadParam { index } => {
            ctx.module
                .regions
                .get(rid)
                .and_then(|r| r.params.get(index as usize))
                .copied()
                == Some(vid)
        }
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            inputs.contains(&vid)
                || ctx
                    .module
                    .gamma_branches(branches)
                    .unwrap_or(&[])
                    .iter()
                    .any(|&br| region_outer_mentions(ctx.liveness, br, vid))
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            inputs.contains(&vid)
                || region_outer_mentions(ctx.liveness, body, vid)
                || ctx
                    .module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .any(|arm| region_outer_mentions(ctx.liveness, arm.handler, vid))
                || default_arm.is_some_and(|d| region_outer_mentions(ctx.liveness, d, vid))
        }
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => {
            inputs.contains(&vid) || region_outer_mentions(ctx.liveness, body, vid)
        }
        NodeKind::PortCall { .. } => inputs.contains(&vid),
        NodeKind::Const(_) | NodeKind::Return => false,
    }
}

fn region_outer_mentions(liveness: &ModuleLiveness, rid: RegionId, vid: ValueId) -> bool {
    liveness
        .region(rid)
        .is_some_and(|r| r.outer_live_in.binary_search(&vid).is_ok())
}

fn eval_result_node_row(
    ctx: &RowEvalCtx<'_>,
    rid: RegionId,
    res_nid: NodeId,
    vid: ValueId,
    work: &mut Vec<RowStep>,
    results: &mut Vec<BTreeSet<SymId>>,
) {
    let Some(node) = ctx.module.nodes.get(res_nid) else {
        results.push(BTreeSet::new());
        return;
    };
    let inputs = ctx.module.node_inputs(res_nid).unwrap_or(&[]);
    let is_leaf_atom = matches!(
        node.kind,
        NodeKind::Const(_) | NodeKind::Prim(PrimOp::AtomWrap(_))
    );
    if !is_leaf_atom && value_live_after_node_in(ctx.module, ctx.liveness, rid, res_nid, vid) {
        results.push(BTreeSet::new());
        return;
    }
    match node.kind {
        NodeKind::Const(cid) => {
            let mut set = BTreeSet::new();
            if let Some(ConstVal::Atom(sym)) = ctx.module.const_val(cid) {
                set.insert(*sym);
            }
            results.push(set);
        }
        NodeKind::Prim(PrimOp::AtomWrap(sym)) => {
            let mut set = BTreeSet::new();
            if !inputs.contains(&vid) {
                set.insert(sym);
            }
            results.push(set);
        }
        NodeKind::Prim(_) => {
            results.push(eval_prim_result_row(ctx, res_nid, inputs, vid));
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => {
            results.push(eval_direct_apply_row(ctx, res_nid, callee, inputs, vid));
        }
        NodeKind::Gamma { branches } => {
            push_gamma_row_steps(ctx, res_nid, branches, inputs, vid, work, results);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            push_else_row_steps(ctx, body, arms, default_arm, inputs, vid, work, results);
        }
        _ => results.push(BTreeSet::new()),
    }
}

fn eval_prim_result_row(
    ctx: &RowEvalCtx<'_>,
    res_nid: NodeId,
    inputs: &[ValueId],
    vid: ValueId,
) -> BTreeSet<SymId> {
    let Some((prim_tag, mask)) = extract_prim_untouched(ctx.module, res_nid) else {
        return BTreeSet::new();
    };
    let modes = ctx.borrows.node_inputs(res_nid);
    let mut owned_hits = 0usize;
    for (slot, &inp) in inputs.iter().enumerate() {
        if inp == vid && modes.get(slot).copied() == Some(OwnershipMode::Owned) {
            if slot >= 64 || (mask & (1u64 << slot)) == 0 {
                return BTreeSet::new();
            }
            owned_hits += 1;
        }
    }
    if owned_hits == 1 {
        let mut set = BTreeSet::new();
        set.insert(prim_tag);
        set
    } else {
        BTreeSet::new()
    }
}

fn eval_direct_apply_row(
    ctx: &RowEvalCtx<'_>,
    res_nid: NodeId,
    callee: FuncId,
    inputs: &[ValueId],
    vid: ValueId,
) -> BTreeSet<SymId> {
    let modes = ctx.borrows.node_inputs(res_nid);
    let mut owned_slot: Option<usize> = None;
    for (slot, &inp) in inputs.iter().enumerate() {
        if inp == vid && modes.get(slot).copied() == Some(OwnershipMode::Owned) {
            if owned_slot.is_some() || slot >= 64 {
                return BTreeSet::new();
            }
            owned_slot = Some(slot);
        }
    }
    let Some(q) = owned_slot else {
        return BTreeSet::new();
    };
    let Some(summary) = ctx.funcs.get(callee) else {
        return BTreeSet::new();
    };
    summary.untouched_tags_for_param(q).into_iter().collect()
}

fn push_gamma_row_steps(
    ctx: &RowEvalCtx<'_>,
    gamma_nid: NodeId,
    branches: IdSpan,
    inputs: &[ValueId],
    vid: ValueId,
    work: &mut Vec<RowStep>,
    results: &mut Vec<BTreeSet<SymId>>,
) {
    let brs = ctx.module.gamma_branches(branches).unwrap_or(&[]);
    if brs.is_empty() || inputs.first().copied() == Some(vid) {
        results.push(BTreeSet::new());
        return;
    }
    let mut fwd_slot: Option<usize> = None;
    for (slot, &fwd) in inputs.iter().skip(1).enumerate() {
        if fwd == vid {
            if fwd_slot.is_some() {
                results.push(BTreeSet::new());
                return;
            }
            fwd_slot = Some(slot);
        }
    }
    let transfers_owned = if let Some(s) = fwd_slot {
        ctx.borrows.node_inputs(gamma_nid).get(s + 1).copied() == Some(OwnershipMode::Owned)
    } else {
        brs.iter().any(|&br| {
            region_outer_mentions(ctx.liveness, br, vid)
                && region_demands_owned(ctx.module, ctx.liveness, ctx.borrows, br, vid)
        })
    };
    if !transfers_owned {
        results.push(BTreeSet::new());
        return;
    }
    work.push(RowStep::JoinGamma(brs.to_vec()));
    for &br in brs.iter().rev() {
        let br_vid = fwd_slot
            .and_then(|s| ctx.module.regions.get(br)?.params.get(s).copied())
            .unwrap_or(vid);
        work.push(RowStep::Enter(br, br_vid));
    }
}

fn resolve_else_body_vid(
    ctx: &RowEvalCtx<'_>,
    body: RegionId,
    arm_list: &[(SymId, RegionId)],
    default_arm: Option<RegionId>,
    fwd_slot: Option<usize>,
    vid: ValueId,
) -> Option<ValueId> {
    if let Some(k) = fwd_slot {
        let captured_outer = region_outer_mentions(ctx.liveness, body, vid)
            || arm_list
                .iter()
                .any(|&(_, h)| region_outer_mentions(ctx.liveness, h, vid))
            || default_arm.is_some_and(|d| region_outer_mentions(ctx.liveness, d, vid));
        let p = ctx.module.regions.get(body)?.params.get(k).copied()?;
        (!captured_outer).then_some(p)
    } else {
        region_outer_mentions(ctx.liveness, body, vid).then_some(vid)
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "ElseHandle row traversal coordinates body, handler arms, default arm, inputs, and work stack"
)]
fn push_else_row_steps(
    ctx: &RowEvalCtx<'_>,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    inputs: &[ValueId],
    vid: ValueId,
    work: &mut Vec<RowStep>,
    results: &mut Vec<BTreeSet<SymId>>,
) {
    let mut fwd_slot: Option<usize> = None;
    for (slot, &fwd) in inputs.iter().enumerate() {
        if fwd == vid {
            if fwd_slot.is_some() {
                results.push(BTreeSet::new());
                return;
            }
            fwd_slot = Some(slot);
        }
    }
    let arm_list: Vec<(SymId, RegionId)> = ctx
        .module
        .else_arms(arms)
        .unwrap_or(&[])
        .iter()
        .map(|a| (a.atom, a.handler))
        .collect();
    let Some(bv) = resolve_else_body_vid(ctx, body, &arm_list, default_arm, fwd_slot, vid) else {
        results.push(BTreeSet::new());
        return;
    };
    if !else_body_transfers_owned(ctx.module, ctx.liveness, ctx.borrows, body, bv) {
        results.push(BTreeSet::new());
        return;
    }
    let handler_uses = |h_rid: RegionId| -> bool {
        fwd_slot.map_or_else(
            || region_outer_mentions(ctx.liveness, h_rid, vid),
            |k| {
                ctx.liveness
                    .region(h_rid)
                    .is_some_and(|r| r.live_in_params.contains(k + 1))
            },
        )
    };
    let arm_uses: Vec<bool> = arm_list.iter().map(|&(_, h)| handler_uses(h)).collect();
    let def_uses = default_arm.is_some_and(handler_uses);
    work.push(RowStep::JoinElse {
        body,
        arms: arm_list.clone(),
        arm_uses,
        default_arm,
        def_uses,
    });
    if let Some(def_rid) = default_arm {
        let dv = fwd_slot
            .and_then(|s| ctx.module.regions.get(def_rid)?.params.get(s + 1).copied())
            .unwrap_or(vid);
        work.push(RowStep::Enter(def_rid, dv));
    }
    for &(_, h_rid) in arm_list.iter().rev() {
        let hv = fwd_slot
            .and_then(|s| ctx.module.regions.get(h_rid)?.params.get(s + 1).copied())
            .unwrap_or(vid);
        work.push(RowStep::Enter(h_rid, hv));
    }
    work.push(RowStep::Enter(body, bv));
}
