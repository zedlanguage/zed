//! Read-only non-escape & single-drop alias checks for outer-`Theta` ping-pong reuse.

#![forbid(unsafe_code)]

use cranelift_module::Module;
use zed_hash::FastHashSet;
use zed_zir::{NodeId, NodeKind, PrimOp, RcOp, RegionId, ValueId, ZirModule};

use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower_frame::push_child_regions;

fn ops_mention_any(ops: &[RcOp], targets: &FastHashSet<ValueId>, skip: Option<RcOp>) -> bool {
    for &op in ops {
        if skip != Some(op) && targets.iter().any(|&v| rc_op_mentions(op, v)) {
            return true;
        }
    }
    false
}

fn region_ops_mention_any<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    targets: &FastHashSet<ValueId>,
) -> bool {
    fl.mctx.rc.region(rid).is_some_and(|r| {
        ops_mention_any(&r.entry_ops, targets, None) || ops_mention_any(&r.exit_ops, targets, None)
    })
}

pub(super) fn seed_only_used_by_step<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    seed_vid: ValueId,
    step_nid: NodeId,
    inner_nid: NodeId,
    else_br: Option<RegionId>,
) -> bool {
    let zir = fl.mctx.zir;
    let mut seed_set = FastHashSet::default();
    seed_set.insert(seed_vid);
    let mut stack = vec![outer_body];
    let mut inner_uses = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            return false;
        };
        if region_ops_mention_any(fl, rid, &seed_set)
            || (reg.results.contains(&seed_vid) && Some(rid) != else_br)
        {
            return false;
        }
        for &nid in &reg.nodes {
            if fl.mctx.rc.node(nid).is_some_and(|nops| {
                ops_mention_any(&nops.pre, &seed_set, None)
                    || ops_mention_any(&nops.post, &seed_set, None)
            }) {
                return false;
            }
            for &inp in zir.node_inputs(nid).unwrap_or(&[]) {
                if inp == seed_vid {
                    if nid == step_nid || nid == inner_nid {
                        inner_uses += 1;
                    } else {
                        return false;
                    }
                }
            }
            if let Some(n) = zir.nodes.get(nid) {
                push_child_regions(zir, n.kind, &mut stack);
            }
        }
    }
    (1..=2).contains(&inner_uses)
}

pub(super) fn prev_is_readonly_and_single_dropped<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    outer_body: RegionId,
    step_nid: NodeId,
    step_pos: usize,
    prev_pvid: ValueId,
) -> bool {
    let zir = fl.mctx.zir;
    let mut aliases: FastHashSet<ValueId> = FastHashSet::default();
    aliases.insert(prev_pvid);
    let mut drop_count = 0usize;
    if let Some(r) = fl.mctx.rc.region(outer_body) {
        if ops_mention_any(&r.entry_ops, &aliases, None)
            || ops_mention_any(&r.exit_ops, &aliases, Some(RcOp::Drop(prev_pvid)))
        {
            return false;
        }
        for &op in &r.exit_ops {
            if op == RcOp::Drop(prev_pvid) {
                drop_count += 1;
            }
        }
    }
    let mut stack = vec![(outer_body, true)];
    while let Some((rid, is_outer)) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            return false;
        };
        if !is_outer
            && (reg.results.iter().any(|v| aliases.contains(v))
                || region_ops_mention_any(fl, rid, &aliases))
        {
            return false;
        }
        for (pos, &nid) in reg.nodes.iter().enumerate() {
            if !check_prev_node(
                fl,
                nid,
                is_outer,
                pos,
                step_nid,
                step_pos,
                prev_pvid,
                &mut aliases,
                &mut drop_count,
                &mut stack,
            ) {
                return false;
            }
        }
    }
    drop_count == 1
}

#[expect(
    clippy::too_many_arguments,
    reason = "alias/drop walker threads position, step target, alias set, drop count, and worklist"
)]
fn check_prev_node<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    is_outer: bool,
    pos: usize,
    step_nid: NodeId,
    step_pos: usize,
    prev_pvid: ValueId,
    aliases: &mut FastHashSet<ValueId>,
    drop_count: &mut usize,
    stack: &mut Vec<(RegionId, bool)>,
) -> bool {
    let zir = fl.mctx.zir;
    if let Some(nops) = fl.mctx.rc.node(nid) {
        let allow_post = (is_outer && nid == step_nid).then_some(RcOp::Drop(prev_pvid));
        if ops_mention_any(&nops.pre, aliases, None)
            || ops_mention_any(&nops.post, aliases, allow_post)
        {
            return false;
        }
        if allow_post.is_some() {
            *drop_count += nops
                .post
                .iter()
                .filter(|&&op| op == RcOp::Drop(prev_pvid))
                .count();
        }
    }
    let ins = zir.node_inputs(nid).unwrap_or(&[]);
    let uses_prev = ins.iter().any(|v| aliases.contains(v));
    !(is_outer && pos > step_pos && uses_prev)
        && zir.nodes.get(nid).is_some_and(|n| {
            let ok = !uses_prev || check_prev_use_kind(zir, n.kind, ins, aliases);
            if ok {
                let mut kids = Vec::new();
                push_child_regions(zir, n.kind, &mut kids);
                for k in kids {
                    stack.push((k, false));
                }
            }
            ok
        })
}

fn check_prev_use_kind(
    zir: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    aliases: &mut FastHashSet<ValueId>,
) -> bool {
    match kind {
        NodeKind::Prim(PrimOp::ArrayGet | PrimOp::ArrayLen) => {
            ins.first().is_some_and(|v| aliases.contains(v))
                && ins[1..].iter().all(|v| !aliases.contains(v))
        }
        NodeKind::Gamma { branches } => {
            let fwd = ins.get(1..).unwrap_or(&[]);
            for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                propagate_aliases(zir, br, fwd, aliases);
            }
            true
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            propagate_aliases(zir, body, ins, aliases);
            for a in zir.else_arms(arms).unwrap_or(&[]) {
                propagate_aliases(zir, a.handler, ins, aliases);
            }
            if let Some(da) = default_arm {
                propagate_aliases(zir, da, ins, aliases);
            }
            true
        }
        NodeKind::Theta { body } => {
            propagate_aliases(zir, body, ins, aliases);
            true
        }
        _ => false,
    }
}

fn propagate_aliases(
    zir: &ZirModule,
    rid: RegionId,
    fwd: &[ValueId],
    aliases: &mut FastHashSet<ValueId>,
) {
    if let Some(reg) = zir.regions.get(rid) {
        for (&pvid, &outer) in reg.params.iter().zip(fwd.iter()) {
            if aliases.contains(&outer) {
                aliases.insert(pvid);
            }
        }
    }
}

pub(crate) fn rc_op_mentions(op: RcOp, vid: ValueId) -> bool {
    match op {
        RcOp::Dup(v) | RcOp::Drop(v) => v == vid,
        RcOp::DropResidual { agg, .. } => agg == vid,
        RcOp::TryReuse { from, .. } => from == vid,
        RcOp::Restitute { value: old, .. } | RcOp::DismantleTake { agg: old, .. } => old == vid,
    }
}
