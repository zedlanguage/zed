//! Tail-region lowering engine for `contify_scc` (`Gamma`, `ElseHandle`,
//! intra-SCC tail jumps, and linear `State` exits).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_span::Span;
use zed_verify::ContifySccKind;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, IdSpan, ModuleBuilder, NodeId, NodeKind,
    RegionId, RegionKind, ValueId, ZirError, ZirModule, ZirType,
};

use crate::contify_scc_analyze::{SccPlan, find_strict_tail_node};
use crate::contify_scc_clone::{
    bind_slice, clone_node_normal, emit_state_const, gamma_has_scc_tail, get_node, get_region,
    map_inputs, region_param_specs,
};
use crate::contify_scc_lower::inline_straight_line_body;

pub(crate) struct LoopTailCtx<'a> {
    pub(crate) plan: &'a SccPlan,
    pub(crate) state_param: Option<ValueId>,
    pub(crate) slot_params: Vec<ValueId>,
    pub(crate) exit_params: Vec<ValueId>,
    pub(crate) result_state_slots: Vec<Option<usize>>,
    pub(crate) body_res_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
}

impl LoopTailCtx<'_> {
    fn exit0_pos(&self) -> usize {
        1 + usize::from(self.state_param.is_some()) + self.slot_params.len()
    }
}

fn rotate_exit0_front<T: Clone>(items: &[T], exit0_pos: usize) -> Vec<T> {
    let mut out = Vec::with_capacity(items.len());
    out.push(items[exit0_pos].clone());
    out.extend_from_slice(&items[..exit0_pos]);
    out.extend_from_slice(&items[exit0_pos + 1..]);
    out
}

fn unrotate_exit0_back<T: Clone>(items: &[T], exit0_pos: usize) -> Vec<T> {
    let mut out = Vec::with_capacity(items.len());
    out.extend_from_slice(&items[1..=exit0_pos]);
    out.push(items[0].clone());
    out.extend_from_slice(&items[exit0_pos + 1..]);
    out
}

enum TailTask {
    Lower {
        src_rid: RegionId,
        dst_rid: RegionId,
        vmap: DenseMap<ValueId, ValueId>,
        rotate_front: bool,
    },
    FinishGamma {
        dst_rid: RegionId,
        pred: ValueId,
        fwd: Vec<ValueId>,
        branches: Vec<RegionId>,
        span: Span,
        rotate_front: bool,
    },
    FinishElseHandle {
        dst_rid: RegionId,
        body: RegionId,
        arms: Vec<ElseArm>,
        default_arm: Option<RegionId>,
        fwd: Vec<ValueId>,
        span: Span,
        rotate_front: bool,
    },
}

pub(crate) fn lower_region_tail(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    root_src: RegionId,
    root_dst: RegionId,
    ctx: &LoopTailCtx<'_>,
    root_vmap: DenseMap<ValueId, ValueId>,
) -> Result<(), ZirError> {
    let exit0 = ctx.exit0_pos();
    let mut stack = vec![TailTask::Lower {
        src_rid: root_src,
        dst_rid: root_dst,
        vmap: root_vmap,
        rotate_front: false,
    }];
    while let Some(task) = stack.pop() {
        match task {
            TailTask::FinishGamma {
                dst_rid,
                pred,
                fwd,
                branches,
                span,
                rotate_front,
            } => {
                let facts = if rotate_front {
                    rotate_exit0_front(&ctx.body_res_facts, exit0)
                } else {
                    ctx.body_res_facts.clone()
                };
                let (_, outs) = b.emit_gamma(dst_rid, pred, &fwd, &branches, &facts, span)?;
                b.set_region_results(dst_rid, &outs)?;
            }
            TailTask::FinishElseHandle {
                dst_rid,
                body,
                arms,
                default_arm,
                fwd,
                span,
                rotate_front,
            } => {
                let eh_facts = rotate_exit0_front(&ctx.body_res_facts, exit0);
                let (_, outs) =
                    b.emit_else_handle(dst_rid, body, &arms, default_arm, &fwd, &eh_facts, span)?;
                if rotate_front {
                    b.set_region_results(dst_rid, &outs)?;
                } else {
                    let restored = unrotate_exit0_back(&outs, exit0);
                    b.set_region_results(dst_rid, &restored)?;
                }
            }
            TailTask::Lower {
                src_rid,
                dst_rid,
                mut vmap,
                rotate_front,
            } => lower_one_tail_region(
                module,
                b,
                (src_rid, dst_rid, rotate_front),
                ctx,
                &mut vmap,
                &mut stack,
            )?,
        }
    }
    Ok(())
}

enum TailDispatch {
    Apply(FuncId),
    Gamma(IdSpan),
    ElseHandle(RegionId, IdSpan, Option<RegionId>),
}

fn classify_tail(
    module: &ZirModule,
    src_rid: RegionId,
    ctx: &LoopTailCtx<'_>,
) -> Option<(NodeId, TailDispatch)> {
    let nid = find_strict_tail_node(module, src_rid)?;
    match module.nodes.get(nid)?.kind {
        NodeKind::Apply {
            target: ApplyTarget::Direct(c),
        } if ctx.plan.members.contains(&c) => Some((nid, TailDispatch::Apply(c))),
        NodeKind::Gamma { branches } if gamma_has_scc_tail(module, branches, &ctx.plan.members) => {
            Some((nid, TailDispatch::Gamma(branches)))
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => Some((nid, TailDispatch::ElseHandle(body, arms, default_arm))),
        _ => None,
    }
}

fn lower_one_tail_region(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    target: (RegionId, RegionId, bool),
    ctx: &LoopTailCtx<'_>,
    vmap: &mut DenseMap<ValueId, ValueId>,
    stack: &mut Vec<TailTask>,
) -> Result<(), ZirError> {
    let (src_rid, dst_rid, rotate_front) = target;
    let src_reg = get_region(module, src_rid)?;
    let tail = classify_tail(module, src_rid, ctx);
    let skip_nid = tail.as_ref().map(|(nid, _)| *nid);
    for &nid in &src_reg.nodes {
        if Some(nid) == skip_nid {
            continue;
        }
        let node = get_node(module, nid)?;
        if matches!(node.kind, NodeKind::Return) {
            continue;
        }
        if let NodeKind::LoadParam { index } = node.kind {
            if let Some(&orig_pv) = src_reg.params.get(index as usize)
                && let Some(&mapped) = vmap.get(orig_pv)
                && let Some(&out_v) = module.node_outputs(nid).and_then(|o| o.first())
            {
                vmap.insert(out_v, mapped);
            }
            continue;
        }
        clone_node_normal(module, b, dst_rid, nid, vmap)?;
    }
    match tail {
        Some((tnid, TailDispatch::Apply(callee))) => {
            let sp = module.node_span(tnid).unwrap_or(ctx.span);
            let raw_args = map_inputs(module, tnid, vmap);
            emit_tail_jump(
                module,
                b,
                (dst_rid, rotate_front),
                callee,
                raw_args,
                ctx,
                sp,
            )
        }
        Some((tnid, TailDispatch::Gamma(branches))) => {
            let sp = module.node_span(tnid).unwrap_or(ctx.span);
            push_tail_gamma(
                module,
                b,
                (dst_rid, rotate_front),
                tnid,
                branches,
                vmap,
                stack,
                sp,
            )
        }
        Some((tnid, TailDispatch::ElseHandle(body, arms, default_arm))) => {
            let sp = module.node_span(tnid).unwrap_or(ctx.span);
            push_tail_else_handle(
                module,
                b,
                (dst_rid, rotate_front),
                tnid,
                (body, arms, default_arm),
                vmap,
                stack,
                sp,
            )
        }
        None => emit_tail_exit(b, (dst_rid, rotate_front), &src_reg.results, vmap, ctx),
    }
}

fn emit_tail_exit(
    b: &mut ModuleBuilder,
    target: (RegionId, bool),
    src_results: &[ValueId],
    vmap: &DenseMap<ValueId, ValueId>,
    ctx: &LoopTailCtx<'_>,
) -> Result<(), ZirError> {
    let (dst_rid, rotate_front) = target;
    let (_, cont_false) = b.emit_const(
        dst_rid,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        ctx.span,
    )?;
    let mut res = Vec::with_capacity(ctx.body_res_facts.len());
    res.push(cont_false);
    if let Some(sp_v) = ctx.state_param {
        res.push(sp_v);
    }
    let mut next_slots = ctx.slot_params.clone();
    let mut non_state_res = Vec::with_capacity(ctx.exit_params.len());
    for (i, &rv) in src_results.iter().enumerate() {
        let mapped = vmap.get(rv).copied().unwrap_or(rv);
        if let Some(s_idx) = ctx.result_state_slots.get(i).copied().flatten() {
            next_slots[s_idx] = mapped;
        } else {
            non_state_res.push(mapped);
        }
    }
    res.extend_from_slice(&next_slots);
    res.extend_from_slice(&non_state_res);
    if rotate_front {
        let rotated = rotate_exit0_front(&res, ctx.exit0_pos());
        b.set_region_results(dst_rid, &rotated)
    } else {
        b.set_region_results(dst_rid, &res)
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "tail gamma lowering threads builder, target region, vmap, and worklist"
)]
fn push_tail_gamma(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    target: (RegionId, bool),
    tnid: NodeId,
    branches: IdSpan,
    vmap: &DenseMap<ValueId, ValueId>,
    stack: &mut Vec<TailTask>,
    sp: Span,
) -> Result<(), ZirError> {
    let (dst_rid, rotate_front) = target;
    let ins = map_inputs(module, tnid, vmap);
    let pred = ins[0];
    let fwd = ins[1..].to_vec();
    let orig_brs = module.gamma_branches(branches).unwrap_or(&[]);
    let mut new_brs = Vec::with_capacity(orig_brs.len());
    let mut br_tasks = Vec::with_capacity(orig_brs.len());
    for &orig_br in orig_brs {
        let (new_br, task) = make_tail_child_task(
            module,
            b,
            orig_br,
            RegionKind::GammaBranch,
            vmap,
            rotate_front,
        )?;
        new_brs.push(new_br);
        br_tasks.push(task);
    }
    stack.push(TailTask::FinishGamma {
        dst_rid,
        pred,
        fwd,
        branches: new_brs,
        span: sp,
        rotate_front,
    });
    for t in br_tasks.into_iter().rev() {
        stack.push(t);
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "tail else-handle lowering threads builder, target region, vmap, and worklist"
)]
fn push_tail_else_handle(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    target: (RegionId, bool),
    tnid: NodeId,
    parts: (RegionId, IdSpan, Option<RegionId>),
    vmap: &DenseMap<ValueId, ValueId>,
    stack: &mut Vec<TailTask>,
    sp: Span,
) -> Result<(), ZirError> {
    let (dst_rid, rotate_front) = target;
    let (orig_body, orig_arms_span, orig_def) = parts;
    let fwd = map_inputs(module, tnid, vmap);
    let mut tasks = Vec::new();

    let (new_body, body_task) =
        make_tail_child_task(module, b, orig_body, RegionKind::ElseBody, vmap, true)?;
    tasks.push(body_task);

    let orig_arms = module.else_arms(orig_arms_span).unwrap_or(&[]);
    let mut new_arms = Vec::with_capacity(orig_arms.len());
    for arm in orig_arms {
        let (new_h, t) =
            make_tail_child_task(module, b, arm.handler, RegionKind::ElseHandler, vmap, true)?;
        new_arms.push(ElseArm {
            atom: arm.atom,
            handler: new_h,
        });
        tasks.push(t);
    }

    let new_def = match orig_def {
        Some(d) => {
            let (nd, t) = make_tail_child_task(module, b, d, RegionKind::ElseHandler, vmap, true)?;
            tasks.push(t);
            Some(nd)
        }
        None => None,
    };

    stack.push(TailTask::FinishElseHandle {
        dst_rid,
        body: new_body,
        arms: new_arms,
        default_arm: new_def,
        fwd,
        span: sp,
        rotate_front,
    });
    for t in tasks.into_iter().rev() {
        stack.push(t);
    }
    Ok(())
}

fn make_tail_child_task(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    src_rid: RegionId,
    kind: RegionKind,
    vmap: &DenseMap<ValueId, ValueId>,
    rotate_front: bool,
) -> Result<(RegionId, TailTask), ZirError> {
    let src_reg = get_region(module, src_rid)?;
    let specs = region_param_specs(module, &src_reg.params);
    let (dst_rid, new_ps) = b.create_region(kind, &specs)?;
    let mut child_vmap = vmap.clone();
    bind_slice(&mut child_vmap, &src_reg.params, &new_ps);
    Ok((
        dst_rid,
        TailTask::Lower {
            src_rid,
            dst_rid,
            vmap: child_vmap,
            rotate_front,
        },
    ))
}

fn emit_tail_jump(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    target: (RegionId, bool),
    callee: FuncId,
    args: Vec<ValueId>,
    ctx: &LoopTailCtx<'_>,
    span: Span,
) -> Result<(), ZirError> {
    let (dst_rid, rotate_front) = target;
    let (_, cont_true) = b.emit_const(
        dst_rid,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        span,
    )?;
    let mut res = Vec::with_capacity(ctx.body_res_facts.len());
    res.push(cont_true);
    match ctx.plan.kind {
        ContifySccKind::DeterministicChain => {
            let next_args = if callee == ctx.plan.members[0] {
                args
            } else {
                let mut cur = args;
                for &lf in &ctx.plan.members[1..] {
                    cur = inline_straight_line_body(module, b, lf, dst_rid, &cur)?;
                }
                cur
            };
            res.extend_from_slice(&next_args);
            res.extend_from_slice(&ctx.exit_params);
        }
        ContifySccKind::StateMachine => {
            let target_idx = ctx
                .plan
                .members
                .iter()
                .position(|&m| m == callee)
                .unwrap_or(0);
            let next_state =
                emit_state_const(b, dst_rid, ctx.plan.members.len(), target_idx, span)?;
            res.push(next_state);
            let mut next_slots = ctx.slot_params.clone();
            for (p_idx, &arg) in args.iter().enumerate() {
                next_slots[ctx.plan.param_slots[target_idx][p_idx]] = arg;
            }
            res.extend_from_slice(&next_slots);
            res.extend_from_slice(&ctx.exit_params);
        }
    }
    if rotate_front {
        let rotated = rotate_exit0_front(&res, ctx.exit0_pos());
        b.set_region_results(dst_rid, &rotated)
    } else {
        b.set_region_results(dst_rid, &res)
    }
}

#[cfg(test)]
#[path = "contify_scc_sm_tests.rs"]
mod sm_tests;
