//! General state-machine `Theta` + K-way `Gamma` dispatch lowering for `contify_scc`.

use zed_ds::{DenseMap, Id};
use zed_span::Span;
use zed_verify::ContifySccKind;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, RegionId,
    RegionKind, ValueId, ZirError, ZirModule, ZirType,
};

use crate::contify_scc_analyze::{SccPlan, find_strict_tail_node};
use crate::contify_scc_clone::{
    bind_slice, clone_node_normal, emit_sentinel, emit_state_const, get_func, get_node, get_region,
    map_inputs, region_param_specs, state_tag_fact, widened_exit_facts,
};
use crate::contify_scc_lower::inline_straight_line_body;

pub(crate) fn lower_state_machine_scc(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    plan: &SccPlan,
    fused_fid: FuncId,
    fused_body: RegionId,
    fused_params: &[ValueId],
    fn_regions: &[(RegionId, Vec<ValueId>)],
) -> Result<(), ZirError> {
    let sp = get_func(module, plan.entry_func)?.span;
    let exit_facts = widened_exit_facts(&plan.result_facts);

    let mut theta_in = Vec::with_capacity(fused_params.len() + exit_facts.len());
    theta_in.extend_from_slice(fused_params);
    for ef in &exit_facts {
        emit_sentinel(b, fused_body, ef, sp).map(|v| theta_in.push(v))?;
    }

    let mut carried_facts = Vec::with_capacity(1 + plan.shared_slots.len() + exit_facts.len());
    carried_facts.push(state_tag_fact(plan.members.len()));
    carried_facts.extend(plan.shared_slots.iter().cloned());
    carried_facts.extend(exit_facts.iter().cloned());

    let theta_specs: Vec<ParamSpec> = carried_facts.iter().cloned().map(ParamSpec::new).collect();
    let mut body_res_facts = Vec::with_capacity(1 + carried_facts.len());
    body_res_facts.push(EdgeFact::typed(ZirType::Bool));
    body_res_facts.extend(carried_facts.iter().cloned());

    b.create_region(RegionKind::ThetaBody, &theta_specs)
        .and_then(|(theta_body, theta_params)| {
            let ctx = LoopTailCtx {
                plan,
                state_param: Some(theta_params[0]),
                slot_params: theta_params[1..1 + plan.shared_slots.len()].to_vec(),
                exit_params: theta_params[1 + plan.shared_slots.len()..].to_vec(),
                body_res_facts: body_res_facts.clone(),
                span: sp,
            };
            lower_sm_branches(module, b, &ctx)
                .and_then(|branches| {
                    b.emit_gamma(
                        theta_body,
                        theta_params[0],
                        &[],
                        &branches,
                        &body_res_facts,
                        sp,
                    )
                })
                .and_then(|(_, gamma_outs)| b.set_region_results(theta_body, &gamma_outs))
                .and_then(|()| b.emit_theta(fused_body, theta_body, &theta_in, &carried_facts, sp))
                .and_then(|(_, theta_outs)| {
                    b.set_region_results(fused_body, &theta_outs[1 + plan.shared_slots.len()..])
                })
                .and_then(|()| {
                    plan.members
                        .iter()
                        .enumerate()
                        .try_for_each(|(m_idx, &fid)| {
                            emit_state_machine_wrapper(
                                module,
                                b,
                                plan,
                                fused_fid,
                                m_idx,
                                fid,
                                &fn_regions[fid.index()],
                            )
                        })
                })
        })
}

fn lower_sm_branches(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    ctx: &LoopTailCtx<'_>,
) -> Result<Vec<RegionId>, ZirError> {
    let mut branches = Vec::with_capacity(ctx.plan.members.len());
    ctx.plan
        .members
        .iter()
        .enumerate()
        .try_for_each(|(m_idx, &fid)| {
            b.create_region(RegionKind::GammaBranch, &[])
                .and_then(|(br_rid, _)| {
                    get_func(module, fid)
                        .and_then(|f| get_region(module, f.body).map(|r| (f.body, &r.params)))
                        .and_then(|(orig_body, orig_params)| {
                            let mut vmap = DenseMap::with_capacity(module.values.len());
                            for (p_idx, &orig_pv) in orig_params.iter().enumerate() {
                                vmap.insert(
                                    orig_pv,
                                    ctx.slot_params[ctx.plan.param_slots[m_idx][p_idx]],
                                );
                            }
                            lower_region_tail(module, b, orig_body, br_rid, ctx, vmap)
                                .map(|()| branches.push(br_rid))
                        })
                })
        })
        .map(|()| branches)
}

fn emit_state_machine_wrapper(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    plan: &SccPlan,
    fused_fid: FuncId,
    m_idx: usize,
    fid: FuncId,
    dst: &(RegionId, Vec<ValueId>),
) -> Result<(), ZirError> {
    let (m_dst, ref m_params) = *dst;
    get_func(module, fid).and_then(|f| {
        let m_sp = f.span;
        let mut args = Vec::with_capacity(1 + plan.shared_slots.len());
        emit_state_const(b, m_dst, plan.members.len(), m_idx, m_sp).and_then(|st| {
            args.push(st);
            let mut slot_vals: Vec<Option<ValueId>> = vec![None; plan.shared_slots.len()];
            for (p_idx, &pv) in m_params.iter().enumerate() {
                slot_vals[plan.param_slots[m_idx][p_idx]] = Some(pv);
            }
            slot_vals
                .into_iter()
                .enumerate()
                .try_for_each(|(s_idx, sv_opt)| match sv_opt {
                    Some(v) => {
                        args.push(v);
                        Ok(())
                    }
                    None => emit_sentinel(b, m_dst, &plan.shared_slots[s_idx], m_sp)
                        .map(|v| args.push(v)),
                })
                .and_then(|()| {
                    b.emit_apply(
                        m_dst,
                        ApplyTarget::Direct(fused_fid),
                        &args,
                        &plan.result_facts,
                        m_sp,
                    )
                })
                .and_then(|(_, call_outs)| b.set_region_results(m_dst, &call_outs))
        })
    })
}

pub(crate) struct LoopTailCtx<'a> {
    pub(crate) plan: &'a SccPlan,
    pub(crate) state_param: Option<ValueId>,
    pub(crate) slot_params: Vec<ValueId>,
    pub(crate) exit_params: Vec<ValueId>,
    pub(crate) body_res_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
}

enum TailTask {
    Lower {
        src_rid: RegionId,
        dst_rid: RegionId,
        vmap: DenseMap<ValueId, ValueId>,
    },
    FinishGamma {
        dst_rid: RegionId,
        pred: ValueId,
        fwd: Vec<ValueId>,
        branches: Vec<RegionId>,
        span: Span,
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
    let mut stack = vec![TailTask::Lower {
        src_rid: root_src,
        dst_rid: root_dst,
        vmap: root_vmap,
    }];
    while let Some(task) = stack.pop() {
        let step = match task {
            TailTask::FinishGamma {
                dst_rid,
                pred,
                fwd,
                branches,
                span,
            } => b
                .emit_gamma(dst_rid, pred, &fwd, &branches, &ctx.body_res_facts, span)
                .and_then(|(_, outs)| b.set_region_results(dst_rid, &outs)),
            TailTask::Lower {
                src_rid,
                dst_rid,
                mut vmap,
            } => lower_one_tail_region(module, b, src_rid, dst_rid, ctx, &mut vmap, &mut stack),
        };
        step?;
    }
    Ok(())
}

fn lower_one_tail_region(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    src_rid: RegionId,
    dst_rid: RegionId,
    ctx: &LoopTailCtx<'_>,
    vmap: &mut DenseMap<ValueId, ValueId>,
    stack: &mut Vec<TailTask>,
) -> Result<(), ZirError> {
    get_region(module, src_rid).and_then(|src_reg| {
        let tail_nid = find_strict_tail_node(module, src_rid);
        let tail_kind = tail_nid.and_then(|nid| module.nodes.get(nid).map(|n| n.kind));
        let is_scc_tail = matches!(
            tail_kind,
            Some(NodeKind::Apply {
                target: ApplyTarget::Direct(c)
            }) if ctx.plan.members.contains(&c)
        ) || matches!(tail_kind, Some(NodeKind::Gamma { .. }));

        let skip_nid = if is_scc_tail { tail_nid } else { None };
        src_reg
            .nodes
            .iter()
            .copied()
            .try_for_each(|nid| {
                if Some(nid) == skip_nid {
                    return Ok(());
                }
                get_node(module, nid).and_then(|node| {
                    if matches!(node.kind, NodeKind::Return) {
                        return Ok(());
                    }
                    if let NodeKind::LoadParam { index } = node.kind {
                        if let Some(&orig_pv) = src_reg.params.get(index as usize)
                            && let Some(&mapped) = vmap.get(orig_pv)
                            && let Some(&out_v) = module.node_outputs(nid).and_then(|o| o.first())
                        {
                            vmap.insert(out_v, mapped);
                        }
                        return Ok(());
                    }
                    clone_node_normal(module, b, dst_rid, nid, vmap)
                })
            })
            .and_then(|()| {
                if let (Some(tnid), Some(tkind)) = (skip_nid, tail_kind) {
                    let sp = module.node_span(tnid).unwrap_or(ctx.span);
                    match tkind {
                        NodeKind::Apply {
                            target: ApplyTarget::Direct(callee),
                        } => {
                            let raw_args = map_inputs(module, tnid, vmap);
                            emit_tail_jump(module, b, dst_rid, callee, raw_args, ctx, sp)
                        }
                        NodeKind::Gamma { branches } => {
                            push_tail_gamma(module, b, dst_rid, tnid, branches, vmap, stack, sp)
                        }
                        _ => Ok(()),
                    }
                } else {
                    emit_tail_exit(b, dst_rid, &src_reg.results, vmap, ctx)
                }
            })
    })
}

fn emit_tail_exit(
    b: &mut ModuleBuilder,
    dst_rid: RegionId,
    src_results: &[ValueId],
    vmap: &DenseMap<ValueId, ValueId>,
    ctx: &LoopTailCtx<'_>,
) -> Result<(), ZirError> {
    b.emit_const(
        dst_rid,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        ctx.span,
    )
    .and_then(|(_, cont_false)| {
        let mut res = Vec::with_capacity(ctx.body_res_facts.len());
        res.push(cont_false);
        if let Some(sp_v) = ctx.state_param {
            res.push(sp_v);
        }
        res.extend_from_slice(&ctx.slot_params);
        for &rv in src_results {
            res.push(vmap.get(rv).copied().unwrap_or(rv));
        }
        b.set_region_results(dst_rid, &res)
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "tail gamma lowering threads builder, target region, vmap, and worklist"
)]
fn push_tail_gamma(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    dst_rid: RegionId,
    tnid: zed_zir::NodeId,
    branches: zed_zir::IdSpan,
    vmap: &DenseMap<ValueId, ValueId>,
    stack: &mut Vec<TailTask>,
    sp: Span,
) -> Result<(), ZirError> {
    let ins = map_inputs(module, tnid, vmap);
    let pred = ins[0];
    let fwd = ins[1..].to_vec();
    let orig_brs = module.gamma_branches(branches).unwrap_or(&[]);
    let mut new_brs = Vec::with_capacity(orig_brs.len());
    let mut br_tasks = Vec::with_capacity(orig_brs.len());
    orig_brs
        .iter()
        .copied()
        .try_for_each(|orig_br| {
            get_region(module, orig_br).and_then(|orig_br_reg| {
                let specs = region_param_specs(module, &orig_br_reg.params);
                b.create_region(RegionKind::GammaBranch, &specs)
                    .map(|(new_br, new_ps)| {
                        let mut br_vmap = vmap.clone();
                        bind_slice(&mut br_vmap, &orig_br_reg.params, &new_ps);
                        new_brs.push(new_br);
                        br_tasks.push(TailTask::Lower {
                            src_rid: orig_br,
                            dst_rid: new_br,
                            vmap: br_vmap,
                        });
                    })
            })
        })
        .map(|()| {
            stack.push(TailTask::FinishGamma {
                dst_rid,
                pred,
                fwd,
                branches: new_brs,
                span: sp,
            });
            for t in br_tasks.into_iter().rev() {
                stack.push(t);
            }
        })
}

fn emit_tail_jump(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    dst_rid: RegionId,
    callee: FuncId,
    args: Vec<ValueId>,
    ctx: &LoopTailCtx<'_>,
    span: Span,
) -> Result<(), ZirError> {
    b.emit_const(
        dst_rid,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        span,
    )
    .and_then(|(_, cont_true)| {
        let mut res = Vec::with_capacity(ctx.body_res_facts.len());
        res.push(cont_true);
        let fill = match ctx.plan.kind {
            ContifySccKind::DeterministicChain => {
                let next_args = if callee == ctx.plan.members[0] {
                    Ok(args)
                } else {
                    ctx.plan.members[1..].iter().try_fold(args, |cur, &lf| {
                        inline_straight_line_body(module, b, lf, dst_rid, &cur)
                    })
                };
                next_args.map(|na| {
                    res.extend_from_slice(&na);
                    res.extend_from_slice(&ctx.exit_params);
                })
            }
            ContifySccKind::StateMachine => {
                let target_idx = ctx
                    .plan
                    .members
                    .iter()
                    .position(|&m| m == callee)
                    .unwrap_or(0);
                emit_state_const(b, dst_rid, ctx.plan.members.len(), target_idx, span).map(
                    |next_state| {
                        res.push(next_state);
                        let mut next_slots = ctx.slot_params.clone();
                        for (p_idx, &arg) in args.iter().enumerate() {
                            next_slots[ctx.plan.param_slots[target_idx][p_idx]] = arg;
                        }
                        res.extend_from_slice(&next_slots);
                        res.extend_from_slice(&ctx.exit_params);
                    },
                )
            }
        };
        fill.and_then(|()| b.set_region_results(dst_rid, &res))
    })
}
