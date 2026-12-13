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
        theta_in.push(emit_sentinel(b, fused_body, ef, sp)?);
    }

    let mut carried_facts = Vec::with_capacity(1 + plan.shared_slots.len() + exit_facts.len());
    carried_facts.push(state_tag_fact(plan.members.len()));
    carried_facts.extend(plan.shared_slots.iter().cloned());
    carried_facts.extend(exit_facts.iter().cloned());

    let theta_specs: Vec<ParamSpec> = carried_facts.iter().cloned().map(ParamSpec::new).collect();
    let (theta_body, theta_params) = b.create_region(RegionKind::ThetaBody, &theta_specs)?;

    let mut body_res_facts = Vec::with_capacity(1 + carried_facts.len());
    body_res_facts.push(EdgeFact::typed(ZirType::Bool));
    body_res_facts.extend(carried_facts.iter().cloned());

    let ctx = LoopTailCtx {
        plan,
        state_param: Some(theta_params[0]),
        slot_params: theta_params[1..1 + plan.shared_slots.len()].to_vec(),
        exit_params: theta_params[1 + plan.shared_slots.len()..].to_vec(),
        body_res_facts: body_res_facts.clone(),
        span: sp,
    };

    let mut branches = Vec::with_capacity(plan.members.len());
    for (m_idx, &fid) in plan.members.iter().enumerate() {
        let (br_rid, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let orig_body = get_func(module, fid)?.body;
        let orig_params = &get_region(module, orig_body)?.params;
        let mut vmap = DenseMap::with_capacity(module.values.len());
        for (p_idx, &orig_pv) in orig_params.iter().enumerate() {
            vmap.insert(orig_pv, ctx.slot_params[plan.param_slots[m_idx][p_idx]]);
        }
        lower_region_tail(module, b, orig_body, br_rid, &ctx, vmap)?;
        branches.push(br_rid);
    }

    let (_, gamma_outs) = b.emit_gamma(
        theta_body,
        theta_params[0],
        &[],
        &branches,
        &body_res_facts,
        sp,
    )?;
    b.set_region_results(theta_body, &gamma_outs)?;

    let (_, theta_outs) = b.emit_theta(fused_body, theta_body, &theta_in, &carried_facts, sp)?;
    b.set_region_results(fused_body, &theta_outs[1 + plan.shared_slots.len()..])?;

    for (m_idx, &fid) in plan.members.iter().enumerate() {
        emit_state_machine_wrapper(
            module,
            b,
            plan,
            fused_fid,
            m_idx,
            fid,
            &fn_regions[fid.index()],
        )?;
    }
    Ok(())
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
    let m_sp = get_func(module, fid)?.span;
    let (m_dst, ref m_params) = *dst;
    let mut args = Vec::with_capacity(1 + plan.shared_slots.len());
    args.push(emit_state_const(b, m_dst, plan.members.len(), m_idx, m_sp)?);
    let mut slot_vals: Vec<Option<ValueId>> = vec![None; plan.shared_slots.len()];
    for (p_idx, &pv) in m_params.iter().enumerate() {
        slot_vals[plan.param_slots[m_idx][p_idx]] = Some(pv);
    }
    for (s_idx, sv_opt) in slot_vals.into_iter().enumerate() {
        let val = match sv_opt {
            Some(v) => v,
            None => emit_sentinel(b, m_dst, &plan.shared_slots[s_idx], m_sp)?,
        };
        args.push(val);
    }
    let (_, call_outs) = b.emit_apply(
        m_dst,
        ApplyTarget::Direct(fused_fid),
        &args,
        &plan.result_facts,
        m_sp,
    )?;
    b.set_region_results(m_dst, &call_outs)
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
        match task {
            TailTask::FinishGamma {
                dst_rid,
                pred,
                fwd,
                branches,
                span,
            } => {
                let (_, outs) =
                    b.emit_gamma(dst_rid, pred, &fwd, &branches, &ctx.body_res_facts, span)?;
                b.set_region_results(dst_rid, &outs)?;
            }
            TailTask::Lower {
                src_rid,
                dst_rid,
                mut vmap,
            } => {
                lower_one_tail_region(module, b, src_rid, dst_rid, ctx, &mut vmap, &mut stack)?;
            }
        }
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
    let src_reg = get_region(module, src_rid)?;
    let tail_nid = find_strict_tail_node(module, src_rid);
    let tail_kind = tail_nid.and_then(|nid| module.nodes.get(nid).map(|n| n.kind));
    let is_scc_tail = matches!(
        tail_kind,
        Some(NodeKind::Apply {
            target: ApplyTarget::Direct(c)
        }) if ctx.plan.members.contains(&c)
    ) || matches!(tail_kind, Some(NodeKind::Gamma { .. }));

    let skip_nid = if is_scc_tail { tail_nid } else { None };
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

    if let (Some(tnid), Some(tkind)) = (skip_nid, tail_kind) {
        let sp = module.node_span(tnid).unwrap_or(ctx.span);
        match tkind {
            NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } => {
                let raw_args = map_inputs(module, tnid, vmap);
                emit_tail_jump(module, b, dst_rid, callee, raw_args, ctx, sp)?;
            }
            NodeKind::Gamma { branches } => {
                push_tail_gamma(module, b, dst_rid, tnid, branches, vmap, stack, sp)?;
            }
            _ => {}
        }
    } else {
        let cont_false = b
            .emit_const(
                dst_rid,
                ConstVal::Bool(false),
                EdgeFact::typed(ZirType::Bool),
                ctx.span,
            )?
            .1;
        let mut res = Vec::with_capacity(ctx.body_res_facts.len());
        res.push(cont_false);
        if let Some(sp_v) = ctx.state_param {
            res.push(sp_v);
        }
        res.extend_from_slice(&ctx.slot_params);
        for &rv in &src_reg.results {
            res.push(vmap.get(rv).copied().unwrap_or(rv));
        }
        b.set_region_results(dst_rid, &res)?;
    }
    Ok(())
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
    for &orig_br in orig_brs {
        let orig_br_reg = get_region(module, orig_br)?;
        let specs = region_param_specs(module, &orig_br_reg.params);
        let (new_br, new_ps) = b.create_region(RegionKind::GammaBranch, &specs)?;
        let mut br_vmap = vmap.clone();
        bind_slice(&mut br_vmap, &orig_br_reg.params, &new_ps);
        new_brs.push(new_br);
        br_tasks.push(TailTask::Lower {
            src_rid: orig_br,
            dst_rid: new_br,
            vmap: br_vmap,
        });
    }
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
    Ok(())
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
    let cont_true = b
        .emit_const(
            dst_rid,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            span,
        )?
        .1;
    let mut res = Vec::with_capacity(ctx.body_res_facts.len());
    res.push(cont_true);

    match ctx.plan.kind {
        ContifySccKind::DeterministicChain => {
            let next_args = if callee == ctx.plan.members[0] {
                args
            } else {
                let mut cur = args;
                for &link_fid in &ctx.plan.members[1..] {
                    cur = inline_straight_line_body(module, b, link_fid, dst_rid, &cur)?;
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
    b.set_region_results(dst_rid, &res)
}
