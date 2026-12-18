//! Iterative `O(V + E)` RVSDG lowering for Mutual Tail-Call SCC Contification
//! (`Wave O2-A`): Deterministic-Chain fast-path (`m_0 -> m_1 -> ... -> m_{k-1} -> m_0`)
//! and General State-Machine `Theta` + `Gamma` dispatch.

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_verify::{ContifySccGroupCert, ContifySccKind};
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, RegionId, RegionKind,
    ValueId, ZirError, ZirModule, ZirType,
};

use crate::contify_scc_analyze::{SccPlan, find_strict_tail_node};
use crate::contify_scc_clone::{
    assemble_theta_results, bind_slice, clone_node_normal, clone_region_normal, emit_sentinel,
    emit_state_const, get_func, get_node, get_region, map_inputs, non_state_exit_facts,
    region_param_specs, state_tag_fact,
};
use crate::contify_scc_lower_sm::{LoopTailCtx, lower_region_tail};
use crate::contify_scc_slots::map_result_state_slots;

/// Rebuilds `module` with every SCC in `plans` contified into a single `Theta` loop.
pub(crate) fn lower_contify_sccs(
    module: &ZirModule,
    plans: &[SccPlan],
) -> Result<(ZirModule, Vec<ContifySccGroupCert>), ZirError> {
    let mut b = ModuleBuilder::new();
    let mut member_to_plan: FastHashMap<FuncId, (usize, usize)> = FastHashMap::default();
    for (p_idx, plan) in plans.iter().enumerate() {
        for (m_idx, &fid) in plan.members.iter().enumerate() {
            member_to_plan.insert(fid, (p_idx, m_idx));
        }
    }

    let (fn_regions, plan_fused_func, plan_fused_region) =
        declare_funcs_and_fused(module, &mut b, plans)?;

    for (fid, fdef) in module.funcs.iter_enumerated() {
        if member_to_plan.contains_key(&fid) {
            continue;
        }
        let (dst_body, ref dst_params) = fn_regions[fid.index()];
        let mut vmap = DenseMap::with_capacity(module.values.len());
        bind_slice(
            &mut vmap,
            &get_region(module, fdef.body)?.params,
            dst_params,
        );
        clone_region_normal(module, &mut b, fdef.body, dst_body, &mut vmap)?;
    }

    let mut group_certs = Vec::with_capacity(plans.len());
    for (p_idx, plan) in plans.iter().enumerate() {
        let fused_fid = plan_fused_func[p_idx];
        match plan.kind {
            ContifySccKind::DeterministicChain => {
                lower_chain_scc(module, &mut b, plan, &fn_regions)?;
            }
            ContifySccKind::StateMachine => {
                let (fused_body, ref fused_params) = plan_fused_region[p_idx];
                lower_state_machine_scc(
                    module,
                    &mut b,
                    plan,
                    fused_fid,
                    fused_body,
                    fused_params,
                    &fn_regions,
                )?;
            }
        }
        group_certs.push(ContifySccGroupCert {
            kind: plan.kind,
            entry_func: plan.entry_func,
            fused_func: fused_fid,
            members: plan.members.clone(),
            shared_slot_count: u32::try_from(plan.shared_slots.len()).unwrap_or(u32::MAX),
            result_count: u32::try_from(plan.result_facts.len()).unwrap_or(u32::MAX),
        });
    }

    let mut out = b.finish();
    copy_module_metadata(module, &mut out);
    Ok((out, group_certs))
}

type FusedDeclTuple = (
    Vec<(RegionId, Vec<ValueId>)>,
    Vec<FuncId>,
    Vec<(RegionId, Vec<ValueId>)>,
);

fn declare_funcs_and_fused(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    plans: &[SccPlan],
) -> Result<FusedDeclTuple, ZirError> {
    let mut fn_regions = Vec::with_capacity(module.funcs.len());
    for (_, fdef) in module.funcs.iter_enumerated() {
        let orig_reg = get_region(module, fdef.body)?;
        let specs = region_param_specs(module, orig_reg.params.as_slice());
        let (_, body, params) = b.begin_function(fdef.name, &specs, fdef.exported, fdef.span)?;
        fn_regions.push((body, params));
    }
    let mut plan_fused_func = Vec::with_capacity(plans.len());
    let mut plan_fused_region = vec![(RegionId(0), Vec::new()); plans.len()];
    for (p_idx, plan) in plans.iter().enumerate() {
        if plan.kind == ContifySccKind::DeterministicChain {
            plan_fused_func.push(plan.entry_func);
        } else {
            let entry_def = get_func(module, plan.entry_func)?;
            let mut specs = Vec::with_capacity(1 + plan.shared_slots.len());
            specs.push(ParamSpec::new(state_tag_fact(plan.members.len())));
            for sf in &plan.shared_slots {
                specs.push(ParamSpec::new(sf.clone()));
            }
            let (fused_fid, body, params) =
                b.begin_function(entry_def.name, &specs, false, entry_def.span)?;
            plan_fused_func.push(fused_fid);
            plan_fused_region[p_idx] = (body, params);
        }
    }
    Ok((fn_regions, plan_fused_func, plan_fused_region))
}

fn copy_module_metadata(src: &ZirModule, dst: &mut ZirModule) {
    dst.entry = src.entry;
    dst.cryptosafe_funcs.clone_from(&src.cryptosafe_funcs);
    dst.memoized_funcs.clone_from(&src.memoized_funcs);
    dst.intrinsics.clone_from(&src.intrinsics);
    dst.foreign_imports.clone_from(&src.foreign_imports);
    dst.c_exports.clone_from(&src.c_exports);
    dst.linalg_tags.clone_from(&src.linalg_tags);
    dst.ad_sites.clone_from(&src.ad_sites);
    dst.theta_plans.clone_from(&src.theta_plans);
    dst.frame_plans.clone_from(&src.frame_plans);
    dst.cpu_tiers.clone_from(&src.cpu_tiers);
}

fn lower_chain_scc(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    plan: &SccPlan,
    fn_regions: &[(RegionId, Vec<ValueId>)],
) -> Result<(), ZirError> {
    let m0 = plan.members[0];
    let m0_def = get_func(module, m0)?;
    let sp = m0_def.span;
    let (m0_dst_body, ref m0_dst_params) = fn_regions[m0.index()];
    let result_state_slots =
        map_result_state_slots(&plan.shared_slots, &plan.param_slots, &plan.result_facts)
            .unwrap_or_default();
    let exit_facts = non_state_exit_facts(&plan.result_facts, &result_state_slots);

    let mut theta_in = Vec::with_capacity(m0_dst_params.len() + exit_facts.len());
    theta_in.extend_from_slice(m0_dst_params);
    push_exit_sentinels(b, m0_dst_body, &exit_facts, sp, &mut theta_in)?;

    let mut carried_facts = Vec::with_capacity(plan.shared_slots.len() + exit_facts.len());
    carried_facts.extend(plan.shared_slots.iter().cloned());
    carried_facts.extend(exit_facts.iter().cloned());

    let theta_specs: Vec<ParamSpec> = carried_facts.iter().cloned().map(ParamSpec::new).collect();
    let (theta_body, theta_params) = b.create_region(RegionKind::ThetaBody, &theta_specs)?;

    let mut body_res_facts = Vec::with_capacity(1 + carried_facts.len());
    body_res_facts.push(EdgeFact::typed(ZirType::Bool));
    body_res_facts.extend(carried_facts.iter().cloned());

    let ctx = LoopTailCtx {
        plan,
        state_param: None,
        slot_params: theta_params[..plan.shared_slots.len()].to_vec(),
        exit_params: theta_params[plan.shared_slots.len()..].to_vec(),
        result_state_slots: result_state_slots.clone(),
        body_res_facts,
        span: sp,
    };

    let m0_orig_body = m0_def.body;
    let mut vmap = DenseMap::with_capacity(module.values.len());
    bind_slice(
        &mut vmap,
        &get_region(module, m0_orig_body)?.params,
        &ctx.slot_params,
    );
    lower_region_tail(module, b, m0_orig_body, theta_body, &ctx, vmap)?;

    let (_, theta_outs) = b.emit_theta(m0_dst_body, theta_body, &theta_in, &carried_facts, sp)?;
    let final_outs =
        assemble_theta_results(&theta_outs, 0, plan.shared_slots.len(), &result_state_slots);
    b.set_region_results(m0_dst_body, &final_outs)?;

    for idx in 1..plan.members.len() {
        let mi = plan.members[idx];
        let mi_sp = get_func(module, mi)?.span;
        let (mi_dst, ref mi_params) = fn_regions[mi.index()];
        let mut cur_args = mi_params.clone();
        for &link_fid in &plan.members[idx..] {
            cur_args = inline_straight_line_body(module, b, link_fid, mi_dst, &cur_args)?;
        }
        let (_, call_outs) = b.emit_apply(
            mi_dst,
            ApplyTarget::Direct(m0),
            &cur_args,
            &plan.result_facts,
            mi_sp,
        )?;
        b.set_region_results(mi_dst, &call_outs)?;
    }
    Ok(())
}

fn lower_state_machine_scc(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    plan: &SccPlan,
    fused_fid: FuncId,
    fused_body: RegionId,
    fused_params: &[ValueId],
    fn_regions: &[(RegionId, Vec<ValueId>)],
) -> Result<(), ZirError> {
    let sp = get_func(module, plan.entry_func)?.span;
    let result_state_slots =
        map_result_state_slots(&plan.shared_slots, &plan.param_slots, &plan.result_facts)
            .unwrap_or_default();
    let exit_facts = non_state_exit_facts(&plan.result_facts, &result_state_slots);

    let mut theta_in = Vec::with_capacity(fused_params.len() + exit_facts.len());
    theta_in.extend_from_slice(fused_params);
    push_exit_sentinels(b, fused_body, &exit_facts, sp, &mut theta_in)?;

    let mut carried_facts = Vec::with_capacity(1 + plan.shared_slots.len() + exit_facts.len());
    carried_facts.push(state_tag_fact(plan.members.len()));
    carried_facts.extend(plan.shared_slots.iter().cloned());
    carried_facts.extend(exit_facts.iter().cloned());

    let theta_specs: Vec<ParamSpec> = carried_facts.iter().cloned().map(ParamSpec::new).collect();
    let mut body_res_facts = Vec::with_capacity(1 + carried_facts.len());
    body_res_facts.push(EdgeFact::typed(ZirType::Bool));
    body_res_facts.extend(carried_facts.iter().cloned());

    let (theta_body, theta_params) = b.create_region(RegionKind::ThetaBody, &theta_specs)?;
    let ctx = LoopTailCtx {
        plan,
        state_param: Some(theta_params[0]),
        slot_params: theta_params[1..1 + plan.shared_slots.len()].to_vec(),
        exit_params: theta_params[1 + plan.shared_slots.len()..].to_vec(),
        result_state_slots: result_state_slots.clone(),
        body_res_facts: body_res_facts.clone(),
        span: sp,
    };
    let branches = lower_sm_branches(module, b, &ctx)?;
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
    let final_outs = assemble_theta_results(
        &theta_outs,
        1,
        1 + plan.shared_slots.len(),
        &result_state_slots,
    );
    b.set_region_results(fused_body, &final_outs)?;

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

fn lower_sm_branches(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    ctx: &LoopTailCtx<'_>,
) -> Result<Vec<RegionId>, ZirError> {
    let mut branches = Vec::with_capacity(ctx.plan.members.len());
    for (m_idx, &fid) in ctx.plan.members.iter().enumerate() {
        let (br_rid, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let orig_body = get_func(module, fid)?.body;
        let orig_params = &get_region(module, orig_body)?.params;
        let mut vmap = DenseMap::with_capacity(module.values.len());
        for (p_idx, &orig_pv) in orig_params.iter().enumerate() {
            vmap.insert(orig_pv, ctx.slot_params[ctx.plan.param_slots[m_idx][p_idx]]);
        }
        lower_region_tail(module, b, orig_body, br_rid, ctx, vmap)?;
        branches.push(br_rid);
    }
    Ok(branches)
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
    let m_sp = get_func(module, fid)?.span;
    let mut args = Vec::with_capacity(1 + plan.shared_slots.len());
    args.push(emit_state_const(b, m_dst, plan.members.len(), m_idx, m_sp)?);
    let mut slot_vals: Vec<Option<ValueId>> = vec![None; plan.shared_slots.len()];
    for (p_idx, &pv) in m_params.iter().enumerate() {
        slot_vals[plan.param_slots[m_idx][p_idx]] = Some(pv);
    }
    for (s_idx, sv_opt) in slot_vals.into_iter().enumerate() {
        match sv_opt {
            Some(v) => args.push(v),
            None => args.push(emit_sentinel(b, m_dst, &plan.shared_slots[s_idx], m_sp)?),
        }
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

pub(crate) fn inline_straight_line_body(
    module: &ZirModule,
    b: &mut ModuleBuilder,
    fid: FuncId,
    dst_rid: RegionId,
    args: &[ValueId],
) -> Result<Vec<ValueId>, ZirError> {
    let src_rid = get_func(module, fid)?.body;
    let src_reg = get_region(module, src_rid)?;
    let tail_nid = find_strict_tail_node(module, src_rid);
    let mut vmap = DenseMap::with_capacity(module.values.len());
    bind_slice(&mut vmap, &src_reg.params, args);

    for &nid in &src_reg.nodes {
        if Some(nid) == tail_nid {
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
        clone_node_normal(module, b, dst_rid, nid, &mut vmap)?;
    }

    match tail_nid {
        Some(tnid) => Ok(map_inputs(module, tnid, &vmap)),
        None => Ok(Vec::new()),
    }
}

fn push_exit_sentinels(
    b: &mut ModuleBuilder,
    rid: RegionId,
    exit_facts: &[EdgeFact],
    sp: Span,
    out: &mut Vec<ValueId>,
) -> Result<(), ZirError> {
    for ef in exit_facts {
        out.push(emit_sentinel(b, rid, ef, sp)?);
    }
    Ok(())
}
