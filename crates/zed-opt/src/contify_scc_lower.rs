//! Iterative `O(V + E)` RVSDG lowering for Mutual Tail-Call SCC Contification
//! (`Wave O2-A`): Deterministic-Chain fast-path (`m_0 -> m_1 -> ... -> m_{k-1} -> m_0`)
//! and General State-Machine `Theta` + `Gamma` dispatch.

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_hash::FastHashMap;
use zed_verify::{ContifySccGroupCert, ContifySccKind};
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, RegionId, RegionKind,
    ValueId, ZirError, ZirModule, ZirType,
};

use crate::contify_scc_analyze::{SccPlan, find_strict_tail_node};
use crate::contify_scc_clone::{
    bind_slice, clone_node_normal, clone_region_normal, emit_sentinel, get_func, get_node,
    get_region, map_inputs, region_param_specs, state_tag_fact, widened_exit_facts,
};
use crate::contify_scc_lower_sm::{LoopTailCtx, lower_region_tail, lower_state_machine_scc};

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
                let (fused_body, ref fused_params) =
                    plan_fused_region[p_idx]
                        .clone()
                        .ok_or(ZirError::RegionOutOfBounds {
                            region: RegionId(0),
                            count: 0,
                        })?;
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
    Vec<Option<(RegionId, Vec<ValueId>)>>,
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
    let mut plan_fused_region = vec![None; plans.len()];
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
            plan_fused_region[p_idx] = Some((body, params));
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
    let sp = get_func(module, m0)?.span;
    let (m0_dst_body, ref m0_dst_params) = fn_regions[m0.index()];
    let exit_facts = widened_exit_facts(&plan.result_facts);

    let mut theta_in = Vec::with_capacity(m0_dst_params.len() + exit_facts.len());
    theta_in.extend_from_slice(m0_dst_params);
    for ef in &exit_facts {
        theta_in.push(emit_sentinel(b, m0_dst_body, ef, sp)?);
    }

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
        body_res_facts,
        span: sp,
    };

    let m0_orig_body = get_func(module, m0)?.body;
    let mut vmap = DenseMap::with_capacity(module.values.len());
    bind_slice(
        &mut vmap,
        &get_region(module, m0_orig_body)?.params,
        &ctx.slot_params,
    );
    lower_region_tail(module, b, m0_orig_body, theta_body, &ctx, vmap)?;

    let (_, theta_outs) = b.emit_theta(m0_dst_body, theta_body, &theta_in, &carried_facts, sp)?;
    b.set_region_results(m0_dst_body, &theta_outs[plan.shared_slots.len()..])?;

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
