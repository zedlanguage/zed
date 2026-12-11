//! Exact `ParFork` and `DagSchedule` `mustConsume(by:, else:)` linearity
//! verification helpers for [`super::consume`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_intern::SymId;

use super::consume::{ConsumeViolation, ConsumeViolationKind, ReadCtx};
use super::consume_ctrl::{
    ConsumeRegionSummary, Site, child_consumed_and_returned, mark_all_once, mark_once,
    merge_gamma_branch_sets, union_val_sets,
};
use super::consume_graph::{HubLayout, check_exposed_outputs, check_slot_agreement};
use super::par_fork::{dag_chunk_result_val, is_guarded_par_node};
use super::state_graph::canon_val;
use crate::facts::ZirType;
use crate::ir::{NodeKind, RegionId, ValueId, ZirModule};
use crate::par_fork::{DagChunkMeta, DagInputSource, DagSchedulePlan, JoinMode};
use crate::par_fork_io::{par_node_fwd_inputs, try_for_each_par_or_dag_directed_edge};

pub(super) fn check_par_or_dag_consume(
    ctx: &ReadCtx<'_>,
    summaries: &mut [ConsumeRegionSummary],
    site: Site,
    kind: NodeKind,
    ins: &[ValueId],
    consumed: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    if is_guarded_par_node(kind)
        && let Some(&guard) = ins.first()
        && let Some(s) = ctx.spec_of(guard)
    {
        ctx.record(
            violations,
            s,
            ConsumeViolationKind::PackedIntoPrimitive,
            site.rid,
            site.nid,
            guard,
        );
    }
    let fwd = par_node_fwd_inputs(kind, ins);
    match kind {
        NodeKind::ParBool {
            full_scan,
            branches,
            ..
        } => {
            let brs = ctx.m.par_bool_branches(branches).unwrap_or(&[]);
            let join_mode = if full_scan {
                JoinMode::All
            } else {
                JoinMode::CancelOnFalse
            };
            check_all_par_fork_consume(
                ctx, summaries, site, join_mode, brs, fwd, consumed, violations,
            );
        }
        NodeKind::ParFork {
            join_mode: JoinMode::SpeculativeSelect,
            branches,
            ..
        } => {
            let brs = ctx.m.par_fork_branches(branches).unwrap_or(&[]);
            check_spec_select_consume(ctx, summaries, site, brs, fwd, consumed, violations);
        }
        NodeKind::ParFork {
            join_mode,
            branches,
            ..
        } => {
            let brs = ctx.m.par_fork_branches(branches).unwrap_or(&[]);
            check_all_par_fork_consume(
                ctx, summaries, site, join_mode, brs, fwd, consumed, violations,
            );
        }
        NodeKind::DagSchedule { schedule_idx, .. } => {
            check_dag_schedule_consume(
                ctx,
                summaries,
                site,
                schedule_idx,
                fwd,
                consumed,
                violations,
            );
        }
        _ => {}
    }
}

fn check_spec_select_consume(
    ctx: &ReadCtx<'_>,
    summaries: &mut [ConsumeRegionSummary],
    site: Site,
    brs: &[RegionId],
    fwd: &[ValueId],
    consumed: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let Some((&cond_br, arms)) = brs.split_first() else {
        return;
    };
    let outs = ctx.m.node_outputs(site.nid).unwrap_or(&[]);
    let fb = fwd.first().copied().unwrap_or(ValueId(0));
    let (mut cond_moved, cond_r) =
        child_consumed_and_returned(ctx, summaries, site, cond_br, fwd, 0, violations);
    if let Some(s) = summaries[cond_br.index()]
        .ret_slot_specs
        .first()
        .copied()
        .flatten()
    {
        let cv = ctx.m.regions.as_slice()[cond_br.index()]
            .results
            .first()
            .copied()
            .unwrap_or(fb);
        ctx.record(
            violations,
            s,
            ConsumeViolationKind::UnconsumedAtExit,
            site.rid,
            site.nid,
            cv,
        );
    }
    union_val_sets(&mut cond_moved, cond_r);
    mark_all_once(ctx, site, cond_moved, consumed, violations);
    let mut arm_c = Vec::with_capacity(arms.len());
    let mut arm_r = Vec::with_capacity(arms.len());
    for &arm in arms {
        let (cs, rs) = child_consumed_and_returned(ctx, summaries, site, arm, fwd, 0, violations);
        arm_c.push(cs);
        arm_r.push(rs);
    }
    let mut all_arm = merge_gamma_branch_sets(ctx, site, arm_c, violations);
    let ret_arm = merge_gamma_branch_sets(ctx, site, arm_r, violations);
    if let Some(&first_arm) = arms.first() {
        let f_slots = &summaries[first_arm.index()].ret_slot_specs;
        let f_vals = &ctx.m.regions.as_slice()[first_arm.index()].results;
        for &arm in &arms[1..] {
            let slots = &summaries[arm.index()].ret_slot_specs;
            let vals = &ctx.m.regions.as_slice()[arm.index()].results;
            check_slot_agreement(ctx, site, f_slots, slots, f_vals, vals, violations);
        }
        check_exposed_outputs(ctx, site, f_slots, outs, fb, violations);
    }
    union_val_sets(&mut all_arm, ret_arm);
    mark_all_once(ctx, site, all_arm, consumed, violations);
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks All/CancelOnFalse/CancelOnTrue ParFork branches against outer mustConsume state"
)]
fn check_all_par_fork_consume(
    ctx: &ReadCtx<'_>,
    summaries: &mut [ConsumeRegionSummary],
    site: Site,
    join_mode: JoinMode,
    brs: &[RegionId],
    fwd: &[ValueId],
    consumed: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let outs = ctx.m.node_outputs(site.nid).unwrap_or(&[]);
    let fb = fwd.first().copied().unwrap_or(ValueId(0));
    let cancellable = matches!(join_mode, JoinMode::CancelOnFalse | JoinMode::CancelOnTrue);
    for (idx, &br) in brs.iter().enumerate() {
        let (branch_consumed, rset) =
            child_consumed_and_returned(ctx, summaries, site, br, fwd, 0, violations);
        if cancellable {
            for &v in &branch_consumed {
                if let Some(s) = ctx.spec_of(v) {
                    ctx.record(
                        violations,
                        s,
                        ConsumeViolationKind::BranchConsumptionMismatch,
                        site.rid,
                        site.nid,
                        v,
                    );
                }
            }
        }
        let mut moved = branch_consumed;
        union_val_sets(&mut moved, rset);
        mark_all_once(ctx, site, moved, consumed, violations);
        if let Some(spec_idx) = summaries[br.index()]
            .ret_slot_specs
            .first()
            .copied()
            .flatten()
        {
            let target = matches!(join_mode, JoinMode::All)
                .then(|| outs.get(idx).copied())
                .flatten();
            if target.and_then(|ov| ctx.spec_of(ov)) != Some(spec_idx) {
                ctx.record(
                    violations,
                    spec_idx,
                    ConsumeViolationKind::UnconsumedAtExit,
                    site.rid,
                    site.nid,
                    target.unwrap_or(fb),
                );
            }
        }
    }
}

fn check_dag_schedule_consume(
    ctx: &ReadCtx<'_>,
    summaries: &mut [ConsumeRegionSummary],
    site: Site,
    schedule_idx: u32,
    outer: &[ValueId],
    consumed: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let Some(plan) = ctx.m.dag_schedule_plan(schedule_idx) else {
        return;
    };
    let fb = outer.first().copied().unwrap_or(ValueId(0));
    let mut inter_used: FastHashSet<(u32, u32)> = FastHashSet::default();
    for meta in &plan.chunks {
        let moved = collect_dag_chunk_consume(
            ctx,
            summaries,
            site,
            plan,
            meta,
            outer,
            fb,
            &mut inter_used,
            violations,
        );
        mark_all_once(ctx, site, moved, consumed, violations);
    }
    check_dag_schedule_outputs(ctx, summaries, site, plan, fb, &mut inter_used, violations);
}

#[expect(
    clippy::too_many_arguments,
    reason = "collects outer and inter-chunk mustConsume movements for one DagSchedule chunk"
)]
fn collect_dag_chunk_consume(
    ctx: &ReadCtx<'_>,
    summaries: &mut [ConsumeRegionSummary],
    site: Site,
    plan: &DagSchedulePlan,
    meta: &DagChunkMeta,
    outer: &[ValueId],
    fb: ValueId,
    inter_used: &mut FastHashSet<(u32, u32)>,
    violations: &mut Vec<ConsumeViolation>,
) -> FastHashSet<ValueId> {
    let s = &mut summaries[meta.region.index()];
    let mut moved = std::mem::take(&mut s.consumed_outer);
    let c_params = std::mem::take(&mut s.consumed_params);
    let r_outer = std::mem::take(&mut s.returned_outer);
    let r_params = std::mem::take(&mut s.returned_params);
    union_val_sets(&mut moved, r_outer);
    let all_params: FastHashSet<usize> = c_params.into_iter().chain(r_params).collect();
    for pidx in all_params {
        match meta.input_sources.get(pidx).copied() {
            Some(DagInputSource::OuterInput(slot)) => {
                if let Some(&fv) = outer.get(slot as usize) {
                    mark_once(ctx, site, canon_val(ctx.m, fv), &mut moved, violations);
                }
            }
            Some(DagInputSource::ChunkOutput { chunk, result_idx }) => {
                if !inter_used.insert((chunk, result_idx))
                    && let Some(spec_idx) = chunk_ret_spec(summaries, plan, chunk, result_idx)
                {
                    let v = dag_chunk_result_val(ctx.m, plan, chunk, result_idx).unwrap_or(fb);
                    ctx.record(
                        violations,
                        spec_idx,
                        ConsumeViolationKind::DoubleConsumed,
                        site.rid,
                        site.nid,
                        v,
                    );
                }
            }
            None => {}
        }
    }
    moved
}

fn check_dag_schedule_outputs(
    ctx: &ReadCtx<'_>,
    summaries: &[ConsumeRegionSummary],
    site: Site,
    plan: &DagSchedulePlan,
    fb: ValueId,
    inter_used: &mut FastHashSet<(u32, u32)>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let outs = ctx.m.node_outputs(site.nid).unwrap_or(&[]);
    for (out_i, &(chunk, ridx)) in plan.output_sources.iter().enumerate() {
        if let Some(spec_idx) = chunk_ret_spec(summaries, plan, chunk, ridx) {
            let ov = outs.get(out_i).copied();
            if !inter_used.insert((chunk, ridx)) {
                ctx.record(
                    violations,
                    spec_idx,
                    ConsumeViolationKind::DoubleConsumed,
                    site.rid,
                    site.nid,
                    ov.unwrap_or(fb),
                );
            }
            if ov.and_then(|v| ctx.spec_of(v)) != Some(spec_idx) {
                ctx.record(
                    violations,
                    spec_idx,
                    ConsumeViolationKind::UnconsumedAtExit,
                    site.rid,
                    site.nid,
                    ov.unwrap_or(fb),
                );
            }
        }
    }
    for (ci, meta) in plan.chunks.iter().enumerate() {
        let ci_u32 = u32::try_from(ci).unwrap_or(u32::MAX);
        for (ri, &slot_spec) in summaries[meta.region.index()]
            .ret_slot_specs
            .iter()
            .enumerate()
        {
            let ri_u32 = u32::try_from(ri).unwrap_or(u32::MAX);
            if let Some(spec_idx) = slot_spec
                && !inter_used.contains(&(ci_u32, ri_u32))
            {
                let v = ctx.m.regions.as_slice()[meta.region.index()]
                    .results
                    .get(ri)
                    .copied()
                    .unwrap_or(fb);
                ctx.record(
                    violations,
                    spec_idx,
                    ConsumeViolationKind::UnconsumedAtExit,
                    site.rid,
                    site.nid,
                    v,
                );
            }
        }
    }
}

fn chunk_ret_spec(
    summaries: &[ConsumeRegionSummary],
    plan: &DagSchedulePlan,
    chunk: u32,
    result_idx: u32,
) -> Option<usize> {
    plan.chunks
        .get(chunk as usize)
        .and_then(|c| summaries.get(c.region.index()))
        .and_then(|s| s.ret_slot_specs.get(result_idx as usize))
        .copied()
        .flatten()
}

pub(super) fn add_par_or_dag_tag_edges(
    m: &ZirModule,
    kind: NodeKind,
    ins: &[ValueId],
    outs: &[ValueId],
    hubs: &HubLayout,
    adj: &mut [Vec<(usize, Option<SymId>)>],
) {
    let bool_reduce = matches!(
        kind,
        NodeKind::ParFork {
            join_mode: JoinMode::CancelOnFalse | JoinMode::CancelOnTrue,
            ..
        }
    );
    let _ = try_for_each_par_or_dag_directed_edge::<std::convert::Infallible>(
        m,
        kind,
        ins,
        outs,
        |src, dst, is_out| {
            if !(is_out && bool_reduce) {
                adj[src.index()].push((dst.index(), None));
            }
            if !is_out && m.edge_fact(src).is_some_and(|f| f.ty == ZirType::Unknown) {
                adj[dst.index()].push((src.index(), None));
            }
            Ok(())
        },
    );
    match kind {
        NodeKind::ParFork {
            join_mode,
            branches,
            ..
        } => {
            for (idx, &br) in m
                .par_fork_branches(branches)
                .unwrap_or(&[])
                .iter()
                .enumerate()
            {
                let target_out = match join_mode {
                    JoinMode::All => outs.get(idx).copied(),
                    JoinMode::CancelOnFalse | JoinMode::CancelOnTrue => None,
                    JoinMode::SpeculativeSelect => {
                        (idx >= 1).then(|| outs.first().copied()).flatten()
                    }
                };
                if let (Some(hub), Some(ov)) = (hubs.slot(br, 0), target_out) {
                    adj[hub].push((ov.index(), None));
                }
            }
        }
        NodeKind::DagSchedule { schedule_idx, .. } => {
            add_dag_hub_tag_edges(m, schedule_idx, outs, hubs, adj);
        }
        _ => {}
    }
}

fn add_dag_hub_tag_edges(
    m: &ZirModule,
    schedule_idx: u32,
    outs: &[ValueId],
    hubs: &HubLayout,
    adj: &mut [Vec<(usize, Option<SymId>)>],
) {
    let Some(plan) = m.dag_schedule_plan(schedule_idx) else {
        return;
    };
    for meta in &plan.chunks {
        let Some(creg) = m.regions.get(meta.region) else {
            continue;
        };
        for (&src, &param) in meta.input_sources.iter().zip(&creg.params) {
            if let DagInputSource::ChunkOutput { chunk, result_idx } = src
                && let Some(prod) = plan.chunks.get(chunk as usize)
                && let Some(hub) = hubs.slot(prod.region, result_idx as usize)
            {
                adj[hub].push((param.index(), None));
            }
        }
    }
    for (&ov, &(chunk, ridx)) in outs.iter().zip(&plan.output_sources) {
        if let Some(prod) = plan.chunks.get(chunk as usize)
            && let Some(hub) = hubs.slot(prod.region, ridx as usize)
        {
            adj[hub].push((ov.index(), None));
        }
    }
}
