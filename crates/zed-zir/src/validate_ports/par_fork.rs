//! Exact `ParFork` and `DagSchedule` state-type and linear port-token
//! verification helpers for [`super`].
//!
//! Uses [`crate::par_fork_io`] directed I/O edges instead of positional `Gamma`
//! assumptions so `ForkMode::Guarded` guards, `JoinMode::All` multi-outputs,
//! `JoinMode::SpeculativeSelect` condition-vs-arm isolation, and `DagSchedule`
//! `OuterInput`/`ChunkOutput`/`output_sources` wiring are checked in `O(V + E)`.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;

use super::linearity::{RegionAccum, child_used_owned, child_used_poly_owned};
use super::state_graph::canon_val;
use super::summary::{ParametricSolver, PortViolation};
use super::{
    LinCtx, LinearToken, MSG_ALIAS_CHILD, MSG_BAD_IN, MSG_BAD_OUT, MSG_FORK, MSG_GAMMA_PRED,
    MSG_RET_USED, RegionStateSummary, TokenSummary, port_err, union_sets,
};
use crate::error::ZirError;
use crate::ir::{NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::par_fork::{DagChunkMeta, DagInputSource, DagSchedulePlan, ForkMode, JoinMode};
use crate::par_fork_io::{par_node_fwd_inputs, try_for_each_par_or_dag_directed_edge};

pub(super) const fn is_guarded_par_node(kind: NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::ParFork {
            fork_mode: ForkMode::Guarded,
            ..
        } | NodeKind::DagSchedule {
            fork_mode: ForkMode::Guarded,
            ..
        }
    )
}

pub(super) fn dag_chunk_result_val(
    m: &ZirModule,
    plan: &DagSchedulePlan,
    chunk: u32,
    result_idx: u32,
) -> Option<ValueId> {
    plan.chunks
        .get(chunk as usize)
        .and_then(|c| m.regions.get(c.region))
        .and_then(|r| r.results.get(result_idx as usize))
        .copied()
}

impl ParametricSolver<'_> {
    pub(super) fn check_par_or_dag_state_types(
        &self,
        rid: RegionId,
        nid: NodeId,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[ValueId],
    ) -> Result<(), ZirError> {
        if is_guarded_par_node(kind) && ins.first().is_some_and(|&p| self.state[p.index()]) {
            return Err(port_err(rid, nid, ins[0], MSG_GAMMA_PRED));
        }
        if let NodeKind::ParFork {
            join_mode: JoinMode::SpeculativeSelect,
            branches,
            ..
        } = kind
            && let Some(&cond_br) = self.m.par_fork_branches(branches).and_then(|b| b.first())
            && let Some(&cond_res) = self.m.regions.as_slice()[cond_br.index()].results.first()
            && self.state[cond_res.index()]
        {
            return Err(port_err(rid, nid, cond_res, MSG_BAD_OUT));
        }
        if let NodeKind::ParFork {
            join_mode: JoinMode::CancelOnFalse | JoinMode::CancelOnTrue,
            branches,
            ..
        } = kind
        {
            for &br in self.m.par_fork_branches(branches).unwrap_or(&[]) {
                if let Some(&bres) = self.m.regions.as_slice()[br.index()].results.first()
                    && self.state[bres.index()]
                {
                    return Err(port_err(rid, nid, bres, MSG_BAD_OUT));
                }
            }
        }
        try_for_each_par_or_dag_directed_edge(self.m, kind, ins, outs, |src, dst, is_out| {
            self.check_fn_state_transfer(rid, nid, src, dst)?;
            if self.is_pair_state_err(src, dst) {
                let (bad, msg) = if is_out {
                    let v = if self.is_bad_concrete_val(dst) {
                        dst
                    } else {
                        src
                    };
                    (v, MSG_BAD_OUT)
                } else {
                    (src, MSG_BAD_IN)
                };
                return Err(port_err(rid, nid, bad, msg));
            }
            Ok(())
        })
    }
}

fn check_guard_poly_viol(
    c: LinCtx<'_>,
    kind: NodeKind,
    ins: &[ValueId],
    poly_viols: &mut [Option<PortViolation>],
) {
    if is_guarded_par_node(kind)
        && let Some(&guard) = ins.first()
        && c.val_poly[guard.index()] != u32::MAX
    {
        c.record_poly_viol(poly_viols, guard, MSG_GAMMA_PRED);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks ParFork linear port-token uses across SpeculativeSelect/All/Cancel modes"
)]
pub(super) fn check_par_fork_lin(
    c: LinCtx<'_>,
    sums: &mut [RegionStateSummary],
    kind: NodeKind,
    join_mode: JoinMode,
    branches: crate::IdSpan,
    ins: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    check_guard_poly_viol(c, kind, ins, poly_viols);
    let fwd = par_node_fwd_inputs(kind, ins);
    let brs = c.m.par_fork_branches(branches).unwrap_or(&[]);
    if matches!(join_mode, JoinMode::SpeculativeSelect) {
        return check_spec_select_lin(c, sums, brs, fwd, acc, poly_viols);
    }
    let is_bool_reduce = matches!(join_mode, JoinMode::CancelOnFalse | JoinMode::CancelOnTrue);
    for &br in brs {
        if is_bool_reduce
            && let Some(&bres) = c.m.regions.as_slice()[br.index()].results.first()
            && c.val_poly[bres.index()] != u32::MAX
        {
            c.record_poly_viol(poly_viols, bres, MSG_BAD_OUT);
        }
        let sub = std::mem::take(&mut sums[br.index()]);
        let uf = child_used_owned(c, sub.fixed, true, fwd, 0)?;
        let up = child_used_poly_owned(c, sub.poly, true, fwd, 0, poly_viols);
        c.consume_all(&mut acc.consumed_fixed, uf, MSG_FORK)?;
        c.consume_poly_all(&mut acc.consumed_poly, up, poly_viols, MSG_FORK);
    }
    Ok(())
}

fn check_spec_select_lin(
    c: LinCtx<'_>,
    sums: &mut [RegionStateSummary],
    brs: &[RegionId],
    fwd: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    let Some((&cond_br, arms)) = brs.split_first() else {
        return Ok(());
    };
    if let Some(&cond_res) = c.m.regions.as_slice()[cond_br.index()].results.first()
        && c.val_poly[cond_res.index()] != u32::MAX
    {
        c.record_poly_viol(poly_viols, cond_res, MSG_BAD_OUT);
    }
    let csub = std::mem::take(&mut sums[cond_br.index()]);
    let cf = child_used_owned(c, csub.fixed, true, fwd, 0)?;
    let cp = child_used_poly_owned(c, csub.poly, true, fwd, 0, poly_viols);
    c.consume_all(&mut acc.consumed_fixed, cf, MSG_FORK)?;
    c.consume_poly_all(&mut acc.consumed_poly, cp, poly_viols, MSG_FORK);
    let mut af = FastHashSet::default();
    let mut ap = FastHashSet::default();
    for &arm in arms {
        let sub = std::mem::take(&mut sums[arm.index()]);
        union_sets(&mut af, child_used_owned(c, sub.fixed, true, fwd, 0)?);
        union_sets(
            &mut ap,
            child_used_poly_owned(c, sub.poly, true, fwd, 0, poly_viols),
        );
    }
    c.consume_all(&mut acc.consumed_fixed, af, MSG_FORK)?;
    c.consume_poly_all(&mut acc.consumed_poly, ap, poly_viols, MSG_FORK);
    Ok(())
}

pub(super) fn check_dag_schedule_lin(
    c: LinCtx<'_>,
    sums: &mut [RegionStateSummary],
    kind: NodeKind,
    schedule_idx: u32,
    ins: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    check_guard_poly_viol(c, kind, ins, poly_viols);
    let Some(plan) = c.m.dag_schedule_plan(schedule_idx) else {
        return Ok(());
    };
    let outer = par_node_fwd_inputs(kind, ins);
    let mut inter_fixed = FastHashSet::default();
    let mut inter_poly = FastHashSet::default();
    for meta in &plan.chunks {
        let sub = std::mem::take(&mut sums[meta.region.index()]);
        let used_f = collect_dag_chunk_fixed(c, plan, meta, sub.fixed, outer, &mut inter_fixed)?;
        c.consume_all(&mut acc.consumed_fixed, used_f, MSG_FORK)?;
        let used_p =
            collect_dag_chunk_poly(c, plan, meta, sub.poly, outer, &mut inter_poly, poly_viols);
        c.consume_poly_all(&mut acc.consumed_poly, used_p, poly_viols, MSG_FORK);
    }
    for &(chunk, ridx) in &plan.output_sources {
        if let Some(pv) = dag_chunk_result_val(c.m, plan, chunk, ridx) {
            if c.state[pv.index()] {
                c.consume(
                    &mut inter_fixed,
                    LinearToken::Val(canon_val(c.m, pv)),
                    pv,
                    MSG_RET_USED,
                )?;
            } else if c.val_poly[pv.index()] != u32::MAX {
                c.consume_poly(&mut inter_poly, poly_viols, pv, MSG_RET_USED);
            }
        }
    }
    Ok(())
}

fn collect_dag_chunk_fixed(
    c: LinCtx<'_>,
    plan: &DagSchedulePlan,
    meta: &DagChunkMeta,
    sub: TokenSummary,
    outer: &[ValueId],
    inter_fixed: &mut FastHashSet<LinearToken>,
) -> Result<FastHashSet<LinearToken>, ZirError> {
    let mut used = sub.consumed_outer;
    c.consume_all(&mut used, sub.returned_outer, MSG_ALIAS_CHILD)?;
    for &pidx in sub
        .consumed_param_indices
        .iter()
        .chain(&sub.returned_param_indices)
    {
        match meta.input_sources.get(pidx).copied() {
            Some(DagInputSource::OuterInput(slot)) => {
                if let Some(&fv) = outer.get(slot as usize) {
                    c.consume(
                        &mut used,
                        LinearToken::Val(canon_val(c.m, fv)),
                        fv,
                        MSG_ALIAS_CHILD,
                    )?;
                }
            }
            Some(DagInputSource::ChunkOutput { chunk, result_idx }) => {
                if let Some(pv) = dag_chunk_result_val(c.m, plan, chunk, result_idx) {
                    c.consume(
                        inter_fixed,
                        LinearToken::Val(canon_val(c.m, pv)),
                        pv,
                        MSG_FORK,
                    )?;
                }
            }
            None => {}
        }
    }
    Ok(used)
}

fn collect_dag_chunk_poly(
    c: LinCtx<'_>,
    plan: &DagSchedulePlan,
    meta: &DagChunkMeta,
    sub: TokenSummary,
    outer: &[ValueId],
    inter_poly: &mut FastHashSet<LinearToken>,
    poly_viols: &mut [Option<PortViolation>],
) -> FastHashSet<LinearToken> {
    let mut used = sub.consumed_outer;
    c.consume_poly_all(&mut used, sub.returned_outer, poly_viols, MSG_ALIAS_CHILD);
    for &pidx in sub
        .consumed_param_indices
        .iter()
        .chain(&sub.returned_param_indices)
    {
        match meta.input_sources.get(pidx).copied() {
            Some(DagInputSource::OuterInput(slot)) => {
                if let Some(&fv) = outer.get(slot as usize) {
                    c.consume_poly(&mut used, poly_viols, fv, MSG_ALIAS_CHILD);
                }
            }
            Some(DagInputSource::ChunkOutput { chunk, result_idx }) => {
                if let Some(pv) = dag_chunk_result_val(c.m, plan, chunk, result_idx) {
                    c.consume_poly(inter_poly, poly_viols, pv, MSG_FORK);
                }
            }
            None => {}
        }
    }
    used
}
