//! Per-region fixed-state and polymorphic single-consumption linearity checks
//! for [`super::validate_port_linearity`].

use zed_ds::Id;
use zed_hash::FastHashSet;

use super::state_graph::{CallableIndex, canon_val};
use super::summary::{CallableSummary, PortViolation};
use super::{
    LinCtx, LinearToken, MSG_ALIAS_CHILD, MSG_BAD_IN, MSG_BAD_OUT, MSG_ELSE_BOTH, MSG_FORK,
    MSG_GAMMA_PRED, MSG_LAM_CAP, MSG_LAM_OUTER, MSG_PRIM_PACK, MSG_RET_DUP, MSG_RET_USED,
    MSG_ROOT_DUP, MSG_ROOT_MULTI, MSG_THETA_DUP, MSG_THETA_OUTER, RegionStateSummary, TokenSummary,
    build_token_summary, is_root_unit_const, union_sets,
};
use crate::error::ZirError;
use crate::ir::{ApplyTarget, IdSpan, NodeId, NodeKind, RegionId, ValueId, ZirModule};

#[derive(Default)]
pub(super) struct RegionAccum {
    pub(super) consumed_fixed: FastHashSet<LinearToken>,
    pub(super) returned_fixed: FastHashSet<LinearToken>,
    pub(super) consumed_poly: FastHashSet<LinearToken>,
    pub(super) returned_poly: FastHashSet<LinearToken>,
}

#[expect(
    clippy::too_many_arguments,
    reason = "summarizes fixed and polymorphic token linearity with callable root-mint summaries"
)]
pub(super) fn summarize_region(
    module: &ZirModule,
    idx: &CallableIndex,
    callable_sums: &[CallableSummary<'_>],
    rid: RegionId,
    state: &[bool],
    val_poly: &[u32],
    summaries: &mut [RegionStateSummary],
    poly_viols: &mut [Option<PortViolation>],
) -> Result<RegionStateSummary, ZirError> {
    let region = &module.regions.as_slice()[rid.index()];
    let mut acc = RegionAccum::default();
    let first_nid = region.nodes.first().copied().unwrap_or(NodeId(0));
    let mut c = LinCtx {
        m: module,
        idx,
        summaries: callable_sums,
        state,
        val_poly,
        rid,
        nid: first_nid,
    };
    for &nid in &region.nodes {
        c.nid = nid;
        check_node_linearity(c, summaries, &mut acc, poly_viols)?;
    }
    c.nid = first_nid;
    check_exit_values(c, &region.results, &mut acc, poly_viols)?;
    let fixed = build_token_summary(
        module,
        rid,
        &region.params,
        acc.consumed_fixed,
        acc.returned_fixed,
    );
    let poly = build_token_summary(
        module,
        rid,
        &region.params,
        acc.consumed_poly,
        acc.returned_poly,
    );
    Ok(RegionStateSummary { fixed, poly })
}

pub(super) fn child_used_owned(
    c: LinCtx<'_>,
    s: TokenSummary,
    include_ret: bool,
    fwd: &[ValueId],
    off: usize,
) -> Result<FastHashSet<LinearToken>, ZirError> {
    let mut used = s.consumed_outer;
    if include_ret {
        c.consume_all(&mut used, s.returned_outer, MSG_ALIAS_CHILD)?;
    }
    let extra = if include_ret {
        s.returned_param_indices.as_slice()
    } else {
        &[]
    };
    for &pidx in s.consumed_param_indices.iter().chain(extra) {
        if let Some(&fv) = pidx.checked_sub(off).and_then(|k| fwd.get(k)) {
            c.consume(
                &mut used,
                LinearToken::Val(canon_val(c.m, fv)),
                fv,
                MSG_ALIAS_CHILD,
            )?;
        }
    }
    Ok(used)
}

pub(super) fn child_used_poly_owned(
    c: LinCtx<'_>,
    s: TokenSummary,
    include_ret: bool,
    fwd: &[ValueId],
    off: usize,
    poly_viols: &mut [Option<PortViolation>],
) -> FastHashSet<LinearToken> {
    let mut used = s.consumed_outer;
    if include_ret {
        c.consume_poly_all(&mut used, s.returned_outer, poly_viols, MSG_ALIAS_CHILD);
    }
    let extra = if include_ret {
        s.returned_param_indices.as_slice()
    } else {
        &[]
    };
    for &pidx in s.consumed_param_indices.iter().chain(extra) {
        if let Some(&fv) = pidx.checked_sub(off).and_then(|k| fwd.get(k)) {
            c.consume_poly(&mut used, poly_viols, fv, MSG_ALIAS_CHILD);
        }
    }
    used
}

fn check_exit_values(
    c: LinCtx<'_>,
    vals: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    let mut seen_fixed = FastHashSet::default();
    let mut seen_poly = FastHashSet::default();
    for &raw_v in vals {
        let tok = LinearToken::Val(canon_val(c.m, raw_v));
        if acc.consumed_fixed.contains(&tok) {
            return Err(c.err(raw_v, MSG_RET_USED));
        }
        if c.state[raw_v.index()] {
            c.consume(&mut seen_fixed, tok, raw_v, MSG_RET_DUP)?;
        } else if c.val_poly[raw_v.index()] != u32::MAX {
            if acc.consumed_poly.contains(&tok) {
                c.record_poly_viol(poly_viols, raw_v, MSG_RET_USED);
            }
            if !seen_poly.insert(tok) {
                c.record_poly_viol(poly_viols, raw_v, MSG_RET_DUP);
            }
        }
    }
    acc.returned_fixed.extend(seen_fixed);
    acc.returned_poly.extend(seen_poly);
    Ok(())
}

fn check_node_linearity(
    c: LinCtx<'_>,
    sums: &mut [RegionStateSummary],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    let (m, state, nid) = (c.m, c.state, c.nid);
    let ins = m.node_inputs(nid).unwrap_or(&[]);
    match m.nodes.as_slice()[nid.index()].kind {
        NodeKind::PortCall { port, .. } => {
            let (tok, msg) = if state[ins[0].index()] {
                (LinearToken::Val(canon_val(m, ins[0])), MSG_FORK)
            } else {
                (LinearToken::RootPort(port), MSG_ROOT_DUP)
            };
            c.consume(&mut acc.consumed_fixed, tok, ins[0], msg)?;
            check_no_prim_state(c, &ins[1..], poly_viols)?;
        }
        NodeKind::Apply { target } => check_apply_lin(c, target, ins, acc, poly_viols)?,
        NodeKind::Gamma { branches } => check_gamma_lin(c, sums, branches, ins, acc, poly_viols)?,
        NodeKind::ParBool { branches, .. } => {
            check_par_bool_lin(c, sums, branches, ins, acc, poly_viols)?
        }
        kind @ NodeKind::ParFork {
            join_mode,
            branches,
            ..
        } => super::par_fork::check_par_fork_lin(
            c, sums, kind, join_mode, branches, ins, acc, poly_viols,
        )?,
        kind @ NodeKind::DagSchedule { schedule_idx, .. } => {
            super::par_fork::check_dag_schedule_lin(
                c,
                sums,
                kind,
                schedule_idx,
                ins,
                acc,
                poly_viols,
            )?
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => check_else_lin(c, sums, body, arms, default_arm, ins, acc, poly_viols)?,
        NodeKind::Theta { body } => check_theta_lin(c, sums, body, ins, acc, poly_viols)?,
        NodeKind::Lambda {
            body, param_count, ..
        } => check_lambda_lin(c, sums, body, param_count, ins, poly_viols)?,
        NodeKind::Prim(_) => check_no_prim_state(c, ins, poly_viols)?,
        NodeKind::Return => check_exit_values(c, ins, acc, poly_viols)?,
        NodeKind::Const(_) | NodeKind::LoadParam { .. } => {}
    }
    Ok(())
}

fn check_apply_lin(
    c: LinCtx<'_>,
    target: ApplyTarget,
    ins: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    let (m, state) = (c.m, c.state);
    let args = if matches!(target, ApplyTarget::Indirect) {
        ins.get(1..).unwrap_or(&[])
    } else {
        ins
    };
    for &v in args {
        if state[v.index()] {
            c.consume(
                &mut acc.consumed_fixed,
                LinearToken::Val(canon_val(m, v)),
                v,
                MSG_FORK,
            )?;
        } else if c.val_poly[v.index()] != u32::MAX {
            c.consume_poly(&mut acc.consumed_poly, poly_viols, v, MSG_FORK);
        }
    }
    if let Some(callee_cid) = c.idx.resolve_apply_callable(m, target, ins) {
        let err_v = ins.first().copied().unwrap_or(ValueId(u32::MAX));
        let minted = &c.summaries[callee_cid].root_minted_ports;
        if minted.len() > 1 {
            return Err(c.err(err_v, MSG_ROOT_MULTI));
        }
        for &port in minted {
            c.consume(
                &mut acc.consumed_fixed,
                LinearToken::RootPort(port),
                err_v,
                MSG_ROOT_DUP,
            )?;
        }
    }
    Ok(())
}

fn check_par_bool_lin(
    c: LinCtx<'_>,
    sums: &mut [RegionStateSummary],
    branches: IdSpan,
    ins: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    for &br in c.m.gamma_branches(branches).unwrap_or(&[]) {
        let sub = std::mem::take(&mut sums[br.index()]);
        let uf = child_used_owned(c, sub.fixed, true, ins, 0)?;
        let up = child_used_poly_owned(c, sub.poly, true, ins, 0, poly_viols);
        c.consume_all(&mut acc.consumed_fixed, uf, MSG_FORK)?;
        c.consume_poly_all(&mut acc.consumed_poly, up, poly_viols, MSG_FORK);
    }
    Ok(())
}

fn check_no_prim_state(
    c: LinCtx<'_>,
    vals: &[ValueId],
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    for &v in vals {
        if c.state[v.index()] {
            return Err(c.err(v, MSG_PRIM_PACK));
        }
        if c.val_poly[v.index()] != u32::MAX {
            c.record_poly_viol(poly_viols, v, MSG_PRIM_PACK);
        }
    }
    Ok(())
}

fn check_gamma_lin(
    c: LinCtx<'_>,
    sums: &mut [RegionStateSummary],
    branches: IdSpan,
    ins: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    if let Some(&pred) = ins.first()
        && c.val_poly[pred.index()] != u32::MAX
    {
        c.record_poly_viol(poly_viols, pred, MSG_GAMMA_PRED);
    }
    let mut union_fixed = FastHashSet::default();
    let mut union_poly = FastHashSet::default();
    for &br in c.m.gamma_branches(branches).unwrap_or(&[]) {
        let sub = std::mem::take(&mut sums[br.index()]);
        union_sets(
            &mut union_fixed,
            child_used_owned(c, sub.fixed, true, &ins[1..], 0)?,
        );
        union_sets(
            &mut union_poly,
            child_used_poly_owned(c, sub.poly, true, &ins[1..], 0, poly_viols),
        );
    }
    c.consume_all(&mut acc.consumed_fixed, union_fixed, MSG_FORK)?;
    c.consume_poly_all(&mut acc.consumed_poly, union_poly, poly_viols, MSG_FORK);
    Ok(())
}

fn check_theta_lin(
    c: LinCtx<'_>,
    sums: &mut [RegionStateSummary],
    body: RegionId,
    ins: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    let sub = std::mem::take(&mut sums[body.index()]);
    if let Some(&tok) = sub
        .fixed
        .consumed_outer
        .iter()
        .chain(&sub.fixed.returned_outer)
        .next()
    {
        return Err(c.err(tok.error_val(), MSG_THETA_OUTER));
    }
    for &tok in sub
        .poly
        .consumed_outer
        .iter()
        .chain(&sub.poly.returned_outer)
    {
        if let LinearToken::Val(v) = tok {
            c.record_poly_viol(poly_viols, v, MSG_THETA_OUTER);
        }
    }
    if let Some(&cond) = c.m.regions.as_slice()[body.index()].results.first()
        && c.val_poly[cond.index()] != u32::MAX
    {
        c.record_poly_viol(poly_viols, cond, MSG_BAD_OUT);
    }
    let breg = &c.m.regions.as_slice()[body.index()];
    for &pidx in sub
        .fixed
        .consumed_param_indices
        .iter()
        .chain(&sub.fixed.returned_param_indices)
    {
        if let Some(&fv) = ins.get(pidx)
            && is_root_unit_const(c.m, fv)
        {
            return Err(c.err(fv, MSG_BAD_IN));
        }
    }
    for &pidx in sub
        .poly
        .consumed_param_indices
        .iter()
        .chain(&sub.poly.returned_param_indices)
    {
        if let Some(&fv) = ins.get(pidx)
            && is_root_unit_const(c.m, fv)
            && let Some(&pv) = breg.params.get(pidx)
        {
            c.record_poly_viol(poly_viols, pv, MSG_BAD_IN);
        }
    }
    c.consume_all(
        &mut acc.consumed_fixed,
        child_used_owned(c, sub.fixed, true, ins, 0)?,
        MSG_THETA_DUP,
    )?;
    let poly_used = child_used_poly_owned(c, sub.poly, true, ins, 0, poly_viols);
    c.consume_poly_all(&mut acc.consumed_poly, poly_used, poly_viols, MSG_THETA_DUP);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks ElseHandle body vs handler arms linearity with owned child summaries"
)]
fn check_else_lin(
    c: LinCtx<'_>,
    sums: &mut [RegionStateSummary],
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    fwd: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    let mut bsub = std::mem::take(&mut sums[body.index()]);
    let b_ret_fixed = std::mem::take(&mut bsub.fixed.returned_outer);
    let b_ret_f_params = std::mem::take(&mut bsub.fixed.returned_param_indices);
    let b_ret_poly = std::mem::take(&mut bsub.poly.returned_outer);
    let b_ret_p_params = std::mem::take(&mut bsub.poly.returned_param_indices);
    let mut body_c = child_used_owned(c, bsub.fixed, false, fwd, 0)?;
    let mut p_body_c = child_used_poly_owned(c, bsub.poly, false, fwd, 0, poly_viols);
    let mut arms_m = FastHashSet::default();
    let mut p_arms_m = FastHashSet::default();
    for hr in
        c.m.else_arms(arms)
            .unwrap_or(&[])
            .iter()
            .map(|a| a.handler)
            .chain(default_arm)
    {
        let hsub = std::mem::take(&mut sums[hr.index()]);
        union_sets(&mut arms_m, child_used_owned(c, hsub.fixed, true, fwd, 1)?);
        union_sets(
            &mut p_arms_m,
            child_used_poly_owned(c, hsub.poly, true, fwd, 1, poly_viols),
        );
    }
    if let Some(&tok) = arms_m.iter().find(|t| body_c.contains(t)) {
        return Err(c.err(tok.error_val(), MSG_ELSE_BOTH));
    }
    for &tok in p_arms_m.iter().filter(|t| p_body_c.contains(t)) {
        if let LinearToken::Val(v) = tok {
            c.record_poly_viol(poly_viols, v, MSG_ELSE_BOTH);
        }
    }
    c.consume_all(&mut body_c, b_ret_fixed, MSG_ALIAS_CHILD)?;
    for &pidx in &b_ret_f_params {
        if let Some(&fv) = fwd.get(pidx) {
            c.consume(
                &mut body_c,
                LinearToken::Val(canon_val(c.m, fv)),
                fv,
                MSG_ALIAS_CHILD,
            )?;
        }
    }
    union_sets(&mut body_c, arms_m);
    c.consume_poly_all(&mut p_body_c, b_ret_poly, poly_viols, MSG_ALIAS_CHILD);
    for &pidx in &b_ret_p_params {
        if let Some(&fv) = fwd.get(pidx) {
            c.consume_poly(&mut p_body_c, poly_viols, fv, MSG_ALIAS_CHILD);
        }
    }
    union_sets(&mut p_body_c, p_arms_m);
    c.consume_all(&mut acc.consumed_fixed, body_c, MSG_FORK)?;
    c.consume_poly_all(&mut acc.consumed_poly, p_body_c, poly_viols, MSG_FORK);
    Ok(())
}

fn check_lambda_lin(
    c: LinCtx<'_>,
    sums: &[RegionStateSummary],
    body: RegionId,
    param_count: u32,
    ins: &[ValueId],
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    for &cap in ins {
        if c.state[cap.index()] {
            return Err(c.err(cap, MSG_LAM_CAP));
        }
        if c.val_poly[cap.index()] != u32::MAX {
            c.record_poly_viol(poly_viols, cap, MSG_LAM_CAP);
        }
    }
    let cap_off = param_count as usize;
    let creg = &c.m.regions.as_slice()[body.index()];
    let sub = &sums[body.index()];
    let bad_cap = creg
        .params
        .get(cap_off..)
        .unwrap_or(&[])
        .iter()
        .copied()
        .find(|&pv| c.state[pv.index()]);
    if let Some(pv) = bad_cap {
        return Err(c.err(pv, MSG_LAM_CAP));
    }
    if let Some(&tok) = sub
        .fixed
        .consumed_outer
        .iter()
        .chain(&sub.fixed.returned_outer)
        .next()
    {
        return Err(c.err(tok.error_val(), MSG_LAM_OUTER));
    }
    Ok(())
}
