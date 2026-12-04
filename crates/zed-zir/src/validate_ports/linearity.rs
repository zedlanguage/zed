//! Per-region fixed-state and polymorphic single-consumption linearity checks
//! for [`super::validate_port_linearity`].

use zed_ds::Id;
use zed_hash::FastHashSet;

use super::state_graph::canon_val;
use super::summary::PortViolation;
use super::{
    LinCtx, LinearToken, MSG_ALIAS_CHILD, MSG_BAD_IN, MSG_BAD_OUT, MSG_ELSE_BOTH, MSG_FORK,
    MSG_LAM_CAP, MSG_LAM_OUTER, MSG_PRIM_PACK, MSG_RET_DUP, MSG_RET_USED, MSG_ROOT_DUP,
    MSG_THETA_DUP, MSG_THETA_OUTER, RegionStateSummary, TokenSummary, build_token_summary,
    is_root_unit_const, merge_child_outer_refs, record_outer_refs,
};
use crate::error::ZirError;
use crate::ir::{ApplyTarget, IdSpan, NodeId, NodeKind, RegionId, ValueId, ZirModule};

#[derive(Default)]
struct RegionAccum {
    consumed_fixed: FastHashSet<LinearToken>,
    returned_fixed: FastHashSet<LinearToken>,
    consumed_poly: FastHashSet<LinearToken>,
    returned_poly: FastHashSet<LinearToken>,
    outer_refs: FastHashSet<ValueId>,
}

pub(super) fn summarize_region(
    module: &ZirModule,
    rid: RegionId,
    state: &[bool],
    val_poly: &[u32],
    summaries: &[RegionStateSummary],
    poly_viols: &mut [Option<PortViolation>],
) -> Result<RegionStateSummary, ZirError> {
    let region = &module.regions.as_slice()[rid.index()];
    let mut acc = RegionAccum::default();
    let first_nid = region.nodes.first().copied().unwrap_or(NodeId(0));
    let mut c = LinCtx {
        m: module,
        state,
        val_poly,
        sums: summaries,
        rid,
        nid: first_nid,
    };
    for &nid in &region.nodes {
        c.nid = nid;
        check_node_linearity(c, &mut acc, poly_viols)?;
    }
    c.nid = first_nid;
    check_exit_values(c, &region.results, &mut acc, poly_viols)?;
    record_outer_refs(module, rid, &region.results, &mut acc.outer_refs);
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
    Ok(RegionStateSummary {
        fixed,
        poly,
        outer_refs: acc.outer_refs,
    })
}

fn consume_poly_all(
    c: LinCtx<'_>,
    consumed: &mut FastHashSet<LinearToken>,
    toks: FastHashSet<LinearToken>,
    poly_viols: &mut [Option<PortViolation>],
    reason: &'static str,
) {
    for tok in toks {
        if !consumed.insert(tok)
            && let LinearToken::Val(v) = tok
        {
            c.record_poly_viol(poly_viols, v, reason);
        }
    }
}

fn child_used(
    c: LinCtx<'_>,
    s: &TokenSummary,
    include_ret: bool,
    fwd: &[ValueId],
    off: usize,
) -> Result<FastHashSet<LinearToken>, ZirError> {
    let mut used: FastHashSet<LinearToken> = s.consumed_outer.iter().copied().collect();
    if include_ret {
        for &tok in &s.returned_outer {
            c.consume(&mut used, tok, tok.error_val(), MSG_ALIAS_CHILD)?;
        }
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

fn child_used_poly(
    c: LinCtx<'_>,
    s: &TokenSummary,
    include_ret: bool,
    fwd: &[ValueId],
    off: usize,
    poly_viols: &mut [Option<PortViolation>],
) -> FastHashSet<LinearToken> {
    let mut used: FastHashSet<LinearToken> = s.consumed_outer.iter().copied().collect();
    if include_ret {
        for &tok in &s.returned_outer {
            if !used.insert(tok)
                && let LinearToken::Val(v) = tok
            {
                c.record_poly_viol(poly_viols, v, MSG_ALIAS_CHILD);
            }
        }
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
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    let (m, state, nid) = (c.m, c.state, c.nid);
    let ins = m.node_inputs(nid).unwrap_or(&[]);
    record_outer_refs(m, c.rid, ins, &mut acc.outer_refs);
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
        NodeKind::Apply { target } => {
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
        }
        NodeKind::Gamma { branches } => check_gamma_lin(c, branches, ins, acc, poly_viols)?,
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => check_else_lin(c, body, arms, default_arm, ins, acc, poly_viols)?,
        NodeKind::Theta { body } => check_theta_lin(c, body, ins, acc, poly_viols)?,
        NodeKind::Lambda {
            body, param_count, ..
        } => check_lambda_lin(c, body, param_count, ins, acc, poly_viols)?,
        NodeKind::Prim(_) => check_no_prim_state(c, ins, poly_viols)?,
        NodeKind::Return => check_exit_values(c, ins, acc, poly_viols)?,
        NodeKind::Const(_) | NodeKind::LoadParam { .. } => {}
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
    branches: IdSpan,
    ins: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    if let Some(&pred) = ins.first()
        && c.val_poly[pred.index()] != u32::MAX
    {
        c.record_poly_viol(poly_viols, pred, MSG_BAD_IN);
    }
    let mut union_fixed = FastHashSet::default();
    let mut union_poly = FastHashSet::default();
    for &br in c.m.gamma_branches(branches).unwrap_or(&[]) {
        merge_child_outer_refs(c, br, &mut acc.outer_refs);
        let sub = &c.sums[br.index()];
        union_fixed.extend(child_used(c, &sub.fixed, true, &ins[1..], 0)?);
        union_poly.extend(child_used_poly(
            c,
            &sub.poly,
            true,
            &ins[1..],
            0,
            poly_viols,
        ));
    }
    c.consume_all(&mut acc.consumed_fixed, union_fixed, MSG_FORK)?;
    consume_poly_all(c, &mut acc.consumed_poly, union_poly, poly_viols, MSG_FORK);
    Ok(())
}

fn check_theta_lin(
    c: LinCtx<'_>,
    body: RegionId,
    ins: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    merge_child_outer_refs(c, body, &mut acc.outer_refs);
    let sub = &c.sums[body.index()];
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
        child_used(c, &sub.fixed, true, ins, 0)?,
        MSG_THETA_DUP,
    )?;
    let poly_used = child_used_poly(c, &sub.poly, true, ins, 0, poly_viols);
    consume_poly_all(
        c,
        &mut acc.consumed_poly,
        poly_used,
        poly_viols,
        MSG_THETA_DUP,
    );
    Ok(())
}

fn check_else_lin(
    c: LinCtx<'_>,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    fwd: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    merge_child_outer_refs(c, body, &mut acc.outer_refs);
    let bsub = &c.sums[body.index()];
    let body_c = child_used(c, &bsub.fixed, false, fwd, 0)?;
    let mut all_m = child_used(c, &bsub.fixed, true, fwd, 0)?;
    let mut arms_m = FastHashSet::default();
    let p_body_c = child_used_poly(c, &bsub.poly, false, fwd, 0, poly_viols);
    let mut p_all_m = child_used_poly(c, &bsub.poly, true, fwd, 0, poly_viols);
    let mut p_arms_m = FastHashSet::default();
    for hr in
        c.m.else_arms(arms)
            .unwrap_or(&[])
            .iter()
            .map(|a| a.handler)
            .chain(default_arm)
    {
        merge_child_outer_refs(c, hr, &mut acc.outer_refs);
        let hsub = &c.sums[hr.index()];
        let hr_m = child_used(c, &hsub.fixed, true, fwd, 1)?;
        arms_m.extend(hr_m.iter().copied());
        all_m.extend(hr_m);
        let phr_m = child_used_poly(c, &hsub.poly, true, fwd, 1, poly_viols);
        p_arms_m.extend(phr_m.iter().copied());
        p_all_m.extend(phr_m);
    }
    if let Some(&tok) = arms_m.iter().find(|t| body_c.contains(t)) {
        return Err(c.err(tok.error_val(), MSG_ELSE_BOTH));
    }
    for tok in p_arms_m.into_iter().filter(|t| p_body_c.contains(t)) {
        if let LinearToken::Val(v) = tok {
            c.record_poly_viol(poly_viols, v, MSG_ELSE_BOTH);
        }
    }
    c.consume_all(&mut acc.consumed_fixed, all_m, MSG_FORK)?;
    consume_poly_all(c, &mut acc.consumed_poly, p_all_m, poly_viols, MSG_FORK);
    Ok(())
}

fn check_lambda_lin(
    c: LinCtx<'_>,
    body: RegionId,
    param_count: u32,
    ins: &[ValueId],
    acc: &mut RegionAccum,
    poly_viols: &mut [Option<PortViolation>],
) -> Result<(), ZirError> {
    merge_child_outer_refs(c, body, &mut acc.outer_refs);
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
    let sub = &c.sums[body.index()];
    let bad_cap = creg
        .params
        .get(cap_off..)
        .unwrap_or(&[])
        .iter()
        .copied()
        .find(|&pv| c.state[pv.index()])
        .or_else(|| {
            sub.fixed
                .consumed_param_indices
                .iter()
                .chain(&sub.fixed.returned_param_indices)
                .copied()
                .find(|&pidx| pidx >= cap_off)
                .map(|pidx| creg.params[pidx])
        });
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
    for &ov in &sub.outer_refs {
        if c.state[ov.index()] {
            return Err(c.err(ov, MSG_LAM_OUTER));
        }
        if c.val_poly[ov.index()] != u32::MAX {
            c.record_poly_viol(poly_viols, ov, MSG_LAM_OUTER);
        }
    }
    Ok(())
}
