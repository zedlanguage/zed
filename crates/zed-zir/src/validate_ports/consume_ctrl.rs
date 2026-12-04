//! Control-flow (`Gamma`, `ElseHandle`, `Theta`, `Lambda`) and result-slot
//! linearity checks for [`super::consume::validate_must_consume`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;

use super::consume::{ConsumeViolation, ConsumeViolationKind, ReadCtx};
use super::consume_graph::{
    check_exposed_outputs, check_slot_agreement, check_val_slice_agreement,
};
use super::state_graph::canon_val;
use crate::ir::{IdSpan, NodeId, NodeKind, RegionId, ValueId};

#[derive(Clone, Copy)]
pub(super) struct Site {
    pub(super) rid: RegionId,
    pub(super) nid: NodeId,
}

fn mark_once(
    ctx: &ReadCtx<'_>,
    site: Site,
    tok: ValueId,
    set: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    if !set.insert(tok)
        && let Some(spec_idx) = ctx.spec_of(tok)
    {
        ctx.record(
            violations,
            spec_idx,
            ConsumeViolationKind::DoubleConsumed,
            site.rid,
            site.nid,
            tok,
        );
    }
}

/// Checks slot-by-slot agreement between a region's `reg.results` and any
/// `NodeKind::Return` nodes inside `rid`, returning the region's merged
/// result-slot spec vector (`Some(spec_idx)` vs `None` per slot).
pub(super) fn collect_and_check_region_slots(
    ctx: &ReadCtx<'_>,
    rid: RegionId,
    violations: &mut Vec<ConsumeViolation>,
) -> Vec<Option<usize>> {
    let reg = &ctx.m.regions.as_slice()[rid.index()];
    let mut base_vals: Option<&[ValueId]> =
        (!reg.results.is_empty()).then_some(reg.results.as_slice());
    let mut merged: Vec<Option<usize>> = reg.results.iter().map(|&v| ctx.spec_of(v)).collect();
    for &nid in &reg.nodes {
        if !matches!(ctx.m.nodes.as_slice()[nid.index()].kind, NodeKind::Return) {
            continue;
        }
        let ins = ctx.m.node_inputs(nid).unwrap_or(&[]);
        if merged.len() < ins.len() {
            merged.resize(ins.len(), None);
        }
        for (j, &rv) in ins.iter().enumerate() {
            if merged[j].is_none() {
                merged[j] = ctx.spec_of(rv);
            }
        }
        if let Some(b_vals) = base_vals {
            check_val_slice_agreement(ctx, Site { rid, nid }, b_vals, ins, violations);
        } else {
            base_vals = Some(ins);
        }
    }
    merged
}

pub(super) fn check_gamma(
    ctx: &ReadCtx<'_>,
    rid: RegionId,
    nid: NodeId,
    branches: IdSpan,
    fwd: &[ValueId],
    consumed: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let site = Site { rid, nid };
    let brs = ctx.m.gamma_branches(branches).unwrap_or(&[]);
    let mut br_consumed: Vec<FastHashSet<ValueId>> = Vec::with_capacity(brs.len());
    let mut br_returned: Vec<FastHashSet<ValueId>> = Vec::with_capacity(brs.len());
    let mut union_consumed = FastHashSet::default();
    let mut union_returned = FastHashSet::default();
    for &br in brs {
        let (cset, rset) = child_consumed_and_returned(ctx, site, br, fwd, 0, violations);
        union_consumed.extend(cset.iter().copied());
        union_returned.extend(rset.iter().copied());
        br_consumed.push(cset);
        br_returned.push(rset);
    }
    check_branch_set_parity(ctx, site, &union_consumed, &br_consumed, violations);
    check_branch_set_parity(ctx, site, &union_returned, &br_returned, violations);
    if let Some(&first_br) = brs.first() {
        let first_slots = &ctx.summaries[first_br.index()].ret_slot_specs;
        let first_vals = &ctx.m.regions.as_slice()[first_br.index()].results;
        for &br in &brs[1..] {
            let slots = &ctx.summaries[br.index()].ret_slot_specs;
            let vals = &ctx.m.regions.as_slice()[br.index()].results;
            check_slot_agreement(ctx, site, first_slots, slots, first_vals, vals, violations);
        }
        let outs = ctx.m.node_outputs(nid).unwrap_or(&[]);
        let fb = fwd.first().copied().unwrap_or(ValueId(0));
        check_exposed_outputs(ctx, site, first_slots, outs, fb, violations);
    }
    let mut all_moved = union_consumed;
    all_moved.extend(union_returned);
    for tok in all_moved {
        mark_once(ctx, site, tok, consumed, violations);
    }
}

fn check_branch_set_parity(
    ctx: &ReadCtx<'_>,
    site: Site,
    union: &FastHashSet<ValueId>,
    per_branch: &[FastHashSet<ValueId>],
    violations: &mut Vec<ConsumeViolation>,
) {
    for &tok in union {
        if !per_branch.iter().all(|s| s.contains(&tok))
            && let Some(spec_idx) = ctx.spec_of(tok)
        {
            ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::BranchConsumptionMismatch,
                site.rid,
                site.nid,
                tok,
            );
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks ElseHandle body and handler arms against outer consumption state"
)]
pub(super) fn check_else(
    ctx: &ReadCtx<'_>,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    fwd: &[ValueId],
    consumed: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let site = Site { rid, nid };
    let (body_c, body_r) = child_consumed_and_returned(ctx, site, body, fwd, 0, violations);
    let body_slots = &ctx.summaries[body.index()].ret_slot_specs;
    let body_vals = &ctx.m.regions.as_slice()[body.index()].results;
    let mut all_moved = FastHashSet::default();
    all_moved.extend(body_c.iter().copied());
    all_moved.extend(body_r.iter().copied());
    let arm_slice = ctx.m.else_arms(arms).unwrap_or(&[]);
    for hr in arm_slice.iter().map(|a| a.handler).chain(default_arm) {
        let (hr_c, hr_r) = child_consumed_and_returned(ctx, site, hr, fwd, 1, violations);
        check_else_handler(ctx, site, (&body_c, &body_r), (&hr_c, &hr_r), violations);
        let hr_slots = &ctx.summaries[hr.index()].ret_slot_specs;
        let hr_vals = &ctx.m.regions.as_slice()[hr.index()].results;
        check_slot_agreement(
            ctx, site, body_slots, hr_slots, body_vals, hr_vals, violations,
        );
        all_moved.extend(hr_c);
        all_moved.extend(hr_r);
    }
    let outs = ctx.m.node_outputs(nid).unwrap_or(&[]);
    let fb = fwd.first().copied().unwrap_or(ValueId(0));
    check_exposed_outputs(ctx, site, body_slots, outs, fb, violations);
    for tok in all_moved {
        mark_once(ctx, site, tok, consumed, violations);
    }
}

fn check_else_handler(
    ctx: &ReadCtx<'_>,
    site: Site,
    body: (&FastHashSet<ValueId>, &FastHashSet<ValueId>),
    hr: (&FastHashSet<ValueId>, &FastHashSet<ValueId>),
    violations: &mut Vec<ConsumeViolation>,
) {
    let (body_c, body_r) = body;
    let (hr_c, hr_r) = hr;
    for &tok in body_c {
        let Some(spec_idx) = ctx.spec_of(tok) else {
            continue;
        };
        let kind = if hr_c.contains(&tok) || hr_r.contains(&tok) {
            ConsumeViolationKind::DoubleConsumed
        } else {
            ConsumeViolationKind::BranchConsumptionMismatch
        };
        ctx.record(violations, spec_idx, kind, site.rid, site.nid, tok);
    }
    for &tok in hr_c {
        if !body_c.contains(&tok)
            && let Some(spec_idx) = ctx.spec_of(tok)
        {
            ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::BranchConsumptionMismatch,
                site.rid,
                site.nid,
                tok,
            );
        }
    }
    for &tok in hr_r {
        if !body_c.contains(&tok)
            && !body_r.contains(&tok)
            && let Some(spec_idx) = ctx.spec_of(tok)
        {
            ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::BranchConsumptionMismatch,
                site.rid,
                site.nid,
                tok,
            );
        }
    }
    for &tok in body_r {
        if !hr_r.contains(&tok)
            && let Some(spec_idx) = ctx.spec_of(tok)
        {
            ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::BranchConsumptionMismatch,
                site.rid,
                site.nid,
                tok,
            );
        }
    }
}

pub(super) fn check_theta(
    ctx: &ReadCtx<'_>,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    fwd: &[ValueId],
    consumed: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let site = Site { rid, nid };
    let sub = &ctx.summaries[body.index()];
    let breg = &ctx.m.regions.as_slice()[body.index()];
    let outs = ctx.m.node_outputs(nid).unwrap_or(&[]);
    for &tok in sub.consumed_outer.iter().chain(&sub.returned_outer) {
        if let Some(spec_idx) = ctx.spec_of(tok) {
            ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::LeakedInLoop,
                rid,
                nid,
                tok,
            );
        }
    }
    for (i, &fv) in fwd.iter().enumerate() {
        let in_spec = ctx.spec_of(fv);
        let back_val = breg.results.get(1 + i).copied();
        let back_spec = back_val.and_then(|rv| ctx.spec_of(rv));
        if in_spec != back_spec {
            if let Some(spec_idx) = in_spec {
                ctx.record(
                    violations,
                    spec_idx,
                    ConsumeViolationKind::LeakedInLoop,
                    rid,
                    nid,
                    fv,
                );
            }
            if let Some(spec_idx) = back_spec {
                ctx.record(
                    violations,
                    spec_idx,
                    ConsumeViolationKind::LeakedInLoop,
                    rid,
                    nid,
                    back_val.unwrap_or(fv),
                );
            }
        }
        if let Some(spec_idx) = in_spec
            && ((!sub.consumed_params.contains(&i) && !sub.returned_params.contains(&i))
                || (back_spec == Some(spec_idx)
                    && outs.get(i).and_then(|&ov| ctx.spec_of(ov)) != Some(spec_idx)))
        {
            ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::UnconsumedAtExit,
                rid,
                nid,
                fv,
            );
        }
    }
    let (body_c, body_r) = child_consumed_and_returned(ctx, site, body, fwd, 0, violations);
    for tok in body_c.into_iter().chain(body_r) {
        mark_once(ctx, site, tok, consumed, violations);
    }
}

pub(super) fn check_lambda(
    ctx: &ReadCtx<'_>,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
    cap_off: usize,
    ins: &[ValueId],
    violations: &mut Vec<ConsumeViolation>,
) {
    let mut bad = FastHashSet::default();
    for &v in ins {
        if ctx.spec_of(v).is_some() {
            bad.insert(v);
        }
    }
    let creg = &ctx.m.regions.as_slice()[body.index()];
    for &pv in creg.params.get(cap_off..).unwrap_or(&[]) {
        if ctx.spec_of(pv).is_some() {
            bad.insert(pv);
        }
    }
    let sub = &ctx.summaries[body.index()];
    bad.extend(sub.consumed_outer.iter().copied());
    bad.extend(sub.returned_outer.iter().copied());
    for v in bad {
        if let Some(spec_idx) = ctx.spec_of(v) {
            ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::CapturedByLambda,
                rid,
                nid,
                v,
            );
        }
    }
}

fn child_consumed_and_returned(
    ctx: &ReadCtx<'_>,
    site: Site,
    child: RegionId,
    fwd: &[ValueId],
    off: usize,
    violations: &mut Vec<ConsumeViolation>,
) -> (FastHashSet<ValueId>, FastHashSet<ValueId>) {
    let s = &ctx.summaries[child.index()];
    let mut consumed_set = FastHashSet::default();
    consumed_set.extend(s.consumed_outer.iter().copied());
    for &pidx in &s.consumed_params {
        if let Some(&fv) = pidx.checked_sub(off).and_then(|k| fwd.get(k)) {
            mark_once(
                ctx,
                site,
                canon_val(ctx.m, fv),
                &mut consumed_set,
                violations,
            );
        }
    }
    let mut returned_only = FastHashSet::default();
    for &tok in &s.returned_outer {
        if !consumed_set.contains(&tok) {
            returned_only.insert(tok);
        }
    }
    for &pidx in &s.returned_params {
        if let Some(&fv) = pidx.checked_sub(off).and_then(|k| fwd.get(k)) {
            let cv = canon_val(ctx.m, fv);
            if consumed_set.contains(&cv) {
                if !s.consumed_params.contains(&pidx)
                    && let Some(spec_idx) = ctx.spec_of(cv)
                {
                    ctx.record(
                        violations,
                        spec_idx,
                        ConsumeViolationKind::DoubleConsumed,
                        site.rid,
                        site.nid,
                        cv,
                    );
                }
            } else {
                mark_once(ctx, site, cv, &mut returned_only, violations);
            }
        }
    }
    (consumed_set, returned_only)
}
