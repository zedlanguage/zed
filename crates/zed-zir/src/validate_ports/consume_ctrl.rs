//! Control-flow (`Gamma`, `ElseHandle`, `Theta`, `Lambda`) and result-slot
//! linearity checks for [`super::consume::validate_must_consume`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};

use super::consume::{ConsumeViolation, ConsumeViolationKind, ReadCtx};
use super::consume_graph::{
    check_exposed_outputs, check_slot_agreement, check_val_slice_agreement,
};
use super::state_graph::canon_val;
use crate::ir::{IdSpan, NodeId, NodeKind, RegionId, ValueId};

#[derive(Default)]
pub(super) struct ConsumeRegionSummary {
    pub(super) consumed_outer: FastHashSet<ValueId>,
    pub(super) consumed_params: FastHashSet<usize>,
    pub(super) returned_outer: FastHashSet<ValueId>,
    pub(super) returned_params: FastHashSet<usize>,
    pub(super) ret_slot_specs: Vec<Option<usize>>,
}

#[derive(Clone, Copy)]
pub(super) struct Site {
    pub(super) rid: RegionId,
    pub(super) nid: NodeId,
}

pub(super) fn mark_once(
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

pub(super) fn union_val_sets(dst: &mut FastHashSet<ValueId>, mut src: FastHashSet<ValueId>) {
    if dst.is_empty() {
        *dst = src;
        return;
    }
    if src.len() > dst.len() {
        std::mem::swap(dst, &mut src);
    }
    dst.extend(src);
}

pub(super) fn mark_all_once(
    ctx: &ReadCtx<'_>,
    site: Site,
    mut toks: FastHashSet<ValueId>,
    set: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    if set.is_empty() {
        *set = toks;
        return;
    }
    if toks.len() > set.len() {
        std::mem::swap(set, &mut toks);
    }
    for tok in toks {
        mark_once(ctx, site, tok, set, violations);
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
    summaries: &mut [ConsumeRegionSummary],
    site: Site,
    branches: IdSpan,
    fwd: &[ValueId],
    consumed: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let brs = ctx.m.gamma_branches(branches).unwrap_or(&[]);
    let bubble_guard = crate::port_ops::atom_bubble_guarded_val(ctx.m, site.nid, brs);
    let mut br_consumed: Vec<FastHashSet<ValueId>> = Vec::with_capacity(brs.len());
    let mut br_returned: Vec<FastHashSet<ValueId>> = Vec::with_capacity(brs.len());
    for &br in brs {
        let (cset, rset) =
            child_consumed_and_returned(ctx, summaries, site, br, fwd, 0, violations);
        br_consumed.push(cset);
        br_returned.push(rset);
    }
    if let Some(guarded) = bubble_guard {
        br_returned[1].remove(&guarded);
        if br_consumed[0].contains(&guarded) {
            br_consumed[1].insert(guarded);
        }
    }
    let mut all_moved = merge_gamma_branch_sets(ctx, site, br_consumed, violations);
    let union_returned = merge_gamma_branch_sets(ctx, site, br_returned, violations);
    if let Some(&first_br) = brs.first() {
        let first_slots = &summaries[first_br.index()].ret_slot_specs;
        let first_vals = &ctx.m.regions.as_slice()[first_br.index()].results;
        let skip = usize::from(bubble_guard.is_some());
        let cmp_first_slots = first_slots.get(skip..).unwrap_or(&[]);
        let cmp_first_vals = first_vals.get(skip..).unwrap_or(&[]);
        for &br in &brs[1..] {
            let slots = summaries[br.index()]
                .ret_slot_specs
                .get(skip..)
                .unwrap_or(&[]);
            let vals = ctx.m.regions.as_slice()[br.index()]
                .results
                .get(skip..)
                .unwrap_or(&[]);
            check_slot_agreement(
                ctx,
                site,
                cmp_first_slots,
                slots,
                cmp_first_vals,
                vals,
                violations,
            );
        }
        let outs = ctx.m.node_outputs(site.nid).unwrap_or(&[]);
        let fb = fwd.first().copied().unwrap_or(ValueId(0));
        check_exposed_outputs(ctx, site, first_slots, outs, fb, violations);
    }
    union_val_sets(&mut all_moved, union_returned);
    mark_all_once(ctx, site, all_moved, consumed, violations);
}

pub(super) fn merge_gamma_branch_sets(
    ctx: &ReadCtx<'_>,
    site: Site,
    mut sets: Vec<FastHashSet<ValueId>>,
    violations: &mut Vec<ConsumeViolation>,
) -> FastHashSet<ValueId> {
    if sets.is_empty() {
        return FastHashSet::default();
    }
    if sets.len() == 1 {
        return sets.swap_remove(0);
    }
    let max_idx = sets
        .iter()
        .enumerate()
        .max_by_key(|(_, s)| s.len())
        .map_or(0, |(i, _)| i);
    let mut union = std::mem::take(&mut sets[max_idx]);
    let base_len = union.len();
    let mismatch = sets.iter().enumerate().any(|(idx, set)| {
        idx != max_idx && (set.len() != base_len || set.iter().any(|tok| !union.contains(tok)))
    });
    if !mismatch {
        return union;
    }
    let mut counts: FastHashMap<ValueId, usize> = FastHashMap::default();
    for &tok in &union {
        counts.insert(tok, 1);
    }
    let br_count = sets.len();
    for (idx, set) in sets.into_iter().enumerate() {
        if idx == max_idx {
            continue;
        }
        for tok in set {
            union.insert(tok);
            *counts.entry(tok).or_insert(0) += 1;
        }
    }
    for (tok, cnt) in counts {
        if cnt < br_count {
            union.remove(&tok);
            if let Some(spec_idx) = ctx.spec_of(tok) {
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
    union
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks ElseHandle body and handler arms against outer consumption state"
)]
pub(super) fn check_else(
    ctx: &ReadCtx<'_>,
    summaries: &mut [ConsumeRegionSummary],
    site: Site,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    fwd: &[ValueId],
    consumed: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let (body_c, body_r) =
        child_consumed_and_returned(ctx, summaries, site, body, fwd, 0, violations);
    let body_vals = &ctx.m.regions.as_slice()[body.index()].results;
    let arm_slice = ctx.m.else_arms(arms).unwrap_or(&[]);
    let handler_count = arm_slice.len() + usize::from(default_arm.is_some());
    let all_moved = if handler_count == 0 {
        let mut moved = body_c;
        union_val_sets(&mut moved, body_r);
        moved
    } else {
        let mut hr_c_union = FastHashSet::default();
        let mut ret_sets: Vec<FastHashSet<ValueId>> = Vec::with_capacity(1 + handler_count);
        ret_sets.push(body_r);
        for hr in arm_slice.iter().map(|a| a.handler).chain(default_arm) {
            let (hr_c, hr_r) =
                child_consumed_and_returned(ctx, summaries, site, hr, fwd, 1, violations);
            let body_slots = &summaries[body.index()].ret_slot_specs;
            let hr_slots = &summaries[hr.index()].ret_slot_specs;
            let hr_vals = &ctx.m.regions.as_slice()[hr.index()].results;
            check_slot_agreement(
                ctx, site, body_slots, hr_slots, body_vals, hr_vals, violations,
            );
            union_val_sets(&mut hr_c_union, hr_c);
            ret_sets.push(hr_r);
        }
        check_else_consumed(ctx, site, &body_c, &hr_c_union, &ret_sets[1..], violations);
        merge_gamma_branch_sets(ctx, site, ret_sets, violations)
    };
    let body_slots = &summaries[body.index()].ret_slot_specs;
    let outs = ctx.m.node_outputs(site.nid).unwrap_or(&[]);
    let fb = fwd.first().copied().unwrap_or(ValueId(0));
    check_exposed_outputs(ctx, site, body_slots, outs, fb, violations);
    mark_all_once(ctx, site, all_moved, consumed, violations);
}

fn check_else_consumed(
    ctx: &ReadCtx<'_>,
    site: Site,
    body_c: &FastHashSet<ValueId>,
    hr_c_union: &FastHashSet<ValueId>,
    hr_ret_sets: &[FastHashSet<ValueId>],
    violations: &mut Vec<ConsumeViolation>,
) {
    if !body_c.is_empty() {
        let mut hit_hr_r = FastHashSet::default();
        for rset in hr_ret_sets {
            for &tok in rset {
                if body_c.contains(&tok) {
                    hit_hr_r.insert(tok);
                }
            }
        }
        for &tok in body_c {
            if let Some(spec_idx) = ctx.spec_of(tok) {
                let kind = if hr_c_union.contains(&tok) || hit_hr_r.contains(&tok) {
                    ConsumeViolationKind::DoubleConsumed
                } else {
                    ConsumeViolationKind::BranchConsumptionMismatch
                };
                ctx.record(violations, spec_idx, kind, site.rid, site.nid, tok);
            }
        }
    }
    for &tok in hr_c_union {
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
}

pub(super) fn check_theta(
    ctx: &ReadCtx<'_>,
    summaries: &mut [ConsumeRegionSummary],
    site: Site,
    body: RegionId,
    fwd: &[ValueId],
    consumed: &mut FastHashSet<ValueId>,
    violations: &mut Vec<ConsumeViolation>,
) {
    let breg = &ctx.m.regions.as_slice()[body.index()];
    let outs = ctx.m.node_outputs(site.nid).unwrap_or(&[]);
    {
        // Outer tokens moved inside the loop body are reported here once and are not propagated
        // to the parent region, so an enclosing loop does not report the same token again.
        let sub = &mut summaries[body.index()];
        let leaked_c = std::mem::take(&mut sub.consumed_outer);
        let leaked_r = std::mem::take(&mut sub.returned_outer);
        for tok in leaked_c.into_iter().chain(leaked_r) {
            if let Some(spec_idx) = ctx.spec_of(tok) {
                ctx.record(
                    violations,
                    spec_idx,
                    ConsumeViolationKind::LeakedInLoop,
                    site.rid,
                    site.nid,
                    tok,
                );
            }
        }
        if let Some(&cond_v) = breg.results.first()
            && let Some(spec_idx) = ctx.spec_of(cond_v)
        {
            ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::LeakedInLoop,
                site.rid,
                site.nid,
                cond_v,
            );
        }
        let sub = &summaries[body.index()];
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
                        site.rid,
                        site.nid,
                        fv,
                    );
                }
                if let Some(spec_idx) = back_spec {
                    ctx.record(
                        violations,
                        spec_idx,
                        ConsumeViolationKind::LeakedInLoop,
                        site.rid,
                        site.nid,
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
                    site.rid,
                    site.nid,
                    fv,
                );
            }
        }
    }
    let (mut body_c, body_r) =
        child_consumed_and_returned(ctx, summaries, site, body, fwd, 0, violations);
    union_val_sets(&mut body_c, body_r);
    mark_all_once(ctx, site, body_c, consumed, violations);
}

pub(super) fn check_lambda(
    ctx: &ReadCtx<'_>,
    summaries: &[ConsumeRegionSummary],
    site: Site,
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
    let sub = &summaries[body.index()];
    bad.extend(sub.consumed_outer.iter().copied());
    bad.extend(sub.returned_outer.iter().copied());
    for v in bad {
        if let Some(spec_idx) = ctx.spec_of(v) {
            ctx.record(
                violations,
                spec_idx,
                ConsumeViolationKind::CapturedByLambda,
                site.rid,
                site.nid,
                v,
            );
        }
    }
}

pub(super) fn child_consumed_and_returned(
    ctx: &ReadCtx<'_>,
    summaries: &mut [ConsumeRegionSummary],
    site: Site,
    child: RegionId,
    fwd: &[ValueId],
    off: usize,
    violations: &mut Vec<ConsumeViolation>,
) -> (FastHashSet<ValueId>, FastHashSet<ValueId>) {
    let s = &mut summaries[child.index()];
    let mut consumed_set = std::mem::take(&mut s.consumed_outer);
    let consumed_params = std::mem::take(&mut s.consumed_params);
    let mut returned_only = std::mem::take(&mut s.returned_outer);
    let returned_params = std::mem::take(&mut s.returned_params);
    for &pidx in &consumed_params {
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
    if !consumed_set.is_empty() && !returned_only.is_empty() {
        if consumed_set.len() < returned_only.len() {
            for tok in &consumed_set {
                returned_only.remove(tok);
            }
        } else {
            returned_only.retain(|tok| !consumed_set.contains(tok));
        }
    }
    for &pidx in &returned_params {
        if let Some(&fv) = pidx.checked_sub(off).and_then(|k| fwd.get(k)) {
            let cv = canon_val(ctx.m, fv);
            if consumed_set.contains(&cv) {
                if !consumed_params.contains(&pidx)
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
