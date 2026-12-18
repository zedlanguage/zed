//! `Theta` induction-variable, accumulator, and local collection domain refinement (`O(V + E)`).
//!
//! Tightens `DomainSummary` (`IntInterval`) on pure `ZirType::Int` values whose bounds
//! are mathematically proved to fit in signed 64-bit integers (`i64::MIN..=i64::MAX`).
//! Fails closed on `@cryptosafe` regions and preserves [`validate_module`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    ConstVal, IdSpan, NodeKind, PrimOp, RegionId, ValueId, ZirError, ZirModule, validate_module,
};

#[cfg(test)]
#[path = "theta_acc_arr_tests.rs"]
mod theta_acc_arr_tests;
#[path = "theta_acc_refine.rs"]
mod theta_acc_refine;
#[path = "theta_arr_refine.rs"]
pub(crate) mod theta_arr_refine;

use self::theta_acc_refine::{
    collect_guard_narrowings, join_branch_outputs, refine_min_gamma_output,
    refine_theta_accumulators, theta_trip_bounds, tighten_half_at,
};
use self::theta_arr_refine::{
    ArrElemIv, is_any_int, is_int_array, is_len_coll, join_arr_branch_outputs,
    propagate_array_elem_node, refine_theta_array_slots, update_arr_bound, write_back_i64_bounds,
};
use crate::interproc_arr_domain::seed_existing_bounds;
use crate::theta_iv_eval::{
    NonNegShrinkKind, b_at, eval_prim_interval, eval_static_bool_with, extract_asc_step,
    extract_asc_step_aliased, find_dir_bound, fits_i64, is_pure_int, nonneg_shrink_kind,
    peel_load_param, resolve_barrier_slot, update_bound,
};
use crate::wave_o8_util::compute_region_preorder_and_crypto;

const MAX_IV_STEP: i128 = 1_000_000;

/// Summary counters returned by [`refine_theta_iv_domains`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ThetaIvRefineReport {
    /// Number of non-`@cryptosafe` `Theta` nodes inspected on the initial pass.
    pub thetas_inspected: usize,
    /// Number of `Theta` induction-variable or accumulator slots refined.
    pub ivs_refined: usize,
    /// Number of pure `ZirType::Int` `EdgeFact` domains tightened to `i64`.
    pub facts_refined: usize,
}

type HalfPair = (Option<i128>, Option<i128>);
type SavedScope = Vec<(usize, Option<(i128, i128)>, HalfPair)>;

#[derive(Clone)]
struct RefineState<'a> {
    m: &'a ZirModule,
    crypto: &'a [bool],
    bounds: Vec<Option<(i128, i128)>>,
    halves: Vec<HalfPair>,
    arr_bounds: Vec<Option<ArrElemIv>>,
    coll_lens: Vec<Option<(i128, i128)>>,
    count_thetas: bool,
    report: ThetaIvRefineReport,
}

impl RefineState<'_> {
    fn set_bound(&mut self, vid: ValueId, iv: (i128, i128)) -> bool {
        let ok = update_bound(&mut self.bounds, vid, iv);
        if let Some((lo, hi)) = b_at(&self.bounds, vid) {
            self.halves[vid.index()] = (Some(lo), Some(hi));
        }
        ok
    }

    fn sync_halves(&mut self, vids: &[ValueId]) {
        for &v in vids {
            if let Some((lo, hi)) = b_at(&self.bounds, v) {
                self.halves[v.index()] = (Some(lo), Some(hi));
            }
        }
    }

    fn finish_branches(&mut self, live: &[RegionId], outs: &[ValueId]) -> bool {
        let c = join_branch_outputs(self.m, live, outs, &mut self.bounds);
        self.sync_halves(outs);
        c | join_arr_branch_outputs(
            self.m,
            live,
            outs,
            &mut self.arr_bounds,
            &mut self.coll_lens,
        )
    }

    fn forward_params(&mut self, rid: RegionId, off: usize, outer: &[ValueId]) -> bool {
        self.m.regions.get(rid).is_some_and(|reg| {
            reg.params
                .iter()
                .skip(off)
                .zip(outer)
                .fold(false, |c, (&pv, &ov)| c | forward_val(self, ov, pv))
        })
    }
}

/// Tightens `EdgeFact` integer domains for `Theta` induction variables, accumulators,
/// bitmasks, moduli, and pure arithmetic in `O(V + E)` time, failing closed on `@cryptosafe`.
///
/// # Errors
/// Returns [`ZirError`] if the module fails structural validation.
pub fn refine_theta_iv_domains(module: &mut ZirModule) -> Result<ThetaIvRefineReport, ZirError> {
    validate_module(module)?;
    let report = refine_theta_iv_domains_validated(module);
    if report.facts_refined > 0 {
        validate_module(module)?;
    }
    Ok(report)
}

pub(crate) fn refine_theta_iv_domains_validated(module: &mut ZirModule) -> ThetaIvRefineReport {
    let (_, in_crypto) = compute_region_preorder_and_crypto(module);
    let n = module.values.len();
    let (mut bounds, mut halves) = (vec![None; n], vec![(None, None); n]);
    seed_existing_bounds(module, &mut bounds, &mut halves);
    let roots: Vec<RegionId> = module
        .funcs
        .iter_enumerated()
        .filter(|(fid, _)| !module.cryptosafe_funcs.contains(fid))
        .map(|(_, f)| f.body)
        .collect();
    let mut st = RefineState {
        m: module,
        crypto: &in_crypto,
        bounds,
        halves,
        arr_bounds: vec![None; n],
        coll_lens: vec![None; n],
        count_thetas: true,
        report: ThetaIvRefineReport::default(),
    };
    for pass in 0..8 {
        st.count_thetas = pass == 0;
        if !roots
            .iter()
            .fold(false, |c, &r| c | propagate_region_tree(&mut st, r))
        {
            break;
        }
    }
    let (mut report, final_bounds) = (st.report, st.bounds);
    report.facts_refined = write_back_i64_bounds(module, &in_crypto, &final_bounds);
    report
}

fn propagate_region_tree(st: &mut RefineState<'_>, rid: RegionId) -> bool {
    if st.crypto.get(rid.index()).copied().unwrap_or(true) {
        return false;
    }
    let Some(reg) = st.m.regions.get(rid) else {
        return false;
    };
    let mut changed = false;
    for &nid in &reg.nodes {
        let Some(node) = st.m.nodes.get(nid) else {
            continue;
        };
        let (ins, outs) = (
            st.m.node_inputs(nid).unwrap_or(&[]),
            st.m.node_outputs(nid).unwrap_or(&[]),
        );
        match node.kind {
            NodeKind::Const(cid) => {
                if let (Some(&out), Some(ConstVal::Int(n))) = (outs.first(), st.m.const_val(cid))
                    && let Some(k) = n.to_i128()
                {
                    changed |= st.set_bound(out, (k, k));
                }
            }
            NodeKind::LoadParam { index } => {
                if let (Some(&pv), Some(&out)) = (reg.params.get(index as usize), outs.first()) {
                    changed |= forward_val(st, pv, out);
                }
            }
            NodeKind::Prim(op) => changed |= propagate_prim(st, op, node.kind, ins, outs),
            NodeKind::Gamma { branches } => {
                changed |= propagate_gamma_scoped(st, node.kind, branches, ins, outs);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                let mut regs = vec![body];
                regs.extend(
                    st.m.else_arms(arms)
                        .unwrap_or(&[])
                        .iter()
                        .map(|a| a.handler),
                );
                regs.extend(default_arm);
                for (idx, &r) in regs.iter().enumerate() {
                    if !st.crypto.get(r.index()).copied().unwrap_or(true) {
                        changed |= st.forward_params(r, usize::from(idx > 0), ins);
                        changed |= propagate_region_tree(st, r);
                    }
                }
                changed |= st.finish_branches(&regs, outs);
            }
            NodeKind::Theta { body } if !st.crypto.get(body.index()).copied().unwrap_or(true) => {
                st.report.thetas_inspected += usize::from(st.count_thetas);
                changed |= refine_theta_tree(st, ins, outs, body);
            }
            _ => {}
        }
    }
    changed
}

fn propagate_prim(
    st: &mut RefineState<'_>,
    op: PrimOp,
    kind: NodeKind,
    ins: &[ValueId],
    outs: &[ValueId],
) -> bool {
    let mut c = false;
    if let Some(&out) = outs.first()
        && (is_pure_int(st.m, out)
            || (matches!(op, PrimOp::BytesGet | PrimOp::StrByteAt) && is_any_int(st.m, out)))
        && let Some(iv) = eval_prim_interval(op, ins, &st.bounds)
    {
        c |= st.set_bound(out, iv);
    }
    c |= propagate_array_elem_node(
        st.m,
        (kind, ins, outs),
        &mut st.bounds,
        &mut st.arr_bounds,
        &mut st.coll_lens,
    );
    st.sync_halves(outs);
    c
}

fn forward_val(st: &mut RefineState<'_>, src: ValueId, dst: ValueId) -> bool {
    let mut c = false;
    if is_pure_int(st.m, dst) {
        if let Some(b) = b_at(&st.bounds, src) {
            c |= st.set_bound(dst, b);
        } else if let Some(&hp) = st.halves.get(src.index()) {
            tighten_half_at(st.m, dst, &mut st.bounds, &mut st.halves, hp);
        }
    }
    c |= is_int_array(st.m, dst)
        && st
            .arr_bounds
            .get(src.index())
            .copied()
            .flatten()
            .is_some_and(|a| update_arr_bound(&mut st.arr_bounds, dst, a));
    c | (is_len_coll(st.m, dst)
        && b_at(&st.coll_lens, src).is_some_and(|l| update_bound(&mut st.coll_lens, dst, l)))
}

fn propagate_gamma_scoped(
    st: &mut RefineState<'_>,
    kind: NodeKind,
    branches: IdSpan,
    ins: &[ValueId],
    outs: &[ValueId],
) -> bool {
    let brs = st.m.gamma_branches(branches).unwrap_or(&[]);
    let (sel, fwd) = (ins.first().copied(), ins.get(1..).unwrap_or(&[]));
    let choice = sel.and_then(|s| eval_static_bool_with(st.m, s, &|v| b_at(&st.bounds, v), 0));
    let mut changed = false;
    for (idx, &br) in brs.iter().enumerate() {
        if st.crypto.get(br.index()).copied().unwrap_or(true) {
            continue;
        }
        changed |= st.forward_params(br, 0, fwd);
        let mut saved = SavedScope::new();
        if brs.len() == 2
            && let Some(s) = sel
        {
            apply_guard_scope(st, (s, idx == 1, br), fwd, &mut saved);
        }
        changed |= propagate_region_tree(st, br);
        for (vi, ob, oh) in saved.into_iter().rev() {
            (st.bounds[vi], st.halves[vi]) = (ob, oh);
        }
    }
    let live: &[RegionId] = match (choice, brs) {
        (Some(false), [b0, _]) => std::slice::from_ref(b0),
        (Some(true), [_, b1]) => std::slice::from_ref(b1),
        _ => brs,
    };
    changed |= st.finish_branches(live, outs);
    if refine_min_gamma_output(st.m, kind, ins, outs, &mut st.bounds) {
        st.sync_halves(outs);
        changed = true;
    }
    changed
}

fn apply_guard_scope(
    st: &mut RefineState<'_>,
    (sel, want_true, br): (ValueId, bool, RegionId),
    fwd: &[ValueId],
    saved: &mut SavedScope,
) {
    for (vid, lo, hi) in collect_guard_narrowings(st.m, sel, want_true, &st.halves) {
        let i = vid.index();
        if i < st.bounds.len() && is_pure_int(st.m, vid) {
            saved.push((i, st.bounds[i], st.halves[i]));
            tighten_half_at(st.m, vid, &mut st.bounds, &mut st.halves, (lo, hi));
        }
        if let Some(pos) = fwd.iter().position(|&f| peel_load_param(st.m, f) == vid)
            && let Some(&bp) = st.m.regions.get(br).and_then(|r| r.params.get(pos))
        {
            tighten_half_at(st.m, bp, &mut st.bounds, &mut st.halves, (lo, hi));
        }
    }
}

fn refine_theta_tree(
    st: &mut RefineState<'_>,
    ins: &[ValueId],
    outs: &[ValueId],
    body: RegionId,
) -> bool {
    let mut changed = propagate_region_tree(st, body);
    let Some(breg) = st.m.regions.get(body) else {
        return changed;
    };
    let cont = breg.results.first().copied();
    for (slot, &pv) in breg.params.iter().enumerate() {
        if let (Some(&iv), Some(&nv)) = (ins.get(slot), breg.results.get(slot + 1)) {
            changed |= refine_theta_iv_slot(st, (pv, iv, nv), outs.get(slot).copied(), cont);
        }
    }
    let trips = theta_trip_bounds(st.m, ins, body, cont, &st.bounds, &st.halves);
    let mut post = refine_theta_accumulators(
        st.m,
        (body, cont, trips.map(|(_, mx)| mx)),
        (ins, outs),
        &mut st.bounds,
        &mut st.report.ivs_refined,
    );
    st.sync_halves(&breg.params);
    st.sync_halves(outs);
    post |= refine_theta_array_slots(
        st.m,
        (body, trips),
        (ins, outs),
        &st.bounds,
        &mut st.arr_bounds,
        &mut st.coll_lens,
    );
    post |= try_inductive_nonneg_array_slots(st, ins, outs, body);
    if post {
        changed = true;
        let _ = propagate_region_tree(st, body);
    }
    changed
}

fn refine_theta_iv_slot(
    st: &mut RefineState<'_>,
    (pv, iv, nv): (ValueId, ValueId, ValueId),
    out_v: Option<ValueId>,
    cont_cond: Option<ValueId>,
) -> bool {
    let Some((ilo, ihi)) = is_pure_int(st.m, pv)
        .then(|| b_at(&st.bounds, iv).filter(|&(l, h)| fits_i64(l, h)))
        .flatten()
    else {
        return false;
    };
    if peel_load_param(st.m, nv) == pv {
        return st.set_bound(pv, (ilo, ihi)) | out_v.is_some_and(|ov| st.set_bound(ov, (ilo, ihi)));
    }
    let barrier = cont_cond.and_then(|c| resolve_barrier_slot(st.m, c, pv, nv));
    let (step_t, al) = barrier.unwrap_or((nv, None));
    if let Some((slo, shi)) = extract_asc_step_aliased(st.m, (pv, al), step_t, &st.bounds)
        .or_else(|| extract_asc_step(st.m, pv, nv, &st.bounds))
        && (0..=MAX_IV_STEP).contains(&slo)
        && shi <= MAX_IV_STEP
        && let Some(cond) = cont_cond
        && let Some(hi_b) = find_dir_bound(
            st.m,
            (cond, true, shi),
            (pv, al, step_t),
            &st.bounds,
            &st.halves,
        )
    {
        let body_hi = ihi.max(hi_b);
        let exit_hi = if barrier.is_some() {
            body_hi
        } else {
            body_hi.saturating_add(shi)
        };
        if fits_i64(ilo, exit_hi) {
            let c = st.set_bound(pv, (ilo, body_hi));
            st.report.ivs_refined += usize::from(c);
            return c | out_v.is_some_and(|ov| st.set_bound(ov, (ilo, exit_hi)));
        }
    }
    if ilo >= 0
        && let Some(kind) = nonneg_shrink_kind(st.m, pv, nv, cont_cond, &st.bounds)
    {
        let mut c = st.set_bound(pv, (0, ihi));
        st.report.ivs_refined += usize::from(c);
        if kind == NonNegShrinkKind::AlwaysNonNeg {
            c |= out_v.is_some_and(|ov| st.set_bound(ov, (0, ihi)));
        }
        return c;
    }
    false
}

fn try_inductive_nonneg_array_slots(
    st: &mut RefineState<'_>,
    ins: &[ValueId],
    outs: &[ValueId],
    body: RegionId,
) -> bool {
    const ASSUMED_HI: i128 = 1i128 << 61;
    let in_hyp =
        |iv: ArrElemIv| iv.is_nonneg() && matches!(iv, ArrElemIv::Bounded(_, h) if h <= ASSUMED_HI);
    let Some(breg) = st.m.regions.get(body) else {
        return false;
    };
    let mut cands: Vec<_> = breg
        .params
        .iter()
        .enumerate()
        .filter_map(|(s, &pv)| {
            let (&iv, &nv) = (ins.get(s)?, breg.results.get(s + 1)?);
            let init_iv = st.arr_bounds[iv.index()]?;
            (st.arr_bounds[pv.index()].is_none() && nv != pv && in_hyp(init_iv))
                .then_some((s, pv, init_iv, nv))
        })
        .collect();
    if cands.is_empty() {
        return false;
    }
    let commit = |dst: &mut RefineState<'_>,
                  cs: &[(usize, ValueId, ArrElemIv, ValueId)],
                  arr: &[Option<ArrElemIv>]| {
        for &(slot, pv, init_iv, nv) in cs {
            if let Some(j) = arr[nv.index()].map(|niv| init_iv.join(niv)) {
                dst.arr_bounds[pv.index()] = Some(j);
                if let Some(&ov) = outs.get(slot) {
                    dst.arr_bounds[ov.index()] = Some(j);
                }
            }
        }
        true
    };
    let mut cur: Vec<ArrElemIv> = cands.iter().map(|c| c.2).collect();
    for _ in 0..3 {
        let mut exact = st.clone();
        exact.count_thetas = false;
        for (&(_, pv, _, _), &iv) in cands.iter().zip(&cur) {
            exact.arr_bounds[pv.index()] = Some(iv);
        }
        while propagate_region_tree(&mut exact, body) {}
        let next: Option<Vec<_>> = cands
            .iter()
            .map(|&(_, _, iiv, nv)| {
                exact.arr_bounds[nv.index()]
                    .filter(|&v| in_hyp(v))
                    .map(|v| iiv.join(v))
            })
            .collect();
        let Some(next) = next else { break };
        if next == cur {
            return commit(st, &cands, &exact.arr_bounds);
        }
        cur = next;
    }
    loop {
        let mut trial = st.clone();
        trial.count_thetas = false;
        for &(_, pv, _, _) in &cands {
            trial.arr_bounds[pv.index()] = Some(ArrElemIv::Bounded(0, ASSUMED_HI));
        }
        while propagate_region_tree(&mut trial, body) {}
        let before = cands.len();
        cands.retain(|&(_, _, _, nv)| trial.arr_bounds[nv.index()].is_some_and(in_hyp));
        if cands.is_empty() || cands.len() == before {
            return !cands.is_empty() && commit(st, &cands, &trial.arr_bounds);
        }
    }
}
