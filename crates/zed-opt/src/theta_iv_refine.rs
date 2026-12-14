//! `Theta` induction-variable and bitmask/modular interval domain refinement (`O(V + E)`).
//!
//! Tightens [`DomainSummary`] (`IntInterval`) on pure `ZirType::Int` values whose bounds
//! are mathematically proved to fit in signed 64-bit integers (`i64::MIN..=i64::MAX`).
//! Strictly iterative, fails closed on `@cryptosafe` regions, and preserves
//! [`validate_module`] and exact arbitrary-precision `BigInt` semantics whenever
//! overflow cannot be ruled out.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_num::Int;
use zed_zir::{
    ConstVal, DomainSummary, IntInterval, NodeKind, Purity, RegionId, ValueId, ZirError, ZirModule,
    ZirType, validate_module,
};

#[cfg(test)]
#[path = "theta_acc_arr_tests.rs"]
mod theta_acc_arr_tests;
#[path = "theta_acc_refine.rs"]
mod theta_acc_refine;
#[path = "theta_arr_refine.rs"]
mod theta_arr_refine;

use self::theta_acc_refine::{
    eval_extra_prim_interval, refine_min_gamma_output, refine_theta_accumulators, theta_max_trips,
};
use self::theta_arr_refine::{
    ArrElemIv, collect_subregions_preorder, forward_arr_params, join_arr_branch_outputs,
    propagate_array_elem_node, refine_theta_array_slots,
};
use crate::theta_iv_eval::{
    NonNegShrinkKind, eval_prim_interval, extract_asc_step, find_upper_bound, fits_i64,
    nonneg_shrink_kind, update_bound,
};
use crate::wave_o8_util::{
    compute_region_preorder_and_crypto, domain_i128_bounds_of, domain_singleton,
};

const MAX_IV_STEP: i128 = 1_000_000;

/// Summary counters returned by [`refine_theta_iv_domains`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ThetaIvRefineReport {
    /// Number of `Theta` loops inspected outside `@cryptosafe` regions.
    pub thetas_inspected: usize,
    /// Number of `Theta` induction variables proved to fit in `i64`.
    pub ivs_refined: usize,
    /// Total number of `EdgeFact` integer domains tightened to `i64` intervals.
    pub facts_refined: usize,
}

/// Tightens `EdgeFact` integer domains for `Theta` induction variables, bitmasks,
/// moduli, and pure arithmetic in `O(V + E)` time, failing closed on `@cryptosafe`.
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
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut bounds: Vec<Option<(i128, i128)>> = vec![None; module.values.len()];
    let mut arr_bounds: Vec<Option<ArrElemIv>> = vec![None; module.values.len()];
    seed_existing_bounds(module, &mut bounds);
    let mut report = ThetaIvRefineReport::default();
    for pass in 0..8 {
        let mut changed = false;
        for &rid in &preorder {
            if !in_crypto[rid.index()] {
                changed |= propagate_region(
                    module,
                    rid,
                    &in_crypto,
                    &mut bounds,
                    &mut arr_bounds,
                    pass == 0,
                    &mut report,
                );
            }
        }
        if !changed {
            break;
        }
    }
    for (idx, bound) in bounds.iter().enumerate().take(module.values.len()) {
        let Some((lo, hi)) = *bound else {
            continue;
        };
        if !fits_i64(lo, hi) {
            continue;
        }
        let vid = ValueId(idx as u32);
        let Some(rid) = module.values.get(vid).map(|v| v.region) else {
            continue;
        };
        if !in_crypto[rid.index()] && apply_i64_interval(module, vid, lo, hi) {
            report.facts_refined += 1;
        }
    }
    report
}

fn seed_existing_bounds(module: &ZirModule, bounds: &mut [Option<(i128, i128)>]) {
    for (vid, _) in module.values.iter_enumerated() {
        if let Some(b) = domain_i128_bounds_of(module, vid) {
            bounds[vid.index()] = Some(b);
        } else if let Some(dom) = module.edge_fact(vid).and_then(|f| f.domain.as_ref())
            && let Some(k) = domain_singleton(dom)
        {
            bounds[vid.index()] = Some((k, k));
        }
    }
}

fn propagate_region(
    module: &ZirModule,
    rid: RegionId,
    in_crypto: &[bool],
    bounds: &mut [Option<(i128, i128)>],
    arr_bounds: &mut [Option<ArrElemIv>],
    count_thetas: bool,
    report: &mut ThetaIvRefineReport,
) -> bool {
    let mut changed = false;
    let Some(reg) = module.regions.get(rid) else {
        return false;
    };
    for &nid in &reg.nodes {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let outputs = module.node_outputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::Const(cid) => {
                if let Some(&out) = outputs.first()
                    && let Some(ConstVal::Int(n)) = module.const_val(cid)
                    && let Some(k) = n.to_i128()
                {
                    changed |= update_bound(bounds, out, (k, k));
                }
            }
            NodeKind::Prim(op) => {
                if let Some(&out) = outputs.first()
                    && is_pure_int(module, out)
                    && let Some(iv) = eval_prim_interval(op, inputs, bounds)
                        .or_else(|| eval_extra_prim_interval(op, inputs, bounds))
                {
                    changed |= update_bound(bounds, out, iv);
                }
                changed |= propagate_array_elem_node(
                    module, node.kind, inputs, outputs, bounds, arr_bounds,
                );
            }
            NodeKind::Gamma { branches } => {
                let brs = module.gamma_branches(branches).unwrap_or(&[]);
                let fwd = &inputs[1.min(inputs.len())..];
                changed |=
                    propagate_branch_set(module, brs, fwd, outputs, in_crypto, bounds, arr_bounds)
                        | refine_min_gamma_output(module, node.kind, inputs, outputs, bounds);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                let mut regs: Vec<RegionId> = vec![body];
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    regs.push(arm.handler);
                }
                regs.extend(default_arm);
                for (idx, &r) in regs.iter().enumerate() {
                    if !in_crypto[r.index()] {
                        let off = usize::from(idx > 0);
                        changed |= forward_params_at(module, r, off, inputs, bounds);
                        if off == 0 {
                            changed |= forward_arr_params(module, r, inputs, arr_bounds);
                        }
                    }
                }
                changed |= join_branch_outputs(module, &regs, outputs, bounds);
                changed |= join_arr_branch_outputs(module, &regs, outputs, arr_bounds);
            }
            NodeKind::Theta { body } if !in_crypto[body.index()] => {
                if count_thetas {
                    report.thetas_inspected += 1;
                }
                changed |= refine_theta(
                    module, inputs, outputs, body, in_crypto, bounds, arr_bounds, report,
                );
            }
            _ => {}
        }
    }
    changed
}

fn propagate_branch_set(
    module: &ZirModule,
    regs: &[RegionId],
    fwd: &[ValueId],
    outputs: &[ValueId],
    in_crypto: &[bool],
    bounds: &mut [Option<(i128, i128)>],
    arr_bounds: &mut [Option<ArrElemIv>],
) -> bool {
    let mut changed = false;
    for &r in regs {
        if !in_crypto[r.index()] {
            changed |= forward_params_at(module, r, 0, fwd, bounds);
            changed |= forward_arr_params(module, r, fwd, arr_bounds);
        }
    }
    changed |= join_branch_outputs(module, regs, outputs, bounds);
    changed |= join_arr_branch_outputs(module, regs, outputs, arr_bounds);
    changed
}

fn forward_params_at(
    module: &ZirModule,
    rid: RegionId,
    param_offset: usize,
    outer_inputs: &[ValueId],
    bounds: &mut [Option<(i128, i128)>],
) -> bool {
    let mut changed = false;
    let Some(reg) = module.regions.get(rid) else {
        return false;
    };
    for (&pvid, &outer) in reg
        .params
        .iter()
        .skip(param_offset)
        .zip(outer_inputs.iter())
    {
        if is_pure_int(module, pvid)
            && let Some(b) = bounds[outer.index()]
        {
            changed |= update_bound(bounds, pvid, b);
        }
    }
    changed
}

fn join_branch_outputs(
    module: &ZirModule,
    branches: &[RegionId],
    outputs: &[ValueId],
    bounds: &mut [Option<(i128, i128)>],
) -> bool {
    if branches.is_empty() {
        return false;
    }
    let mut changed = false;
    for (i, &out) in outputs.iter().enumerate() {
        if !is_pure_int(module, out) {
            continue;
        }
        let mut acc: Option<(i128, i128)> = None;
        let mut all_ok = true;
        for &br in branches {
            let Some(rv) = module
                .regions
                .get(br)
                .and_then(|r| r.results.get(i).copied())
            else {
                all_ok = false;
                break;
            };
            let Some((lo, hi)) = bounds[rv.index()] else {
                all_ok = false;
                break;
            };
            acc = Some(acc.map_or((lo, hi), |(alo, ahi)| (alo.min(lo), ahi.max(hi))));
        }
        if all_ok && let Some((lo, hi)) = acc {
            changed |= update_bound(bounds, out, (lo, hi));
        }
    }
    changed
}

#[expect(
    clippy::too_many_arguments,
    reason = "Theta refinement threads module, endpoints, crypto mask, and interval tables"
)]
fn refine_theta(
    module: &ZirModule,
    inputs: &[ValueId],
    outputs: &[ValueId],
    body: RegionId,
    in_crypto: &[bool],
    bounds: &mut [Option<(i128, i128)>],
    arr_bounds: &mut [Option<ArrElemIv>],
    report: &mut ThetaIvRefineReport,
) -> bool {
    let Some(breg) = module.regions.get(body) else {
        return false;
    };
    let mut changed = false;
    let cont_cond = breg.results.first().copied();
    for (slot, &pvid) in breg.params.iter().enumerate() {
        if !is_pure_int(module, pvid) {
            continue;
        }
        let (Some(&init_v), Some(&next_v)) = (inputs.get(slot), breg.results.get(slot + 1)) else {
            continue;
        };
        let Some((ilo, ihi)) = bounds[init_v.index()] else {
            continue;
        };
        if !fits_i64(ilo, ihi) {
            continue;
        }
        if next_v == pvid {
            changed |= update_bound(bounds, pvid, (ilo, ihi));
            if let Some(&out_v) = outputs.get(slot) {
                changed |= update_bound(bounds, out_v, (ilo, ihi));
            }
            continue;
        }
        if let Some((slo, shi)) = extract_asc_step(module, pvid, next_v, bounds)
            && slo >= 0
            && shi <= MAX_IV_STEP
            && let Some(cond) = cont_cond
            && let Some(hi_bound) = find_upper_bound(module, cond, pvid, next_v, shi, bounds)
        {
            let body_hi = ihi.max(hi_bound);
            let exit_hi = body_hi.saturating_add(shi);
            if fits_i64(ilo, exit_hi) {
                if update_bound(bounds, pvid, (ilo, body_hi)) {
                    report.ivs_refined += 1;
                    changed = true;
                }
                if let Some(&out_v) = outputs.get(slot) {
                    changed |= update_bound(bounds, out_v, (ilo, exit_hi));
                }
                continue;
            }
        }
        if ilo >= 0
            && let Some(kind) = nonneg_shrink_kind(module, pvid, next_v, cont_cond, bounds)
        {
            if update_bound(bounds, pvid, (0, ihi)) {
                report.ivs_refined += 1;
                changed = true;
            }
            if kind == NonNegShrinkKind::AlwaysNonNeg
                && let Some(&out_v) = outputs.get(slot)
            {
                changed |= update_bound(bounds, out_v, (0, ihi));
            }
        }
    }
    changed
        | refine_theta_acc_and_arr(
            module, inputs, outputs, body, cont_cond, in_crypto, bounds, arr_bounds, report,
        )
}

#[expect(
    clippy::too_many_arguments,
    reason = "Theta post-IV accumulator and array refinement"
)]
fn refine_theta_acc_and_arr(
    module: &ZirModule,
    inputs: &[ValueId],
    outputs: &[ValueId],
    body: RegionId,
    cont_cond: Option<ValueId>,
    in_crypto: &[bool],
    bounds: &mut [Option<(i128, i128)>],
    arr_bounds: &mut [Option<ArrElemIv>],
    report: &mut ThetaIvRefineReport,
) -> bool {
    let mut changed = theta_max_trips(module, inputs, body, cont_cond, bounds).is_some_and(|mt| {
        refine_theta_accumulators(
            module,
            inputs,
            outputs,
            body,
            mt,
            bounds,
            &mut report.ivs_refined,
        )
    });
    changed |= refine_theta_array_slots(module, inputs, outputs, body, bounds, arr_bounds);
    changed
        | try_inductive_nonneg_array_slots(
            module, inputs, outputs, body, in_crypto, bounds, arr_bounds,
        )
}

/// Soundness-checked optimistic induction for `Theta` `Array(Int)` slots:
/// assumes non-negative `i64` elements (`[0, i64::MAX]`), propagates the loop
/// body, and commits only if the back-edge array is proved `>= 0` and `fits_i64`.
fn try_inductive_nonneg_array_slots(
    module: &ZirModule,
    inputs: &[ValueId],
    outputs: &[ValueId],
    body: RegionId,
    in_crypto: &[bool],
    bounds: &mut [Option<(i128, i128)>],
    arr_bounds: &mut [Option<ArrElemIv>],
) -> bool {
    let Some(breg) = module.regions.get(body) else {
        return false;
    };
    let mut candidates = Vec::new();
    for (slot, &pvid) in breg.params.iter().enumerate() {
        if arr_bounds[pvid.index()].is_some() {
            continue;
        }
        let (Some(&init_v), Some(&next_v)) = (inputs.get(slot), breg.results.get(slot + 1)) else {
            continue;
        };
        if next_v == pvid {
            continue;
        }
        if let Some(init_iv) = arr_bounds[init_v.index()]
            && init_iv.is_nonneg()
        {
            candidates.push((slot, pvid, init_iv, next_v));
        }
    }
    if candidates.is_empty() {
        return false;
    }
    let mut trial_bounds = bounds.to_vec();
    let mut trial_arr = arr_bounds.to_vec();
    for &(_, pvid, _, _) in &candidates {
        trial_arr[pvid.index()] = Some(ArrElemIv::Bounded(0, 1i128 << 61));
    }
    let mut dummy = ThetaIvRefineReport::default();
    let sub_order = collect_subregions_preorder(module, body, in_crypto);
    for _ in 0..8 {
        let mut sub_changed = false;
        for &rid in &sub_order {
            sub_changed |= propagate_region(
                module,
                rid,
                in_crypto,
                &mut trial_bounds,
                &mut trial_arr,
                false,
                &mut dummy,
            );
        }
        if !sub_changed {
            break;
        }
    }
    let mut committed = false;
    for (slot, pvid, init_iv, next_v) in candidates {
        if let Some(next_iv) = trial_arr[next_v.index()]
            && next_iv.is_nonneg()
        {
            let joined = init_iv.join(next_iv);
            if let ArrElemIv::Bounded(lo, hi) = joined
                && fits_i64(lo, hi)
            {
                arr_bounds[pvid.index()] = Some(joined);
                if let Some(&out_v) = outputs.get(slot) {
                    arr_bounds[out_v.index()] = Some(joined);
                }
                committed = true;
            }
        }
    }
    committed
}

fn is_pure_int(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| f.purity == Purity::Pure && f.ty == ZirType::Int)
}

fn apply_i64_interval(module: &mut ZirModule, vid: ValueId, lo: i128, hi: i128) -> bool {
    let Some(fact) = module.edge_facts.get_mut(vid.index()) else {
        return false;
    };
    if fact.purity != Purity::Pure || fact.ty != ZirType::Int {
        return false;
    }
    if let Some(old) = fact.domain.as_ref().and_then(|d| d.interval.as_ref())
        && let (Some(olo), Some(ohi)) = (
            old.lo.as_ref().and_then(Int::to_i128),
            old.hi.as_ref().and_then(Int::to_i128),
        )
        && olo >= lo
        && ohi <= hi
    {
        return false;
    }
    let dom = fact.domain.get_or_insert_with(DomainSummary::default);
    dom.interval = Some(IntInterval::closed(
        Int::from(lo as i64),
        Int::from(hi as i64),
    ));
    true
}
