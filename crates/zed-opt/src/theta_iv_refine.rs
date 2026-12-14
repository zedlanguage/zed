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
    seed_existing_bounds(module, &mut bounds);

    let mut report = ThetaIvRefineReport::default();
    for pass in 0..2 {
        let mut changed = false;
        for &rid in &preorder {
            if !in_crypto[rid.index()] {
                changed |=
                    propagate_region(module, rid, &in_crypto, &mut bounds, pass == 0, &mut report);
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
                {
                    changed |= update_bound(bounds, out, iv);
                }
            }
            NodeKind::Gamma { branches } => {
                let brs = module.gamma_branches(branches).unwrap_or(&[]);
                for &br in brs {
                    if !in_crypto[br.index()] {
                        changed |=
                            forward_params(module, br, &inputs[1.min(inputs.len())..], bounds);
                    }
                }
                changed |= join_branch_outputs(module, brs, outputs, bounds);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                if !in_crypto[body.index()] {
                    changed |= forward_params_at(module, body, 0, inputs, bounds);
                }
                let mut regs: Vec<RegionId> = vec![body];
                for arm in module.else_arms(arms).unwrap_or(&[]) {
                    regs.push(arm.handler);
                    if !in_crypto[arm.handler.index()] {
                        changed |= forward_params_at(module, arm.handler, 1, inputs, bounds);
                    }
                }
                if let Some(def_r) = default_arm {
                    regs.push(def_r);
                    if !in_crypto[def_r.index()] {
                        changed |= forward_params_at(module, def_r, 1, inputs, bounds);
                    }
                }
                changed |= join_branch_outputs(module, &regs, outputs, bounds);
            }
            NodeKind::Theta { body } if !in_crypto[body.index()] => {
                if count_thetas {
                    report.thetas_inspected += 1;
                }
                changed |= refine_theta(module, inputs, outputs, body, bounds, report);
            }
            _ => {}
        }
    }
    changed
}

fn forward_params(
    module: &ZirModule,
    rid: RegionId,
    outer_inputs: &[ValueId],
    bounds: &mut [Option<(i128, i128)>],
) -> bool {
    forward_params_at(module, rid, 0, outer_inputs, bounds)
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

fn refine_theta(
    module: &ZirModule,
    inputs: &[ValueId],
    outputs: &[ValueId],
    body: RegionId,
    bounds: &mut [Option<(i128, i128)>],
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
