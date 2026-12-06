//! Sound multi-variable asymptotic (`O`, `o`) and exact (`atMost`) cost
//! dominance relations over canonical [`CostExpr`] normal forms.
//!
//! `O` and `o` dominance run with **zero heap allocation** using sorted
//! two-pointer factor scans so high-frequency verifier queries stay allocation-free.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_num::Rat;

use super::CostClaimKind;
use super::expr::{CostExpr, CostMonomial, CostTerm, SizeVar};

/// Per-variable growth comparison of `target` against `derived` on one `SizeVar`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum VarDom {
    /// `target` fails to dominate `derived` on this variable.
    Fail,
    /// `target` has the exact same growth class as `derived` on this variable.
    Equal,
    /// `target` strictly dominates `derived` on this variable (`derived / target -> 0`).
    Strict,
}

fn poly_exp_for(list: &[(SizeVar, u16)], v: SizeVar) -> u16 {
    list.binary_search_by_key(&v, |&(sv, _)| sv)
        .map_or(0, |idx| list[idx].1)
}

/// Compares `target` vs `derived` growth on a single size variable `v`.
fn compare_var_growth(target: &CostMonomial, derived: &CostMonomial, v: SizeVar) -> VarDom {
    let mut t_exps = target.exps.iter().rev().filter(|e| e.var == v);
    let mut d_exps = derived.exps.iter().rev().filter(|e| e.var == v);
    loop {
        match (t_exps.next(), d_exps.next()) {
            (Some(_), None) => return VarDom::Strict,
            (None, Some(_)) => return VarDom::Fail,
            (Some(a), Some(b)) => match a
                .var_power
                .cmp(&b.var_power)
                .then_with(|| a.base.cmp(&b.base))
            {
                Ordering::Greater => return VarDom::Strict,
                Ordering::Less => return VarDom::Fail,
                Ordering::Equal => {}
            },
            (None, None) => break,
        }
    }
    let tp = poly_exp_for(&target.poly, v);
    let dp = poly_exp_for(&derived.poly, v);
    match tp.cmp(&dp) {
        Ordering::Greater => VarDom::Strict,
        Ordering::Less => VarDom::Fail,
        Ordering::Equal => {
            let tl = poly_exp_for(&target.logs, v);
            let dl = poly_exp_for(&derived.logs, v);
            match tl.cmp(&dl) {
                Ordering::Greater => VarDom::Strict,
                Ordering::Equal => VarDom::Equal,
                Ordering::Less => VarDom::Fail,
            }
        }
    }
}

/// Zero-allocation check: returns `true` iff `derived = O(target)` across all size variables.
#[must_use]
pub fn monomial_big_o_dominates(target: &CostMonomial, derived: &CostMonomial) -> bool {
    for &(v, _) in &derived.poly {
        if compare_var_growth(target, derived, v) == VarDom::Fail {
            return false;
        }
    }
    for &(v, _) in &derived.logs {
        if compare_var_growth(target, derived, v) == VarDom::Fail {
            return false;
        }
    }
    for ef in &derived.exps {
        if compare_var_growth(target, derived, ef.var) == VarDom::Fail {
            return false;
        }
    }
    true
}

/// Zero-allocation check: returns `true` iff `derived = o(target)` (strict dominance).
#[must_use]
pub fn monomial_little_o_dominates(target: &CostMonomial, derived: &CostMonomial) -> bool {
    if derived.is_const() {
        return !target.is_const();
    }
    let mut any_strict = false;
    for &(v, _) in &derived.poly {
        match compare_var_growth(target, derived, v) {
            VarDom::Fail => return false,
            VarDom::Strict => any_strict = true,
            VarDom::Equal => {}
        }
    }
    for &(v, _) in &derived.logs {
        match compare_var_growth(target, derived, v) {
            VarDom::Fail => return false,
            VarDom::Strict => any_strict = true,
            VarDom::Equal => {}
        }
    }
    for ef in &derived.exps {
        match compare_var_growth(target, derived, ef.var) {
            VarDom::Fail => return false,
            VarDom::Strict => any_strict = true,
            VarDom::Equal => {}
        }
    }
    any_strict
}

/// Zero-allocation check: returns `true` iff `derived = O(target)`.
#[must_use]
pub fn cost_big_o_dominates(target: &CostExpr, derived: &CostExpr) -> bool {
    match (target, derived) {
        (CostExpr::Unbounded, _) => true,
        (_, CostExpr::Unbounded) => false,
        (CostExpr::Sum(ts), CostExpr::Sum(ds)) => {
            if ds.is_empty() {
                return true;
            }
            if ts.is_empty() {
                return false;
            }
            ds.iter().all(|d| {
                ts.iter()
                    .any(|t| monomial_big_o_dominates(&t.monomial, &d.monomial))
            })
        }
    }
}

/// Zero-allocation check: returns `true` iff `derived = o(target)`.
#[must_use]
pub fn cost_little_o_dominates(target: &CostExpr, derived: &CostExpr) -> bool {
    match (target, derived) {
        (_, CostExpr::Unbounded) => false,
        (CostExpr::Unbounded, CostExpr::Sum(_)) => true,
        (CostExpr::Sum(ts), CostExpr::Sum(ds)) => {
            if ts.is_empty() {
                return false;
            }
            if ds.is_empty() {
                return true;
            }
            ds.iter().all(|d| {
                ts.iter()
                    .any(|t| monomial_little_o_dominates(&t.monomial, &d.monomial))
            })
        }
    }
}

/// Exact monomial-by-monomial check: returns `true` iff `target - derived >= 0`
/// holds over all non-negative integer size variable assignments.
#[must_use]
pub fn cost_at_most_dominates(target: &CostExpr, derived: &CostExpr) -> bool {
    let (CostExpr::Sum(ts), CostExpr::Sum(ds)) = (target, derived) else {
        return target.is_unbounded();
    };
    let (surplus, deficits) = split_surplus_deficits(ts, ds);
    if deficits.is_empty() {
        return true;
    }
    // Pure-polynomial same-support higher-degree surplus transfer (`n^2 >= n` for all `n >= 0`).
    discharge_deficits(surplus, deficits, |sm, dm| {
        !dm.poly.is_empty()
            && dm.logs.is_empty()
            && dm.exps.is_empty()
            && same_support_ge_poly(sm, dm)
    })
}

/// Exact surplus-accounting check that `depth_ub <= work_ub` over all positive
/// integer size assignments (`v >= 1`), deducting spent work budget so work
/// terms are never double-counted and coefficients are never ignored.
#[must_use]
pub(super) fn cost_depth_within_work(work_ub: &CostExpr, depth_ub: &CostExpr) -> bool {
    if cost_at_most_dominates(work_ub, depth_ub) {
        return true;
    }
    let (CostExpr::Sum(ws), CostExpr::Sum(ds)) = (work_ub, depth_ub) else {
        return false;
    };
    let (surplus, deficits) = split_surplus_deficits(ws, ds);
    discharge_deficits(surplus, deficits, monomial_pointwise_ge_pos)
}

type TermBudget<'a> = Vec<(&'a CostMonomial, Rat)>;

fn split_surplus_deficits<'a>(
    ts: &'a [CostTerm],
    ds: &'a [CostTerm],
) -> (TermBudget<'a>, TermBudget<'a>) {
    let mut surplus: Vec<(&'a CostMonomial, Rat)> = Vec::new();
    let mut deficits: Vec<(&'a CostMonomial, Rat)> = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < ts.len() && j < ds.len() {
        match ds[j].monomial.cmp(&ts[i].monomial) {
            Ordering::Less => {
                surplus.push((&ts[i].monomial, ts[i].coeff.clone()));
                i += 1;
            }
            Ordering::Greater => {
                deficits.push((&ds[j].monomial, ds[j].coeff.clone()));
                j += 1;
            }
            Ordering::Equal => {
                if ts[i].coeff > ds[j].coeff {
                    surplus.push((&ts[i].monomial, ts[i].coeff.sub(&ds[j].coeff)));
                } else if ds[j].coeff > ts[i].coeff {
                    deficits.push((&ds[j].monomial, ds[j].coeff.sub(&ts[i].coeff)));
                }
                i += 1;
                j += 1;
            }
        }
    }
    for t in &ts[i..] {
        surplus.push((&t.monomial, t.coeff.clone()));
    }
    for d in &ds[j..] {
        deficits.push((&d.monomial, d.coeff.clone()));
    }
    (surplus, deficits)
}

fn discharge_deficits(
    mut surplus: Vec<(&CostMonomial, Rat)>,
    deficits: Vec<(&CostMonomial, Rat)>,
    can_discharge: impl Fn(&CostMonomial, &CostMonomial) -> bool,
) -> bool {
    for (dm, mut need) in deficits.into_iter().rev() {
        for (sm, avail) in surplus.iter_mut().rev() {
            if !avail.is_positive() || !can_discharge(sm, dm) {
                continue;
            }
            if *avail >= need {
                *avail = avail.sub(&need);
                need = Rat::zero();
                break;
            }
            need = need.sub(avail);
            *avail = Rat::zero();
        }
        if need.is_positive() {
            return false;
        }
    }
    true
}

fn monomial_pointwise_ge_pos(sm: &CostMonomial, dm: &CostMonomial) -> bool {
    for &(v, _) in &sm.logs {
        if !var_pointwise_ge_pos(sm, dm, v) {
            return false;
        }
    }
    for &(v, _) in &dm.poly {
        if !var_pointwise_ge_pos(sm, dm, v) {
            return false;
        }
    }
    for &(v, _) in &dm.logs {
        if !var_pointwise_ge_pos(sm, dm, v) {
            return false;
        }
    }
    for ef in &dm.exps {
        if !var_pointwise_ge_pos(sm, dm, ef.var) {
            return false;
        }
    }
    true
}

fn var_pointwise_ge_pos(sm: &CostMonomial, dm: &CostMonomial, v: SizeVar) -> bool {
    let ls = poly_exp_for(&sm.logs, v);
    let ld = poly_exp_for(&dm.logs, v);
    if ls > 0 && ld == 0 {
        return false;
    }
    let Some(extra_exps) = match_exps_pointwise_ge(sm, dm, v) else {
        return false;
    };
    let eff_ps = u32::from(poly_exp_for(&sm.poly, v)).saturating_add(extra_exps);
    let pd = u32::from(poly_exp_for(&dm.poly, v));
    let extra_logs = u32::from(ld.saturating_sub(ls));
    eff_ps >= pd.saturating_add(extra_logs)
}

fn match_exps_pointwise_ge(sm: &CostMonomial, dm: &CostMonomial, v: SizeVar) -> Option<u32> {
    let mut used_mask: u64 = 0;
    let mut s_count: u32 = 0;
    for ef in &sm.exps {
        if ef.var == v {
            s_count += 1;
        }
    }
    let mut matched: u32 = 0;
    for ef_d in dm.exps.iter().filter(|e| e.var == v) {
        let mut found = false;
        for (idx, ef_s) in sm.exps.iter().enumerate() {
            if ef_s.var != v || (used_mask & (1u64 << idx)) != 0 {
                continue;
            }
            if ef_s.var_power >= ef_d.var_power && ef_s.base >= ef_d.base {
                used_mask |= 1u64 << idx;
                matched += 1;
                found = true;
                break;
            }
        }
        if !found {
            return None;
        }
    }
    Some(s_count.saturating_sub(matched))
}

fn same_support_ge_poly(higher: &CostMonomial, lower: &CostMonomial) -> bool {
    if !higher.logs.is_empty() || !higher.exps.is_empty() || higher.poly.len() != lower.poly.len() {
        return false;
    }
    higher
        .poly
        .iter()
        .zip(&lower.poly)
        .all(|(&(vh, ph), &(vl, pl))| vh == vl && ph >= pl)
}

/// Zero-allocation dominance query for `O`, `o`, and fast-path exact `atMost`
/// (exact monomial-by-monomial match with zero allocation when no surplus transfer is needed).
#[must_use]
pub fn check_claim_dominates_zero_alloc(
    bound: &CostExpr,
    kind: CostClaimKind,
    derived: &CostExpr,
) -> bool {
    match kind {
        CostClaimKind::BigO => cost_big_o_dominates(bound, derived),
        CostClaimKind::LittleO => cost_little_o_dominates(bound, derived),
        CostClaimKind::AtMost => {
            if exact_termwise_ge_zero_alloc(bound, derived) {
                true
            } else {
                cost_at_most_dominates(bound, derived)
            }
        }
    }
}

fn exact_termwise_ge_zero_alloc(target: &CostExpr, derived: &CostExpr) -> bool {
    let (CostExpr::Sum(ts), CostExpr::Sum(ds)) = (target, derived) else {
        return target.is_unbounded();
    };
    let (mut i, mut j) = (0, 0);
    while i < ts.len() && j < ds.len() {
        match ds[j].monomial.cmp(&ts[i].monomial) {
            Ordering::Less => i += 1,
            Ordering::Greater => return false,
            Ordering::Equal => {
                if ts[i].coeff < ds[j].coeff {
                    return false;
                }
                i += 1;
                j += 1;
            }
        }
    }
    j == ds.len()
}
