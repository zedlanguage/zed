//! Sound multi-variable asymptotic (`O`, `o`) and exact (`atMost`) dominance
//! checks for `zed-check::cost_check`, matching `zed-verify::cost_cert::dominance`.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_num::Rat;

use super::expr::{CostExpr, CostMonomial, SizeVar};

/// Multi-variable Big-O dominance `derived = O(target)` on one monomial pair.
#[must_use]
pub fn monomial_big_o_dominates(target: &CostMonomial, derived: &CostMonomial) -> bool {
    for &(v, _) in &derived.poly {
        if var_dom(target, derived, v) == 0 {
            return false;
        }
    }
    for &(v, _) in &derived.logs {
        if var_dom(target, derived, v) == 0 {
            return false;
        }
    }
    for ef in &derived.exps {
        if var_dom(target, derived, ef.var) == 0 {
            return false;
        }
    }
    true
}

/// Multi-variable strict Little-o dominance `derived = o(target)` on one monomial pair.
#[must_use]
pub fn monomial_little_o_dominates(target: &CostMonomial, derived: &CostMonomial) -> bool {
    if derived.is_const() {
        return !target.is_const();
    }
    let mut strict = false;
    for &(v, _) in &derived.poly {
        match var_dom(target, derived, v) {
            0 => return false,
            2 => strict = true,
            _ => {}
        }
    }
    for &(v, _) in &derived.logs {
        match var_dom(target, derived, v) {
            0 => return false,
            2 => strict = true,
            _ => {}
        }
    }
    for ef in &derived.exps {
        match var_dom(target, derived, ef.var) {
            0 => return false,
            2 => strict = true,
            _ => {}
        }
    }
    strict
}

/// Returns `0` = Fail, `1` = Equal, `2` = Strict.
fn var_dom(target: &CostMonomial, derived: &CostMonomial, v: SizeVar) -> u8 {
    let mut t_exps = target.exps.iter().rev().filter(|e| e.var == v);
    let mut d_exps = derived.exps.iter().rev().filter(|e| e.var == v);
    loop {
        match (t_exps.next(), d_exps.next()) {
            (Some(_), None) => return 2,
            (None, Some(_)) => return 0,
            (Some(a), Some(b)) => match a
                .var_power
                .cmp(&b.var_power)
                .then_with(|| a.base.cmp(&b.base))
            {
                Ordering::Greater => return 2,
                Ordering::Less => return 0,
                Ordering::Equal => {}
            },
            (None, None) => break,
        }
    }
    let tp = target
        .poly
        .binary_search_by_key(&v, |&(sv, _)| sv)
        .map_or(0, |i| target.poly[i].1);
    let dp = derived
        .poly
        .binary_search_by_key(&v, |&(sv, _)| sv)
        .map_or(0, |i| derived.poly[i].1);
    match tp.cmp(&dp) {
        Ordering::Greater => 2,
        Ordering::Less => 0,
        Ordering::Equal => {
            let tl = target
                .logs
                .binary_search_by_key(&v, |&(sv, _)| sv)
                .map_or(0, |i| target.logs[i].1);
            let dl = derived
                .logs
                .binary_search_by_key(&v, |&(sv, _)| sv)
                .map_or(0, |i| derived.logs[i].1);
            match tl.cmp(&dl) {
                Ordering::Greater => 2,
                Ordering::Equal => 1,
                Ordering::Less => 0,
            }
        }
    }
}

/// Checks `derived = O(target)`.
#[must_use]
pub fn big_o_dominates(target: &CostExpr, derived: &CostExpr) -> bool {
    match (target, derived) {
        (CostExpr::Unbounded, _) => true,
        (_, CostExpr::Unbounded) => false,
        (CostExpr::Sum(ts), CostExpr::Sum(ds)) => {
            ds.is_empty()
                || (!ts.is_empty()
                    && ds.iter().all(|d| {
                        ts.iter()
                            .any(|t| monomial_big_o_dominates(&t.monomial, &d.monomial))
                    }))
        }
    }
}

/// Checks `derived = o(target)`.
#[must_use]
pub fn little_o_dominates(target: &CostExpr, derived: &CostExpr) -> bool {
    match (target, derived) {
        (_, CostExpr::Unbounded) => false,
        (CostExpr::Unbounded, CostExpr::Sum(_)) => true,
        (CostExpr::Sum(ts), CostExpr::Sum(ds)) => {
            !ts.is_empty()
                && (ds.is_empty()
                    || ds.iter().all(|d| {
                        ts.iter()
                            .any(|t| monomial_little_o_dominates(&t.monomial, &d.monomial))
                    }))
        }
    }
}

/// Checks exact `target - derived >= 0` over non-negative integer size assignments.
#[must_use]
pub fn at_most_dominates(target: &CostExpr, derived: &CostExpr) -> bool {
    let (CostExpr::Sum(ts), CostExpr::Sum(ds)) = (target, derived) else {
        return target.is_unbounded();
    };
    let mut surplus: Vec<(&CostMonomial, Rat)> = Vec::new();
    let mut deficits: Vec<(&CostMonomial, Rat)> = Vec::new();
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
    discharge_poly_deficits(&mut surplus, deficits)
}

fn discharge_poly_deficits(
    surplus: &mut [(&CostMonomial, Rat)],
    deficits: Vec<(&CostMonomial, Rat)>,
) -> bool {
    for (dm, mut need) in deficits {
        if dm.poly.is_empty() || !dm.logs.is_empty() || !dm.exps.is_empty() {
            return false;
        }
        for (sm, avail) in surplus.iter_mut() {
            if !avail.is_positive()
                || !sm.logs.is_empty()
                || !sm.exps.is_empty()
                || sm.poly.len() != dm.poly.len()
                || !sm
                    .poly
                    .iter()
                    .zip(&dm.poly)
                    .all(|(&(vh, ph), &(vl, pl))| vh == vl && ph >= pl)
            {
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

pub(super) fn expr_may_early_return_without_self(
    ast: &zed_syntax::ast::AstArena,
    eid: zed_syntax::ast::ExprId,
    memo: &zed_hash::FastHashMap<zed_syntax::ast::ExprId, bool>,
) -> bool {
    use zed_syntax::ast::{Expr, ExprId, Stmt};
    let get = |id: ExprId| memo.get(&id).copied().unwrap_or(true);
    let has_ret = |id: ExprId| {
        get(id)
            && matches!(ast.expr(id), Some(Expr::Block { stmts, .. })
                if stmts.iter().any(|&s| matches!(ast.stmt(s), Some(Stmt::Return(_)))))
    };
    match ast.expr(eid) {
        Some(Expr::If {
            cond,
            then_branch,
            else_branch,
        }) if get(*cond) => has_ret(*then_branch) || else_branch.is_some_and(has_ret),
        Some(Expr::Match { scrutinee, arms }) if get(*scrutinee) => {
            arms.iter().any(|a| has_ret(a.body))
        }
        _ => false,
    }
}
