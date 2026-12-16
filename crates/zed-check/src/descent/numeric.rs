//! `zed-domains` relational numeric descent refutation solver backed by
//! `Interval`, `UtvpiSolver`, and `UtvpiConstraint`.

use zed_domains::{Bound, Interval, UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;

use crate::descent::numeric_expr::{AffineExpr, NumericGuard};
use crate::descent::{DescentOrigin, SizeRel};

/// Numeric context at one call site (parameter intervals + active guards + local defs).
pub(crate) struct NumericSiteCtx<'a> {
    pub(crate) param_names: &'a [SymId],
    pub(crate) param_intervals: &'a [Option<Interval>],
    pub(crate) local_defs: &'a [(SymId, AffineExpr)],
    pub(crate) guards: &'a [NumericGuard],
}

/// Outcome of solving a path's numeric constraints via `zed-domains`.
pub(crate) enum NumericSolveOutcome {
    /// Path is satisfiable; contains tightened bounds and solver context.
    Sat(SolvedNumericSite),
    /// Path is statically unreachable (`UtvpiSolution::Unsat` proved).
    Unsat,
    /// Domain solver refused (e.g. capacity limit); callers MUST treat the path
    /// conservatively as reachable and never drop recursive calls.
    Refused,
}

enum UtvpiOutcome {
    Sat(Vec<Interval>),
    Unsat,
    Refused,
}

/// Solved `zed-domains` numeric snapshot at one call site.
pub(crate) struct SolvedNumericSite {
    var_ids: FastHashMap<SymId, VarId>,
    base_constraints: Vec<UtvpiConstraint>,
    bounds: Vec<Interval>,
    div_sources: FastHashMap<SymId, (SymId, i64)>,
}

impl SolvedNumericSite {
    pub(crate) fn var_id(&self, sym: SymId) -> Option<VarId> {
        self.var_ids.get(&sym).copied()
    }

    pub(crate) fn var_count(&self) -> usize {
        self.bounds.len()
    }

    /// Returns the tightened finite lower bound of variable `sym`, if any.
    pub(crate) fn finite_lower_bound(&self, sym: SymId) -> Option<Int> {
        let lo = self
            .var_ids
            .get(&sym)
            .and_then(|vid| self.bounds.get(vid.0 as usize))
            .and_then(Interval::lo);
        match lo {
            Some(Bound::Finite(v)) => Some(v.clone()),
            _ => None,
        }
    }

    /// Proves whether `arg_expr` is strictly or weakly below formal parameter `param_sym`.
    ///
    /// When the destination parameter carries a finite type-level lower bound
    /// `dst_lo_param`, also requires `arg_expr >= dst_lo_param` so a call cannot
    /// step below the assumed well-founded floor (e.g. `n = 0 -> n - 1 = -1`).
    pub(crate) fn prove_param_relation(
        &self,
        param_sym: SymId,
        arg_expr: &AffineExpr,
        dst_lo_param: Option<&Int>,
    ) -> Option<(SizeRel, DescentOrigin)> {
        let _lo = self.finite_lower_bound(param_sym)?;
        let param_var = *self.var_ids.get(&param_sym)?;

        if let AffineExpr::IntDiv { var, divisor } = arg_expr {
            return self.prove_div_relation(param_var, *var, *divisor, dst_lo_param);
        }
        if let AffineExpr::VarOffset { var, offset } = arg_expr
            && offset.is_zero()
            && let Some(&(src_var, divisor)) = self.div_sources.get(var)
        {
            return self.prove_div_relation(param_var, src_var, divisor, dst_lo_param);
        }

        let arg_var = VarId(self.bounds.len() as u32);
        let mut extra = Vec::new();
        if !self.encode_single_var_eq(arg_var, arg_expr, &mut extra) {
            return None;
        }
        if let Some(floor) = dst_lo_param
            && !self.is_refuted(
                &extra,
                UtvpiConstraint::upper(arg_var, floor.sub(&Int::one())),
            )
        {
            return None;
        }
        if self.is_refuted(
            &extra,
            UtvpiConstraint::diff(param_var, arg_var, Int::zero()),
        ) {
            return Some((SizeRel::Strict, DescentOrigin::NumericDiff));
        }
        if self.is_refuted(
            &extra,
            UtvpiConstraint::diff(param_var, arg_var, Int::from(-1)),
        ) {
            return Some((SizeRel::Weak, DescentOrigin::NumericDiff));
        }
        None
    }

    pub(crate) fn prove_div_relation(
        &self,
        param_var: VarId,
        src_sym: SymId,
        divisor: i64,
        dst_lo_param: Option<&Int>,
    ) -> Option<(SizeRel, DescentOrigin)> {
        if divisor < 2 || dst_lo_param.is_some_and(|floor| *floor > Int::zero()) {
            return None;
        }
        let src_var = *self.var_ids.get(&src_sym)?;
        let src_le_param = src_var == param_var
            || self.is_refuted(
                &[],
                UtvpiConstraint::diff(param_var, src_var, Int::from(-1)),
            );
        if !src_le_param {
            return None;
        }
        let Some(Bound::Finite(src_lo)) =
            self.bounds.get(src_var.0 as usize).and_then(Interval::lo)
        else {
            return None;
        };
        if *src_lo >= Int::one() {
            Some((SizeRel::Strict, DescentOrigin::NumericDiv(divisor)))
        } else if *src_lo >= Int::zero() {
            Some((SizeRel::Weak, DescentOrigin::NumericDiv(divisor)))
        } else {
            None
        }
    }

    pub(crate) fn encode_single_var_eq(
        &self,
        dst: VarId,
        expr: &AffineExpr,
        out: &mut Vec<UtvpiConstraint>,
    ) -> bool {
        match expr {
            AffineExpr::Const(c) => {
                out.push(UtvpiConstraint::lower(dst, c.clone()));
                out.push(UtvpiConstraint::upper(dst, c.clone()));
                true
            }
            AffineExpr::VarOffset { var, offset } => {
                let Some(&v) = self.var_ids.get(var) else {
                    return false;
                };
                out.push(UtvpiConstraint::diff(dst, v, offset.clone()));
                out.push(UtvpiConstraint::diff(v, dst, offset.neg()));
                true
            }
            _ => false,
        }
    }

    pub(crate) fn diff_upper(&self, a: VarId, b: VarId) -> Option<Int> {
        if a == b {
            return Some(Int::zero());
        }
        if self.is_refuted(&[], UtvpiConstraint::diff(b, a, Int::zero())) {
            Some(Int::from(-1))
        } else if self.is_refuted(&[], UtvpiConstraint::diff(b, a, Int::from(-1))) {
            Some(Int::zero())
        } else {
            None
        }
    }

    pub(crate) fn is_refuted(
        &self,
        extra: &[UtvpiConstraint],
        negated_claim: UtvpiConstraint,
    ) -> bool {
        let mut max_id = self.bounds.len();
        for c in extra.iter().chain(std::iter::once(&negated_claim)) {
            max_id = max_id.max(max_var_in_constraint(c) + 1);
        }
        let mut solver = UtvpiSolver::new(max_id);
        let all_added = self
            .base_constraints
            .iter()
            .chain(extra.iter())
            .chain(std::iter::once(&negated_claim))
            .all(|c| solver.add(c.clone()).is_ok());
        all_added && matches!(solver.solve(), Ok(UtvpiSolution::Unsat))
    }
}

fn max_var_in_constraint(c: &UtvpiConstraint) -> usize {
    match c {
        UtvpiConstraint::Diff { x, y, .. }
        | UtvpiConstraint::Sum { x, y, .. }
        | UtvpiConstraint::NegSum { x, y, .. } => (x.0.max(y.0)) as usize,
        UtvpiConstraint::Upper { var, .. } | UtvpiConstraint::Lower { var, .. } => var.0 as usize,
    }
}

/// Solves parameter intervals, local affine definitions, and path guards via
/// `zed_domains::UtvpiSolver` (plus `NeConst` boundary tightening).
///
/// Distinguishes genuine static unreachability (`Unsat`) from domain-solver
/// refusal (`Refused`) so callers never drop calls when a domain limit hits.
pub(crate) fn solve_numeric_site(ctx: &NumericSiteCtx<'_>) -> NumericSolveOutcome {
    solve_numeric_site_with_min_vars(ctx, 0)
}

fn solve_numeric_site_with_min_vars(
    ctx: &NumericSiteCtx<'_>,
    min_var_count: usize,
) -> NumericSolveOutcome {
    let mut var_ids: FastHashMap<SymId, VarId> = FastHashMap::default();
    let mut constraints: Vec<UtvpiConstraint> = Vec::new();
    let mut ne_consts: Vec<(VarId, Int)> = Vec::new();
    let mut div_sources: FastHashMap<SymId, (SymId, i64)> = FastHashMap::default();

    for (i, &sym) in ctx.param_names.iter().enumerate() {
        let Some(iv) = ctx.param_intervals.get(i).and_then(|o| o.as_ref()) else {
            continue;
        };
        let vid = VarId(var_ids.len() as u32);
        var_ids.insert(sym, vid);
        push_interval_bounds(vid, iv, &mut constraints);
    }
    for (sym, expr) in ctx.local_defs {
        let next_id = VarId(var_ids.len() as u32);
        let vid = *var_ids.entry(*sym).or_insert(next_id);
        match expr {
            AffineExpr::Const(c) => {
                constraints.push(UtvpiConstraint::lower(vid, c.clone()));
                constraints.push(UtvpiConstraint::upper(vid, c.clone()));
            }
            AffineExpr::VarOffset { var, offset } => {
                if let Some(&src) = var_ids.get(var) {
                    constraints.push(UtvpiConstraint::diff(vid, src, offset.clone()));
                    constraints.push(UtvpiConstraint::diff(src, vid, offset.neg()));
                }
            }
            AffineExpr::IntDiv { var, divisor } => {
                div_sources.insert(*sym, (*var, *divisor));
            }
            _ => {}
        }
    }
    for g in ctx.guards {
        encode_guard(g, &var_ids, &mut constraints, &mut ne_consts);
    }

    let var_count = var_ids.len().max(min_var_count);
    if var_count == 0 {
        return NumericSolveOutcome::Sat(SolvedNumericSite {
            var_ids,
            base_constraints: constraints,
            bounds: Vec::new(),
            div_sources,
        });
    }

    let mut seen: FastHashSet<UtvpiConstraint> = constraints.iter().cloned().collect();
    let mut bounds = Vec::new();
    for iter in 0..=3 {
        match solve_utvpi_bounds(var_count, &constraints) {
            UtvpiOutcome::Sat(b) => bounds = b,
            UtvpiOutcome::Unsat => return NumericSolveOutcome::Unsat,
            UtvpiOutcome::Refused => return NumericSolveOutcome::Refused,
        }
        if iter == 3
            || !tighten_ne_and_div(
                &var_ids,
                &ne_consts,
                &div_sources,
                &bounds,
                &mut constraints,
                &mut seen,
            )
        {
            break;
        }
    }
    NumericSolveOutcome::Sat(SolvedNumericSite {
        var_ids,
        base_constraints: constraints,
        bounds,
        div_sources,
    })
}

fn tighten_ne_and_div(
    var_ids: &FastHashMap<SymId, VarId>,
    ne_consts: &[(VarId, Int)],
    div_sources: &FastHashMap<SymId, (SymId, i64)>,
    bounds: &[Interval],
    constraints: &mut Vec<UtvpiConstraint>,
    seen: &mut FastHashSet<UtvpiConstraint>,
) -> bool {
    let mut added = false;
    for (vid, val) in ne_consts {
        if let Some(iv) = bounds.get(vid.0 as usize) {
            if iv.lo() == Some(&Bound::Finite(val.clone())) {
                push_unique(
                    constraints,
                    seen,
                    UtvpiConstraint::lower(*vid, val.add(&Int::one())),
                    &mut added,
                );
            }
            if iv.hi() == Some(&Bound::Finite(val.clone())) {
                push_unique(
                    constraints,
                    seen,
                    UtvpiConstraint::upper(*vid, val.sub(&Int::one())),
                    &mut added,
                );
            }
        }
    }
    for (&dst_sym, &(src_sym, _)) in div_sources {
        if let (Some(&dv), Some(&sv)) = (var_ids.get(&dst_sym), var_ids.get(&src_sym))
            && let Some(Bound::Finite(lo)) = bounds.get(sv.0 as usize).and_then(Interval::lo)
            && *lo >= Int::zero()
        {
            let step = if *lo >= Int::one() { -1 } else { 0 };
            push_unique(
                constraints,
                seen,
                UtvpiConstraint::lower(dv, Int::zero()),
                &mut added,
            );
            push_unique(
                constraints,
                seen,
                UtvpiConstraint::diff(dv, sv, Int::from(step)),
                &mut added,
            );
        }
    }
    added
}

fn push_unique(
    constraints: &mut Vec<UtvpiConstraint>,
    seen: &mut FastHashSet<UtvpiConstraint>,
    c: UtvpiConstraint,
    added: &mut bool,
) {
    if seen.insert(c.clone()) {
        constraints.push(c);
        *added = true;
    }
}

fn solve_utvpi_bounds(var_count: usize, constraints: &[UtvpiConstraint]) -> UtvpiOutcome {
    let mut solver = UtvpiSolver::new(var_count);
    for c in constraints {
        if solver.add(c.clone()).is_err() {
            return UtvpiOutcome::Refused;
        }
    }
    match solver.solve() {
        Ok(UtvpiSolution::Sat { bounds, .. }) => UtvpiOutcome::Sat(bounds),
        Ok(UtvpiSolution::Unsat) => UtvpiOutcome::Unsat,
        Err(_) => UtvpiOutcome::Refused,
    }
}

fn push_interval_bounds(vid: VarId, iv: &Interval, out: &mut Vec<UtvpiConstraint>) {
    if let Some(Bound::Finite(lo)) = iv.lo() {
        out.push(UtvpiConstraint::lower(vid, lo.clone()));
    }
    if let Some(Bound::Finite(hi)) = iv.hi() {
        out.push(UtvpiConstraint::upper(vid, hi.clone()));
    }
}

fn encode_guard(
    g: &NumericGuard,
    var_ids: &FastHashMap<SymId, VarId>,
    out: &mut Vec<UtvpiConstraint>,
    ne_consts: &mut Vec<(VarId, Int)>,
) {
    match g {
        NumericGuard::Lower { var, bound } => {
            if let Some(&v) = var_ids.get(var) {
                out.push(UtvpiConstraint::lower(v, bound.clone()));
            }
        }
        NumericGuard::Upper { var, bound } => {
            if let Some(&v) = var_ids.get(var) {
                out.push(UtvpiConstraint::upper(v, bound.clone()));
            }
        }
        NumericGuard::NeConst { var, val } => {
            if let Some(&v) = var_ids.get(var) {
                ne_consts.push((v, val.clone()));
            }
        }
        NumericGuard::Diff { lhs, rhs, bound } => {
            if let (Some(&l), Some(&r)) = (var_ids.get(lhs), var_ids.get(rhs)) {
                out.push(UtvpiConstraint::diff(l, r, bound.clone()));
            }
        }
        NumericGuard::SumUpper { lhs, rhs, bound } => {
            if let (Some(&l), Some(&r)) = (var_ids.get(lhs), var_ids.get(rhs)) {
                out.push(UtvpiConstraint::sum(l, r, bound.clone()));
            }
        }
        NumericGuard::SumLower { lhs, rhs, bound } => {
            if let (Some(&l), Some(&r)) = (var_ids.get(lhs), var_ids.get(rhs)) {
                out.push(UtvpiConstraint::neg_sum(l, r, bound.clone()));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utvpi_refusal_is_never_conflated_with_unsat() {
        let sat = solve_utvpi_bounds(1, &[UtvpiConstraint::lower(VarId(0), Int::zero())]);
        assert!(matches!(sat, UtvpiOutcome::Sat(_)));
        let unsat = solve_utvpi_bounds(
            1,
            &[
                UtvpiConstraint::lower(VarId(0), Int::one()),
                UtvpiConstraint::upper(VarId(0), Int::zero()),
            ],
        );
        assert!(matches!(unsat, UtvpiOutcome::Unsat));

        let oob = solve_utvpi_bounds(1, &[UtvpiConstraint::lower(VarId(4), Int::zero())]);
        assert!(matches!(oob, UtvpiOutcome::Refused));

        let too_many = (u32::MAX as usize) / 2 + 1;
        let cap = solve_utvpi_bounds(too_many, &[]);
        assert!(matches!(cap, UtvpiOutcome::Refused));

        let ctx = NumericSiteCtx {
            param_names: &[],
            param_intervals: &[],
            local_defs: &[],
            guards: &[],
        };
        let site = solve_numeric_site_with_min_vars(&ctx, too_many);
        assert!(matches!(site, NumericSolveOutcome::Refused));
    }
}
