//! Active-variable UTVPI and acyclic-linear solver phases for [`super::unify`].

#![forbid(unsafe_code)]

use zed_ds::UnionFind;
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::{Int, Rat};

use crate::acyclic_lin::{AcyclicLinearSolver, LinearSolution, tighten_unary};
use crate::bound::Bound;
use crate::constraint::{CmpOp, LinearConstraint, LinearTerm, UtvpiConstraint, VarId};
use crate::interval::Interval;
use crate::refusal::DomainRefusal;
use crate::utvpi::{UtvpiSolution, UtvpiSolver};

use super::expr::AffineSize;
use super::{ShapeError, ShapeProofObligation, ShapeWitness, SizeVarId};

/// Divides an affine equality `Σ c_i v_i + c_0 == 0` by `g = gcd(|c_i|)`.
/// If `g > 1` does not divide `c_0`, returns `Err(ShapeError::UnsatConstraints)`.
pub(super) fn gcd_normalize_eq(eq: &AffineSize) -> Result<AffineSize, ShapeError> {
    if eq.terms.len() < 2 {
        return Ok(eq.clone());
    }
    let mut g = eq.terms[0].1.abs();
    for (_, c) in &eq.terms[1..] {
        g = g.gcd(&c.abs());
        if g == Int::one() {
            return Ok(eq.clone());
        }
    }
    if let Ok(rem) = eq.constant.rem_euclid(&g)
        && !rem.is_zero()
    {
        return Err(unsat_err(
            format!("no integer solution for `{eq} == 0` (gcd {g} does not divide constant)"),
            format!("integer divisibility contradiction in `{eq} == 0`"),
        ));
    }
    let new_const = eq.constant.div_floor(&g).unwrap_or(Int::zero());
    let mut terms = Vec::with_capacity(eq.terms.len());
    for (v, c) in &eq.terms {
        terms.push((*v, c.div_floor(&g).unwrap_or(Int::zero())));
    }
    Ok(AffineSize::new(new_const, terms))
}

pub(super) fn solve_active_constraints(
    bounds: &mut [Interval],
    eqs: &[AffineSize],
    ineqs: &[(AffineSize, CmpOp)],
) -> Result<bool, ShapeError> {
    let mut local_of: FastHashMap<SizeVarId, VarId> = FastHashMap::default();
    let mut global_of: Vec<SizeVarId> = Vec::new();
    let mut intern_var = |v: SizeVarId| {
        local_of.entry(v).or_insert_with(|| {
            let id = VarId(u32::try_from(global_of.len()).unwrap_or(u32::MAX));
            global_of.push(v);
            id
        });
    };
    for eq in eqs {
        for (v, _) in &eq.terms {
            intern_var(*v);
        }
    }
    for (ex, _) in ineqs {
        for (v, _) in &ex.terms {
            intern_var(*v);
        }
    }
    let (has_utvpi, mut narrowed) = run_utvpi_phase(bounds, &local_of, &global_of, eqs, ineqs)?;
    let lin_narrowed = run_acyclic_linear_phase(bounds, &local_of, &global_of, eqs, ineqs)?;
    narrowed |= lin_narrowed;
    if has_utvpi && lin_narrowed {
        let (_, u2) = run_utvpi_phase(bounds, &local_of, &global_of, eqs, ineqs)?;
        narrowed |= u2;
    }
    Ok(narrowed)
}

fn run_utvpi_phase(
    bounds: &mut [Interval],
    local_of: &FastHashMap<SizeVarId, VarId>,
    global_of: &[SizeVarId],
    eqs: &[AffineSize],
    ineqs: &[(AffineSize, CmpOp)],
) -> Result<(bool, bool), ShapeError> {
    let mut utvpi = UtvpiSolver::new(global_of.len());
    let mut has_utvpi = false;
    for (idx, &gv) in global_of.iter().enumerate() {
        let lv = VarId(u32::try_from(idx).unwrap_or(u32::MAX));
        if let Some(Bound::Finite(lo)) = bounds[gv.0 as usize].lo() {
            let _ = utvpi.add(UtvpiConstraint::lower(lv, lo.clone()));
        }
        if let Some(Bound::Finite(hi)) = bounds[gv.0 as usize].hi() {
            let _ = utvpi.add(UtvpiConstraint::upper(lv, hi.clone()));
        }
    }
    for eq in eqs {
        if push_utvpi_constraint(&mut utvpi, local_of, eq, CmpOp::Eq) {
            has_utvpi = true;
        }
    }
    for (ex, op) in ineqs {
        if push_utvpi_constraint(&mut utvpi, local_of, ex, *op) {
            has_utvpi = true;
        }
    }
    if !has_utvpi {
        return Ok((false, false));
    }
    match utvpi.solve() {
        Ok(UtvpiSolution::Unsat) => Err(unsat_err(
            "UTVPI size constraints are unsatisfiable",
            "affine 2-variable shape constraints have no non-negative integer solution",
        )),
        Ok(UtvpiSolution::Sat {
            bounds: u_bounds, ..
        }) => {
            let mut narrowed = false;
            for (idx, &gv) in global_of.iter().enumerate() {
                let next = bounds[gv.0 as usize].meet(&u_bounds[idx]);
                if next != bounds[gv.0 as usize] {
                    bounds[gv.0 as usize] = next;
                    narrowed = true;
                }
            }
            Ok((true, narrowed))
        }
        Err(r) => Err(refusal_err(r, "UTVPI size system exceeded solver bounds")),
    }
}

fn mark_mixed_linear_components(
    var_count: usize,
    local_of: &FastHashMap<SizeVarId, VarId>,
    eqs: &[AffineSize],
    ineqs: &[(AffineSize, CmpOp)],
) -> (UnionFind, Vec<bool>) {
    let mut uf = UnionFind::with_len(var_count);
    let mut connect = |expr: &AffineSize| {
        if let Some((first, _)) = expr.terms.first()
            && let Some(&r0) = local_of.get(first)
        {
            for (v, _) in &expr.terms[1..] {
                if let Some(&rv) = local_of.get(v) {
                    let _ = uf.union(r0.0, rv.0);
                }
            }
        }
    };
    for eq in eqs {
        connect(eq);
    }
    for (ex, op) in ineqs {
        if *op != CmpOp::Ne {
            connect(ex);
        }
    }
    let mut mixed = vec![false; var_count];
    let mut mark_if_non_utvpi = |expr: &AffineSize, op: CmpOp| {
        if op != CmpOp::Ne
            && expr.terms.len() >= 2
            && !is_utvpi_constraint(expr, op)
            && let Some((first, _)) = expr.terms.first()
            && let Some(&lv) = local_of.get(first)
        {
            let root = uf.find(lv.0) as usize;
            mixed[root] = true;
        }
    };
    for eq in eqs {
        mark_if_non_utvpi(eq, CmpOp::Eq);
    }
    for (ex, op) in ineqs {
        mark_if_non_utvpi(ex, *op);
    }
    (uf, mixed)
}

fn run_acyclic_linear_phase(
    bounds: &mut [Interval],
    local_of: &FastHashMap<SizeVarId, VarId>,
    global_of: &[SizeVarId],
    eqs: &[AffineSize],
    ineqs: &[(AffineSize, CmpOp)],
) -> Result<bool, ShapeError> {
    let (mut uf, mixed) = mark_mixed_linear_components(global_of.len(), local_of, eqs, ineqs);
    if !mixed.iter().any(|&m| m) {
        return Ok(false);
    }
    let active_bounds: Vec<Interval> = global_of
        .iter()
        .map(|gv| bounds[gv.0 as usize].clone())
        .collect();
    let mut lin = AcyclicLinearSolver::with_bounds(active_bounds);
    let mut in_mixed = |expr: &AffineSize| {
        expr.terms
            .first()
            .and_then(|(v, _)| local_of.get(v))
            .is_some_and(|lv| mixed[uf.find(lv.0) as usize])
    };
    for eq in eqs {
        if !in_mixed(eq) {
            continue;
        }
        let _ = lin.add(to_linear_constraint(local_of, eq, CmpOp::Eq));
    }
    for (ex, op) in ineqs {
        if !in_mixed(ex) {
            continue;
        }
        let _ = lin.add(to_linear_constraint(local_of, ex, *op));
    }
    match lin.solve() {
        Ok(LinearSolution::Unsat) => Err(unsat_err(
            "linear shape constraints have no integer solution",
            "affine tensor shape constraints are unsatisfiable over `int[0..]`",
        )),
        Ok(LinearSolution::Narrowed { bounds: lin_bounds }) => {
            let mut narrowed = false;
            for (idx, &gv) in global_of.iter().enumerate() {
                let next = bounds[gv.0 as usize].meet(&lin_bounds[idx]);
                if next != bounds[gv.0 as usize] {
                    bounds[gv.0 as usize] = next;
                    narrowed = true;
                }
            }
            Ok(narrowed)
        }
        Err(refusal) => Err(refusal_err(
            refusal,
            "coupled cyclic tensor size constraints require an explicit proof obligation",
        )),
    }
}

fn unsat_err(witness: impl Into<String>, detail: impl Into<String>) -> ShapeError {
    ShapeError::UnsatConstraints {
        witness: ShapeWitness::constant(witness),
        detail: detail.into(),
    }
}

fn refusal_err(refusal: DomainRefusal, obligation: &str) -> ShapeError {
    ShapeError::StructuralRefusal {
        obligation: Box::new(ShapeProofObligation::from_refusal(refusal, obligation)),
    }
}

fn is_utvpi_constraint(expr: &AffineSize, op: CmpOp) -> bool {
    if expr.terms.len() != 2 || op == CmpOp::Ne {
        return false;
    }
    let one = Int::one();
    let neg_one = one.neg();
    let c0 = &expr.terms[0].1;
    let c1 = &expr.terms[1].1;
    (*c0 == one || *c0 == neg_one) && (*c1 == one || *c1 == neg_one)
}

fn push_utvpi_constraint(
    utvpi: &mut UtvpiSolver,
    local_of: &FastHashMap<SizeVarId, VarId>,
    expr: &AffineSize,
    op: CmpOp,
) -> bool {
    if !is_utvpi_constraint(expr, op) {
        return false;
    }
    let ((v0, c0), (v1, c1)) = (&expr.terms[0], &expr.terms[1]);
    let one = Int::one();
    let x = local_of.get(v0).copied().unwrap_or(VarId(0));
    let y = local_of.get(v1).copied().unwrap_or(VarId(0));
    let rhs = expr.constant.neg();
    match op {
        CmpOp::Le => push_utvpi_le(utvpi, x, *c0 == one, y, *c1 == one, rhs),
        CmpOp::Lt => push_utvpi_le(utvpi, x, *c0 == one, y, *c1 == one, rhs.sub(&one)),
        CmpOp::Ge => push_utvpi_le(utvpi, x, *c0 != one, y, *c1 != one, rhs.neg()),
        CmpOp::Gt => push_utvpi_le(utvpi, x, *c0 != one, y, *c1 != one, rhs.neg().sub(&one)),
        CmpOp::Eq | CmpOp::Ne => {
            push_utvpi_le(utvpi, x, *c0 == one, y, *c1 == one, rhs.clone());
            push_utvpi_le(utvpi, x, *c0 != one, y, *c1 != one, rhs.neg());
        }
    }
    true
}

fn push_utvpi_le(
    utvpi: &mut UtvpiSolver,
    x: VarId,
    x_pos: bool,
    y: VarId,
    y_pos: bool,
    bound: Int,
) {
    let c = match (x_pos, y_pos) {
        (true, true) => UtvpiConstraint::sum(x, y, bound),
        (true, false) => UtvpiConstraint::diff(x, y, bound),
        (false, true) => UtvpiConstraint::diff(y, x, bound),
        (false, false) => UtvpiConstraint::neg_sum(x, y, bound),
    };
    let _ = utvpi.add(c);
}

fn to_linear_constraint(
    local_of: &FastHashMap<SizeVarId, VarId>,
    expr: &AffineSize,
    op: CmpOp,
) -> LinearConstraint {
    let mut terms = Vec::with_capacity(expr.terms.len());
    for (v, c) in &expr.terms {
        let var = local_of.get(v).copied().unwrap_or(VarId(0));
        terms.push(LinearTerm {
            var,
            coeff: Rat::from_int(c.clone()),
        });
    }
    LinearConstraint::new(terms, op, Rat::from_int(expr.constant.neg()))
}

/// Absorbs constant (`0`-term) and unary (`1`-term) affine inequalities into
/// `bounds`, returning `(absorbed, bounds_changed)`.
///
/// Constant contradictions and empty unary domains fail immediately with
/// [`ShapeError::UnsatConstraints`]. Non-endpoint disequalities (`v != c` with
/// `c` strictly inside `bounds[v]`) remain active (`absorbed = false`) so later
/// singleton narrowing still checks them.
pub(super) fn handle_collapsed_ineq(
    bounds: &mut [Interval],
    expr: &AffineSize,
    op: CmpOp,
) -> Result<(bool, bool), ShapeError> {
    match expr.terms.as_slice() {
        [] => {
            if eval_cmp_zero(&expr.constant, op) {
                Ok((true, false))
            } else {
                Err(unsat_err(
                    format!(
                        "contradictory size inequality `{} {:?} 0`",
                        expr.constant, op
                    ),
                    format!("size inequality `{expr} {op:?} 0` is false"),
                ))
            }
        }
        [(v, c)] => {
            let idx = v.0 as usize;
            let prev = bounds[idx].clone();
            let coeff = Rat::from_int(c.clone());
            let rhs = Rat::from_int(expr.constant.neg());
            let term = LinearTerm {
                var: VarId(v.0),
                coeff: coeff.clone(),
            };
            if !tighten_unary(bounds, &term, op, &rhs) {
                return Err(unsat_err(
                    format!("unsatisfiable unary size inequality `{expr} {op:?} 0`"),
                    format!("size variable `{v}` has empty domain under `{expr} {op:?} 0`"),
                ));
            }
            let changed = bounds[idx] != prev;
            let absorbed = if op == CmpOp::Ne {
                rhs.div(&coeff)
                    .ok()
                    .is_none_or(|r| !r.is_integer() || !bounds[idx].contains(&r.floor()))
            } else {
                true
            };
            Ok((absorbed, changed))
        }
        _ => Ok((false, false)),
    }
}

fn normalize_primitive_affine(expr: &AffineSize) -> AffineSize {
    let mut g = expr.constant.abs();
    for (_, c) in &expr.terms {
        g = g.gcd(&c.abs());
    }
    if g.is_zero() {
        return AffineSize::zero();
    }
    let flip = expr.terms.first().is_some_and(|(_, c)| *c < Int::zero());
    let mut new_const = expr.constant.div_floor(&g).unwrap_or(Int::zero());
    if flip {
        new_const = new_const.neg();
    }
    let mut terms = Vec::with_capacity(expr.terms.len());
    for (v, c) in &expr.terms {
        let mut nc = c.div_floor(&g).unwrap_or(Int::zero());
        if flip {
            nc = nc.neg();
        }
        terms.push((*v, nc));
    }
    AffineSize::new(new_const, terms)
}

pub(super) fn verify_solved_singletons(
    bounds: &[Interval],
    equalities: &[AffineSize],
    inequalities: &[(AffineSize, CmpOp)],
) -> Result<(), ShapeError> {
    for eq in equalities {
        check_fixed_constraint(bounds, eq, CmpOp::Eq)?;
    }
    for (ex, op) in inequalities {
        check_fixed_constraint(bounds, ex, *op)?;
    }
    if !equalities.is_empty() && inequalities.iter().any(|(_, op)| *op == CmpOp::Ne) {
        let norm_eqs: FastHashSet<AffineSize> = equalities
            .iter()
            .filter(|eq| !eq.terms.is_empty())
            .map(normalize_primitive_affine)
            .collect();
        for (ex, op) in inequalities {
            if *op == CmpOp::Ne && !ex.terms.is_empty() {
                let norm = normalize_primitive_affine(ex);
                if norm_eqs.contains(&norm) {
                    return Err(unsat_err(
                        format!("`{ex} != 0` directly contradicts active equality"),
                        format!("size constraint `{ex} Ne 0` contradicts equality"),
                    ));
                }
            }
        }
    }
    Ok(())
}

fn check_fixed_constraint(
    bounds: &[Interval],
    expr: &AffineSize,
    op: CmpOp,
) -> Result<(), ShapeError> {
    if let Some(v) = eval_fixed(bounds, expr)
        && !eval_cmp_zero(&v, op)
    {
        return Err(unsat_err(
            format!("`{expr}` evaluated to `{v}`"),
            format!("size constraint `{expr} {op:?} 0` violated after narrowing"),
        ));
    }
    Ok(())
}

fn eval_fixed(bounds: &[Interval], expr: &AffineSize) -> Option<Int> {
    let mut acc = expr.constant.clone();
    for (v, c) in &expr.terms {
        let val = bounds[v.0 as usize].as_singleton()?;
        acc = acc.add(&c.mul(val));
    }
    Some(acc)
}

fn eval_cmp_zero(v: &Int, op: CmpOp) -> bool {
    let z = Int::zero();
    match op {
        CmpOp::Lt => *v < z,
        CmpOp::Le => *v <= z,
        CmpOp::Eq => *v == z,
        CmpOp::Ne => *v != z,
        CmpOp::Ge => *v >= z,
        CmpOp::Gt => *v > z,
    }
}
