//! Tractable `O((V + E) log V)` affine tensor-size unification solver backed by
//! weighted integer-offset union-find, [`crate::utvpi::UtvpiSolver`],
//! [`crate::acyclic_lin::AcyclicLinearSolver`], and exact non-negative
//! [`Interval`]s (`R6-02a/tensor-shape`, `design/04-05 §8.4`).

#![forbid(unsafe_code)]

use zed_num::Int;

use crate::bound::Bound;
use crate::constraint::CmpOp;
use crate::interval::Interval;
use crate::refusal::DomainRefusal;

use super::expr::{AffineSize, SizeExpr};
use super::offset_uf::OffsetUnionFind;
use super::unify_solve::{gcd_normalize_eq, solve_active_constraints, verify_solved_singletons};
use super::{ShapeError, ShapeProofObligation, ShapeWitness, SizeVarId};

/// Solved affine tensor-size environment with exact tightened `int[0..]` bounds
/// and canonical variable equivalences.
#[derive(Clone, Debug)]
pub struct ShapeSolution {
    bounds: Vec<Interval>,
    uf: OffsetUnionFind,
}

impl ShapeSolution {
    /// Returns the tightened integer interval (`>= 0`) for size variable `v`.
    #[must_use]
    pub fn bounds(&self, v: SizeVarId) -> Option<&Interval> {
        self.bounds.get(v.0 as usize)
    }

    /// Evaluates `expr` to a concrete non-negative [`Int`] when all variables
    /// cancel via equivalence classes or narrow to singletons.
    #[must_use]
    pub fn resolved_const(&self, expr: &SizeExpr) -> Option<Int> {
        let aff = expr.to_affine()?;
        let canon = self.canonicalize_affine(&aff);
        canon.as_const().cloned()
    }

    /// Substitutes canonical equivalence offsets and solved singletons into `expr`.
    #[must_use]
    pub fn canonical_expr(&self, expr: &SizeExpr) -> SizeExpr {
        match expr.to_affine() {
            Some(aff) => SizeExpr::Affine(self.canonicalize_affine(&aff)),
            None => expr.clone(),
        }
    }

    /// Returns `Ok(true)` when `lhs` and `rhs` are provably identical under this
    /// solution, `Ok(false)` when unproved/distinct, and `Err(StructuralRefusal)`
    /// if a non-identical nonlinear size comparison requires a proof obligation.
    pub fn are_provably_equal(&self, lhs: &SizeExpr, rhs: &SizeExpr) -> Result<bool, ShapeError> {
        if lhs.is_nonlinear() || rhs.is_nonlinear() {
            if lhs == rhs {
                return Ok(true);
            }
            return Err(ShapeError::StructuralRefusal {
                obligation: Box::new(ShapeProofObligation::nonlinear_eq(
                    lhs.clone(),
                    rhs.clone(),
                    "nonlinear tensor size equality requires an explicit proof obligation",
                )),
            });
        }
        let (Some(la), Some(ra)) = (lhs.to_affine(), rhs.to_affine()) else {
            return Ok(false);
        };
        let diff = self.canonicalize_affine(&la.sub(&ra));
        Ok(diff.terms.is_empty() && diff.constant.is_zero())
    }

    fn canonicalize_affine(&self, aff: &AffineSize) -> AffineSize {
        let mut constant = aff.constant.clone();
        let mut raw = Vec::with_capacity(aff.terms.len());
        for (v, c) in &aff.terms {
            let (root, delta) = self.uf.find_const(*v);
            constant = constant.add(&c.mul(&delta));
            if let Some(iv) = self.bounds.get(root.0 as usize)
                && let Some(val) = iv.as_singleton()
            {
                constant = constant.add(&c.mul(val));
            } else {
                raw.push((root, c.clone()));
            }
        }
        AffineSize::new(constant, raw)
    }
}

/// Incremental affine size unifier over non-negative integer size variables (`int[0..]`).
#[derive(Clone, Debug, Default)]
pub struct ShapeUnifier {
    var_bounds: Vec<Interval>,
    /// Linear equalities `expr == 0`.
    equalities: Vec<AffineSize>,
    /// Linear inequalities `expr op 0`.
    inequalities: Vec<(AffineSize, CmpOp)>,
}

impl ShapeUnifier {
    /// Creates an empty shape unifier.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Allocates a fresh size variable constrained to `int[0..]`.
    pub fn fresh_var(&mut self) -> SizeVarId {
        let id = SizeVarId(u32::try_from(self.var_bounds.len()).unwrap_or(u32::MAX));
        self.var_bounds.push(Interval::at_least(Int::zero()));
        id
    }

    /// Returns the number of allocated size variables.
    #[must_use]
    pub fn var_count(&self) -> usize {
        self.var_bounds.len()
    }

    /// Tightens `var`'s domain to intersect `interval` (intersected with `int[0..]`).
    pub fn constrain_var_interval(
        &mut self,
        var: SizeVarId,
        interval: Interval,
    ) -> Result<(), ShapeError> {
        let Some(slot) = self.var_bounds.get_mut(var.0 as usize) else {
            return Err(ShapeError::UnsatConstraints {
                witness: ShapeWitness::constant(format!("unknown size variable `{var}`")),
                detail: format!("size variable `{var}` is out of range"),
            });
        };
        let next = slot.meet(&interval);
        if next.is_empty() {
            return Err(ShapeError::UnsatConstraints {
                witness: ShapeWitness::constant(format!("empty domain for `{var}`")),
                detail: format!("conflicting bounds for size variable `{var}`"),
            });
        }
        *slot = next;
        Ok(())
    }

    /// Adds an exact size equality `lhs == rhs` for `axis`.
    ///
    /// Rejects constant mismatches immediately with [`ShapeError::DimensionMismatch`]
    /// and rejects non-identical nonlinear equalities (`n * m == p`) deterministically
    /// with [`ShapeError::StructuralRefusal`] carrying a [`ShapeProofObligation`].
    pub fn unify_size(
        &mut self,
        axis: usize,
        lhs: &SizeExpr,
        rhs: &SizeExpr,
    ) -> Result<(), ShapeError> {
        if lhs.is_nonlinear() || rhs.is_nonlinear() {
            if lhs == rhs {
                return Ok(());
            }
            return Err(ShapeError::StructuralRefusal {
                obligation: Box::new(ShapeProofObligation::nonlinear_eq(
                    lhs.clone(),
                    rhs.clone(),
                    format!("nonlinear dimension unification `{lhs} == {rhs}` on axis {axis}"),
                )),
            });
        }
        let (Some(la), Some(ra)) = (lhs.to_affine(), rhs.to_affine()) else {
            return Ok(());
        };
        self.validate_affine_vars(&la)?;
        self.validate_affine_vars(&ra)?;
        let diff = la.sub(&ra);
        if diff.terms.is_empty() {
            if diff.constant.is_zero() {
                return Ok(());
            }
            return Err(ShapeError::DimensionMismatch {
                axis,
                lhs: lhs.to_string(),
                rhs: rhs.to_string(),
                witness: Some(ShapeWitness::constant(format!(
                    "constant mismatch: `{lhs}` != `{rhs}`"
                ))),
            });
        }
        self.equalities.push(diff);
        Ok(())
    }

    /// Adds a linear inequality `lhs op rhs` (`<=`, `<`, `>=`, `>`, `==`, `!=`).
    pub fn add_cmp(&mut self, lhs: &SizeExpr, op: CmpOp, rhs: &SizeExpr) -> Result<(), ShapeError> {
        if lhs.is_nonlinear() || rhs.is_nonlinear() {
            return Err(ShapeError::StructuralRefusal {
                obligation: Box::new(ShapeProofObligation::nonlinear_eq(
                    lhs.clone(),
                    rhs.clone(),
                    "nonlinear size inequality requires an explicit proof obligation",
                )),
            });
        }
        let (Some(la), Some(ra)) = (lhs.to_affine(), rhs.to_affine()) else {
            return Ok(());
        };
        self.validate_affine_vars(&la)?;
        self.validate_affine_vars(&ra)?;
        let diff = la.sub(&ra);
        if op == CmpOp::Eq {
            self.equalities.push(diff);
        } else {
            self.inequalities.push((diff, op));
        }
        Ok(())
    }

    fn validate_affine_vars(&self, aff: &AffineSize) -> Result<(), ShapeError> {
        for &(var, _) in &aff.terms {
            if (var.0 as usize) >= self.var_bounds.len() {
                return Err(ShapeError::UnsatConstraints {
                    witness: ShapeWitness::constant(format!("unknown size variable `{var}`")),
                    detail: format!("size variable `{var}` is out of range"),
                });
            }
        }
        Ok(())
    }

    /// Solves the accumulated affine shape system in strictly `O((V + E) log V)`:
    /// 1. Iteratively rewrites via UF + known singletons, GCD-normalizes equalities
    ///    (rejecting integer parity/GCD contradictions immediately), and absorbs
    ///    derived unit differences `x - y == c` into integer-offset union-find.
    /// 2. Solves remaining unit 2-var constraints via `UtvpiSolver` and multi-var /
    ///    scaled affine constraints via `AcyclicLinearSolver` (emitting
    ///    [`ShapeError::StructuralRefusal`] on coupled dense cycles), iterating
    ///    until fixpoint whenever UF merges or interval bounds tighten.
    pub fn solve(&self) -> Result<ShapeSolution, ShapeError> {
        let n = self.var_bounds.len();
        let mut bounds = self.var_bounds.clone();
        let mut uf = OffsetUnionFind::new(n);
        let mut active_eqs = self.equalities.clone();
        let mut active_ineqs = self.inequalities.clone();
        let max_iters = n.saturating_add(4);
        let mut converged = false;

        for _ in 0..max_iters {
            let mut progress = false;
            let mut next_eqs = Vec::with_capacity(active_eqs.len());
            for eq in &active_eqs {
                if try_absorb_unit_diff(&mut uf, eq)? {
                    progress = true;
                    continue;
                }
                let rw = rewrite_via_uf(&mut uf, &bounds, eq);
                let norm = gcd_normalize_eq(&rw)?;
                if try_absorb_unit_diff(&mut uf, &norm)? || handle_collapsed_eq(&mut bounds, &norm)?
                {
                    progress = true;
                } else {
                    next_eqs.push(norm);
                }
            }
            if sync_uf_bounds(&mut uf, &mut bounds)? {
                progress = true;
            }
            let mut next_ineqs = Vec::with_capacity(active_ineqs.len());
            for (expr, op) in &active_ineqs {
                let rw = rewrite_via_uf(&mut uf, &bounds, expr);
                if handle_collapsed_ineq(&rw, *op)? {
                    progress = true;
                } else {
                    next_ineqs.push((rw, *op));
                }
            }
            active_eqs = next_eqs;
            active_ineqs = next_ineqs;
            if progress {
                continue;
            }
            if active_eqs.is_empty() && active_ineqs.is_empty() {
                converged = true;
                break;
            }
            let solver_narrowed =
                solve_active_constraints(&mut bounds, &active_eqs, &active_ineqs)?;
            let sync_narrowed = sync_uf_bounds(&mut uf, &mut bounds)?;
            if !solver_narrowed && !sync_narrowed {
                converged = true;
                break;
            }
        }

        if !converged {
            return Err(ShapeError::StructuralRefusal {
                obligation: Box::new(ShapeProofObligation::from_refusal(
                    DomainRefusal::coupled_dense_system(
                        "coupled affine shape constraints did not reach fixpoint within iteration bound",
                    ),
                    "coupled affine tensor size constraints require an explicit proof obligation",
                )),
            });
        }

        verify_solved_singletons(&bounds, &self.equalities, &self.inequalities)?;
        Ok(ShapeSolution { bounds, uf })
    }
}

fn try_absorb_unit_diff(uf: &mut OffsetUnionFind, eq: &AffineSize) -> Result<bool, ShapeError> {
    if eq.terms.len() != 2 {
        return Ok(false);
    }
    let ((v0, c0), (v1, c1)) = (&eq.terms[0], &eq.terms[1]);
    let one = Int::one();
    let neg_one = one.neg();
    let res = if *c0 == one && *c1 == neg_one {
        uf.union_diff(*v0, *v1, &eq.constant.neg())
    } else if *c0 == neg_one && *c1 == one {
        uf.union_diff(*v1, *v0, &eq.constant.neg())
    } else {
        return Ok(false);
    };
    res.map_err(|w| ShapeError::UnsatConstraints {
        detail: w.detail.clone(),
        witness: w,
    })?;
    Ok(true)
}

fn sync_uf_bounds(uf: &mut OffsetUnionFind, bounds: &mut [Interval]) -> Result<bool, ShapeError> {
    let n = bounds.len();
    let mut changed = false;
    let mut roots = Vec::with_capacity(n);
    for i in 0..n {
        let v = SizeVarId(u32::try_from(i).unwrap_or(u32::MAX));
        roots.push(uf.find(v));
    }
    for (i, (r, d)) in roots.iter().enumerate() {
        let shifted = shift_interval(&bounds[i], &d.neg());
        let ri = r.0 as usize;
        let next = bounds[ri].meet(&shifted);
        if next.is_empty() {
            return Err(ShapeError::UnsatConstraints {
                witness: ShapeWitness::constant(format!(
                    "equivalence class root `{r}` has empty non-negative domain"
                )),
                detail: format!("conflicting non-negative size bounds on `{r}`"),
            });
        }
        if next != bounds[ri] {
            bounds[ri] = next;
            changed = true;
        }
    }
    for (i, (r, d)) in roots.iter().enumerate() {
        let shifted = shift_interval(&bounds[r.0 as usize], d);
        let next = bounds[i].meet(&shifted);
        if next != bounds[i] {
            bounds[i] = next;
            changed = true;
        }
    }
    Ok(changed)
}

fn shift_interval(iv: &Interval, delta: &Int) -> Interval {
    match iv {
        Interval::Empty => Interval::Empty,
        Interval::Range { lo, hi } => {
            let new_lo = shift_bound(lo, delta);
            let new_hi = shift_bound(hi, delta);
            Interval::closed(new_lo, new_hi)
        }
    }
}

fn shift_bound(b: &Bound, delta: &Int) -> Bound {
    match b {
        Bound::NegInf => Bound::NegInf,
        Bound::PosInf => Bound::PosInf,
        Bound::Finite(v) => Bound::Finite(v.add(delta)),
    }
}

fn rewrite_via_uf(uf: &mut OffsetUnionFind, bounds: &[Interval], expr: &AffineSize) -> AffineSize {
    let mut constant = expr.constant.clone();
    let mut raw = Vec::with_capacity(expr.terms.len());
    for (v, c) in &expr.terms {
        let (r, d) = uf.find(*v);
        constant = constant.add(&c.mul(&d));
        if let Some(val) = bounds[r.0 as usize].as_singleton() {
            constant = constant.add(&c.mul(val));
        } else {
            raw.push((r, c.clone()));
        }
    }
    AffineSize::new(constant, raw)
}

fn handle_collapsed_eq(bounds: &mut [Interval], eq: &AffineSize) -> Result<bool, ShapeError> {
    match eq.terms.as_slice() {
        [] => {
            if eq.constant.is_zero() {
                Ok(true)
            } else {
                Err(ShapeError::UnsatConstraints {
                    witness: ShapeWitness::constant(format!(
                        "contradictory constant equality `{} == 0`",
                        eq.constant
                    )),
                    detail: format!("shape equality reduces to `{} == 0`", eq.constant),
                })
            }
        }
        [(v, c)] => {
            let rhs = eq.constant.neg();
            let Ok(rem) = rhs.rem_euclid(c) else {
                return Ok(true);
            };
            if !rem.is_zero() {
                return Err(ShapeError::UnsatConstraints {
                    witness: ShapeWitness::constant(format!(
                        "no integer solution for `{c} * {v} == {rhs}`"
                    )),
                    detail: format!("non-integer size solution required for `{eq} == 0`"),
                });
            }
            let Ok(val) = rhs.div_floor(c) else {
                return Ok(true);
            };
            if val.is_negative() {
                return Err(ShapeError::UnsatConstraints {
                    witness: ShapeWitness::with_assignments(
                        vec![(*v, val.clone())],
                        format!("size variable `{v}` forced to negative `{val}`"),
                    ),
                    detail: format!("size variable `{v}` must be non-negative, solved to `{val}`"),
                });
            }
            let next = bounds[v.0 as usize].meet(&Interval::singleton(val.clone()));
            if next.is_empty() {
                return Err(ShapeError::UnsatConstraints {
                    witness: ShapeWitness::with_assignments(
                        vec![(*v, val.clone())],
                        format!("`{v} == {val}` conflicts with existing bounds"),
                    ),
                    detail: format!("conflicting size assignment `{v} == {val}`"),
                });
            }
            bounds[v.0 as usize] = next;
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn handle_collapsed_ineq(expr: &AffineSize, op: CmpOp) -> Result<bool, ShapeError> {
    if !expr.terms.is_empty() {
        return Ok(false);
    }
    let z = Int::zero();
    let ok = match op {
        CmpOp::Lt => expr.constant < z,
        CmpOp::Le => expr.constant <= z,
        CmpOp::Eq => expr.constant == z,
        CmpOp::Ne => expr.constant != z,
        CmpOp::Ge => expr.constant >= z,
        CmpOp::Gt => expr.constant > z,
    };
    if ok {
        Ok(true)
    } else {
        Err(ShapeError::UnsatConstraints {
            witness: ShapeWitness::constant(format!(
                "contradictory size inequality `{} {:?} 0`",
                expr.constant, op
            )),
            detail: format!("size inequality `{expr} {op:?} 0` is false"),
        })
    }
}
