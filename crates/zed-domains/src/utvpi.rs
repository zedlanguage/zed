//! Exact doubled-variable UTVPI (`±x ± y <= c`) solver built directly on
//! [`DiffGraph`] using the canonical `2n`-variable skew-symmetric encoding.
//!
//! Combines:
//! 1. Direct & same-pair integer tightening (`2x <= c => x <= floor(c / 2)`),
//! 2. Exact [`DiffGraph`] shortest-path propagation over all SCCs,
//! 3. Zero-reduced-weight SCC and direct condensed cross diagonal `2x <= d(x-, x+)`
//!    tightening back into `bounds` in `O(V + E)`,
//! 4. Exact `O(V + E)` 2-SAT half-integral rounding (deciding integer `Sat` vs
//!    `Unsat` cleanly without exponential splitting).

use zed_ds::Id;
use zed_num::{Int, floor_div};

use crate::bound::Bound;
use crate::constraint::{DiffConstraint, UtvpiConstraint, VarId};
use crate::diff_graph::{DiffGraph, DiffSolution};
use crate::interval::Interval;
use crate::refusal::DomainRefusal;
use crate::utvpi_model::{solve_integer_model_2sat, tighten_same_pair_bounds};
use crate::utvpi_tight::tighten_derived_diagonals;

/// Maximum valid variable count (`2 * n` must fit in `u32`).
const MAX_UTVPI_VARS: usize = (u32::MAX as usize) / 2;

/// Outcome of solving a [`UtvpiSolver`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UtvpiSolution {
    /// Constraints have no integer solution.
    Unsat,
    /// Constraints are satisfiable with tightened integer `bounds` and a
    /// verified canonical integer `model`.
    Sat {
        /// Tightened per-variable integer intervals `0..var_count`.
        bounds: Vec<Interval>,
        /// Verified canonical integer assignment satisfying all constraints.
        model: Vec<Int>,
    },
}

/// Doubled-variable UTVPI solver (`±x ± y <= c`, `x <= c`, `x >= c`).
#[derive(Clone, Debug, Default)]
pub struct UtvpiSolver {
    var_count: usize,
    constraints: Vec<UtvpiConstraint>,
}

impl UtvpiSolver {
    /// Creates an empty UTVPI constraint system over `0..var_count`.
    #[must_use]
    pub const fn new(var_count: usize) -> Self {
        Self {
            var_count,
            constraints: Vec::new(),
        }
    }

    /// Returns the number of declared variables.
    #[must_use]
    pub const fn var_count(&self) -> usize {
        self.var_count
    }

    /// Appends a UTVPI constraint after validating all variable identifiers
    /// and checking doubled `u32` node capacity.
    pub fn add(&mut self, constraint: UtvpiConstraint) -> Result<(), DomainRefusal> {
        match &constraint {
            UtvpiConstraint::Diff { x, y, .. }
            | UtvpiConstraint::Sum { x, y, .. }
            | UtvpiConstraint::NegSum { x, y, .. } => {
                self.check_var(x.0)?;
                self.check_var(y.0)?;
            }
            UtvpiConstraint::Upper { var, .. } | UtvpiConstraint::Lower { var, .. } => {
                self.check_var(var.0)?;
            }
        }
        self.constraints.push(constraint);
        Ok(())
    }

    fn check_var(&self, raw: u32) -> Result<(), DomainRefusal> {
        if (raw as usize) >= self.var_count {
            return Err(DomainRefusal::var_out_of_bounds(raw, self.var_count));
        }
        if raw.checked_mul(2).and_then(|d| d.checked_add(1)).is_none() {
            return Err(DomainRefusal::invalid_constraint(
                "UTVPI variable id exceeds doubled u32 graph capacity",
            ));
        }
        Ok(())
    }

    /// Solves the UTVPI system over `Z^n`, propagating derived diagonal
    /// `2x <= c` bounds and constructing a verified integer model via 2-SAT.
    pub fn solve(&self) -> Result<UtvpiSolution, DomainRefusal> {
        if self.var_count > MAX_UTVPI_VARS {
            return Err(DomainRefusal::invalid_constraint(
                "UTVPI variable count exceeds doubled u32 graph capacity",
            ));
        }
        let mut self_bounds = vec![Interval::top(); self.var_count];
        tighten_same_pair_bounds(&self.constraints, &mut self_bounds);
        let diff = self.build_doubled_diff(&mut self_bounds);
        if self_bounds.iter().any(Interval::is_empty) {
            return Ok(UtvpiSolution::Unsat);
        }

        let DiffSolution::Sat {
            bounds: mut doubled_bounds,
            model: mut doubled_model,
        } = diff.solve()?
        else {
            return Ok(UtvpiSolution::Unsat);
        };

        let mut bounds = merge_doubled_bounds(&self_bounds, &doubled_bounds);

        if tighten_derived_diagonals(
            self.var_count,
            &self.constraints,
            &doubled_model,
            &mut bounds,
        ) {
            if bounds.iter().any(Interval::is_empty) {
                return Ok(UtvpiSolution::Unsat);
            }
            let diff2 = self.build_doubled_diff(&mut bounds);
            let DiffSolution::Sat {
                bounds: b2,
                model: m2,
            } = diff2.solve()?
            else {
                return Ok(UtvpiSolution::Unsat);
            };
            doubled_bounds = b2;
            doubled_model = m2;
            bounds = merge_doubled_bounds(&bounds, &doubled_bounds);
        }

        let Some(model) =
            solve_integer_model_2sat(self.var_count, &self.constraints, &doubled_model)
        else {
            return Ok(UtvpiSolution::Unsat);
        };
        verify_model(&self.constraints, bounds, model)
    }

    fn build_doubled_diff(&self, self_bounds: &mut [Interval]) -> DiffGraph {
        let two = Int::from(2);
        let mut diff = DiffGraph::new(self.var_count * 2);
        for c in &self.constraints {
            encode_constraint(c, &two, &mut diff, self_bounds);
        }
        for (i, iv) in self_bounds.iter().enumerate() {
            let v = VarId(u32::try_from(i).unwrap_or(u32::MAX));
            if let Some(Bound::Finite(hi)) = iv.hi() {
                diff.push_checked(DiffConstraint::upper(pos_var(v), hi.clone()));
                diff.push_checked(DiffConstraint::lower(neg_var(v), hi.neg()));
            }
            if let Some(Bound::Finite(lo)) = iv.lo() {
                diff.push_checked(DiffConstraint::lower(pos_var(v), lo.clone()));
                diff.push_checked(DiffConstraint::upper(neg_var(v), lo.neg()));
            }
        }
        diff
    }
}

fn verify_model(
    constraints: &[UtvpiConstraint],
    bounds: Vec<Interval>,
    model: Vec<Int>,
) -> Result<UtvpiSolution, DomainRefusal> {
    if constraints.iter().all(|c| c.satisfied_by(&model)) {
        Ok(UtvpiSolution::Sat { bounds, model })
    } else {
        Err(DomainRefusal::invalid_constraint(
            "internal: UTVPI model failed verification",
        ))
    }
}

fn merge_doubled_bounds(self_bounds: &[Interval], doubled_bounds: &[Interval]) -> Vec<Interval> {
    let mut bounds = Vec::with_capacity(self_bounds.len());
    for (i, sb) in self_bounds.iter().enumerate() {
        let iv_pos = &doubled_bounds[2 * i];
        let iv_neg = doubled_bounds[2 * i + 1].neg();
        bounds.push(sb.meet(iv_pos).meet(&iv_neg));
    }
    bounds
}

fn encode_constraint(
    c: &UtvpiConstraint,
    two: &Int,
    diff: &mut DiffGraph,
    self_bounds: &mut [Interval],
) {
    match c {
        UtvpiConstraint::Diff { x, y, bound } => {
            diff.push_checked(DiffConstraint::diff(
                pos_var(*x),
                pos_var(*y),
                bound.clone(),
            ));
            diff.push_checked(DiffConstraint::diff(
                neg_var(*y),
                neg_var(*x),
                bound.clone(),
            ));
        }
        UtvpiConstraint::Sum { x, y, bound } if x == y => {
            let hi = floor_div(bound, two).unwrap_or_default();
            self_bounds[x.index()] = self_bounds[x.index()].meet(&Interval::at_most(hi));
        }
        UtvpiConstraint::Sum { x, y, bound } => {
            diff.push_checked(DiffConstraint::diff(
                pos_var(*x),
                neg_var(*y),
                bound.clone(),
            ));
            diff.push_checked(DiffConstraint::diff(
                pos_var(*y),
                neg_var(*x),
                bound.clone(),
            ));
        }
        UtvpiConstraint::NegSum { x, y, bound } if x == y => {
            let lo = floor_div(bound, two).unwrap_or_default().neg();
            self_bounds[x.index()] = self_bounds[x.index()].meet(&Interval::at_least(lo));
        }
        UtvpiConstraint::NegSum { x, y, bound } => {
            diff.push_checked(DiffConstraint::diff(
                neg_var(*x),
                pos_var(*y),
                bound.clone(),
            ));
            diff.push_checked(DiffConstraint::diff(
                neg_var(*y),
                pos_var(*x),
                bound.clone(),
            ));
        }
        UtvpiConstraint::Upper { var, bound } => {
            self_bounds[var.index()] =
                self_bounds[var.index()].meet(&Interval::at_most(bound.clone()));
        }
        UtvpiConstraint::Lower { var, bound } => {
            self_bounds[var.index()] =
                self_bounds[var.index()].meet(&Interval::at_least(bound.clone()));
        }
    }
}

const fn pos_var(v: VarId) -> VarId {
    VarId(v.0 * 2)
}

const fn neg_var(v: VarId) -> VarId {
    VarId(v.0 * 2 + 1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::refusal::RefusalKind;

    #[test]
    fn verify_model_returns_refusal_instead_of_unsat_on_invalid_model() {
        let cs = [UtvpiConstraint::upper(VarId(0), Int::zero())];
        let bad = verify_model(&cs, vec![Interval::top()], vec![Int::one()]);
        assert!(matches!(
            bad,
            Err(ref refusal) if refusal.kind == RefusalKind::InvalidConstraint
        ));
        let ok = verify_model(&cs, vec![Interval::at_most(Int::zero())], vec![Int::zero()]);
        assert!(matches!(ok, Ok(UtvpiSolution::Sat { .. })));
    }
}
