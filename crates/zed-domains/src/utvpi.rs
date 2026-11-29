//! Deterministic `O((V + E) log V)` UTVPI (`±x ± y <= c`) solver built directly
//! on [`DiffGraph`] using the canonical `2n`-variable doubled encoding.
//!
//! Applies exact integer tightening (`floor(c / 2)` on `2x <= c` / `-2x <= c`),
//! verifies every returned integer model against all original constraints, and
//! deterministically refuses coupled negative-cycle cores or unresolvable
//! half-integral odd-parity cycles via [`DomainRefusal`].

use zed_ds::Id;
use zed_num::{Int, floor_div};

use crate::constraint::{DiffConstraint, UtvpiConstraint, VarId};
use crate::diff_graph::{DiffGraph, DiffSolution};
use crate::interval::Interval;
use crate::refusal::DomainRefusal;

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

    /// Appends a UTVPI constraint after validating all variable identifiers.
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
            Err(DomainRefusal::var_out_of_bounds(raw, self.var_count))
        } else {
            Ok(())
        }
    }

    /// Solves the UTVPI system in `O((V + E) log V)` time via `2n`-variable
    /// doubled [`DiffGraph`] reduction and exact integer verification.
    pub fn solve(&self) -> Result<UtvpiSolution, DomainRefusal> {
        let (diff, self_bounds) = self.build_doubled_diff();
        if self_bounds.iter().any(Interval::is_empty) {
            return Ok(UtvpiSolution::Unsat);
        }

        let DiffSolution::Sat {
            bounds: doubled_bounds,
            model: doubled_model,
        } = diff.solve()?
        else {
            return Ok(UtvpiSolution::Unsat);
        };

        let mut bounds = Vec::with_capacity(self.var_count);
        for i in 0..self.var_count {
            let iv_pos = &doubled_bounds[2 * i];
            let iv_neg = doubled_bounds[2 * i + 1].neg();
            bounds.push(self_bounds[i].meet(iv_pos).meet(&iv_neg));
        }

        // Try floor and ceiling integer projections of the doubled skew-symmetric potential.
        let floor_model = extract_rounded_model(&doubled_model, false);
        if self.satisfies_all(&floor_model) {
            return Ok(UtvpiSolution::Sat {
                bounds,
                model: floor_model,
            });
        }
        let ceil_model = extract_rounded_model(&doubled_model, true);
        if self.satisfies_all(&ceil_model) {
            return Ok(UtvpiSolution::Sat {
                bounds,
                model: ceil_model,
            });
        }

        Err(DomainRefusal::unbounded_split(
            "UTVPI system is rationally satisfiable at half-integral potentials requiring odd-cycle parity splitting",
        ))
    }

    fn build_doubled_diff(&self) -> (DiffGraph, Vec<Interval>) {
        let two = Int::from(2);
        let mut diff = DiffGraph::new(self.var_count * 2);
        let mut self_bounds = vec![Interval::top(); self.var_count];
        for c in &self.constraints {
            encode_constraint(c, &two, &mut diff, &mut self_bounds);
        }
        (diff, self_bounds)
    }

    fn satisfies_all(&self, model: &[Int]) -> bool {
        self.constraints.iter().all(|c| c.satisfied_by(model))
    }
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
            self_bounds[x.index()] = self_bounds[x.index()].meet(&Interval::at_most(hi.clone()));
            diff.push_checked(DiffConstraint::upper(pos_var(*x), hi.clone()));
            diff.push_checked(DiffConstraint::lower(neg_var(*x), hi.neg()));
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
            let max_neg = floor_div(bound, two).unwrap_or_default();
            let lo = max_neg.neg();
            self_bounds[x.index()] = self_bounds[x.index()].meet(&Interval::at_least(lo.clone()));
            diff.push_checked(DiffConstraint::lower(pos_var(*x), lo));
            diff.push_checked(DiffConstraint::upper(neg_var(*x), max_neg));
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
            diff.push_checked(DiffConstraint::upper(pos_var(*var), bound.clone()));
            diff.push_checked(DiffConstraint::lower(neg_var(*var), bound.neg()));
        }
        UtvpiConstraint::Lower { var, bound } => {
            self_bounds[var.index()] =
                self_bounds[var.index()].meet(&Interval::at_least(bound.clone()));
            diff.push_checked(DiffConstraint::lower(pos_var(*var), bound.clone()));
            diff.push_checked(DiffConstraint::upper(neg_var(*var), bound.neg()));
        }
    }
}

const fn pos_var(v: VarId) -> VarId {
    VarId(v.0 * 2)
}

const fn neg_var(v: VarId) -> VarId {
    VarId(v.0 * 2 + 1)
}

fn extract_rounded_model(doubled: &[Int], round_up: bool) -> Vec<Int> {
    let n = doubled.len() / 2;
    let two = Int::from(2);
    let mut model = Vec::with_capacity(n);
    for i in 0..n {
        let diff = doubled[2 * i].sub(&doubled[2 * i + 1]);
        let val = if round_up {
            zed_num::ceil_div(&diff, &two).unwrap_or_default()
        } else {
            floor_div(&diff, &two).unwrap_or_default()
        };
        model.push(val);
    }
    model
}
