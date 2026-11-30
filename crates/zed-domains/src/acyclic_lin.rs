//! Tractable `O((V + E) log V)` acyclic / triangular linear equality and
//! inequality propagation solver over exact [`Rat`] and integer [`Interval`]s.
//!
//! Strictly separates tractable acyclic/triangular systems (solved via Kahn
//! degree-1 peeling + topological interval substitution in `O((V + E) log V)`)
//! from coupled multi-variable cyclic ILP cores, which are deterministically
//! refused via [`DomainRefusal::coupled_dense_system`].

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use zed_ds::UnionFind;
use zed_num::{Int, Rat};

use crate::bound::Bound;
use crate::constraint::{CmpOp, LinearConstraint, LinearTerm};
use crate::interval::Interval;
use crate::refusal::DomainRefusal;

/// Outcome of running [`AcyclicLinearSolver::solve`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinearSolution {
    /// Constraints are mathematically unsatisfiable over the integers.
    Unsat,
    /// Acyclic / triangular propagation succeeded with tightened integer `bounds`.
    Narrowed {
        /// Sound tightened per-variable integer intervals `0..var_count`.
        bounds: Vec<Interval>,
    },
}

/// Acyclic / triangular linear equality and inequality solver.
#[derive(Clone, Debug)]
pub struct AcyclicLinearSolver {
    bounds: Vec<Interval>,
    constraints: Vec<LinearConstraint>,
}

impl AcyclicLinearSolver {
    /// Creates a solver with `var_count` unbounded variables (`(-∞, +∞)`).
    #[must_use]
    pub fn new(var_count: usize) -> Self {
        Self {
            bounds: vec![Interval::top(); var_count],
            constraints: Vec::new(),
        }
    }

    /// Creates a solver initialized with caller-supplied per-variable integer bounds.
    #[must_use]
    pub const fn with_bounds(bounds: Vec<Interval>) -> Self {
        Self {
            bounds,
            constraints: Vec::new(),
        }
    }

    /// Appends a linear constraint after validating every referenced [`crate::constraint::VarId`]
    /// and rejecting malformed zero-coefficient terms.
    pub fn add(&mut self, constraint: LinearConstraint) -> Result<(), DomainRefusal> {
        for term in &constraint.terms {
            if term.var.0 as usize >= self.bounds.len() {
                return Err(DomainRefusal::var_out_of_bounds(
                    term.var.0,
                    self.bounds.len(),
                ));
            }
            if term.coeff.is_zero() {
                return Err(DomainRefusal::invalid_constraint(
                    "linear constraint term has zero coefficient",
                ));
            }
        }
        let canonical = LinearConstraint::new(constraint.terms, constraint.op, constraint.rhs);
        self.constraints.push(canonical);
        Ok(())
    }

    /// Runs unary tightening and unified `O((V + E) log V)` acyclic / triangular
    /// multi-variable propagation, refusing coupled cyclic cores deterministically.
    pub fn solve(&self) -> Result<LinearSolution, DomainRefusal> {
        let mut bounds = self.bounds.clone();
        if bounds.iter().any(Interval::is_empty) {
            return Ok(LinearSolution::Unsat);
        }

        let mut multi: Vec<&LinearConstraint> = Vec::new();
        let mut has_ineq = false;

        for c in &self.constraints {
            match c.terms.as_slice() {
                [] => {
                    if !eval_const_cmp(&Rat::zero(), c.op, &c.rhs) {
                        return Ok(LinearSolution::Unsat);
                    }
                }
                [t] => {
                    if !tighten_unary(&mut bounds, t, c.op, &c.rhs) {
                        return Ok(LinearSolution::Unsat);
                    }
                }
                _ => match c.op {
                    CmpOp::Eq => multi.push(c),
                    CmpOp::Lt | CmpOp::Le | CmpOp::Ge | CmpOp::Gt => {
                        has_ineq = true;
                        multi.push(c);
                    }
                    CmpOp::Ne => {
                        if !check_diseq_if_all_singletons(&bounds, c) {
                            return Ok(LinearSolution::Unsat);
                        }
                    }
                },
            }
        }

        // Unified constraint-variable graph: verify bipartite forest across `eq ∪ ineq`
        // whenever any inequality is present, then peel leaves and run 3 linear sweeps
        // (`order` -> `order.rev()` -> `order`) covering arbitrary trees & triangular cores.
        if !multi.is_empty() {
            if has_ineq {
                verify_bipartite_forest(bounds.len(), &multi)?;
            }
            let order = peel_acyclic_constraints(bounds.len(), &multi)?;
            if !propagate_ordered(&mut bounds, &multi, &order) {
                return Ok(LinearSolution::Unsat);
            }
        }

        // Re-check any multi-variable disequalities after tightening.
        for c in &self.constraints {
            if c.op == CmpOp::Ne && c.terms.len() >= 2 && !check_diseq_if_all_singletons(&bounds, c)
            {
                return Ok(LinearSolution::Unsat);
            }
        }

        Ok(LinearSolution::Narrowed { bounds })
    }
}

fn eval_const_cmp(lhs: &Rat, op: CmpOp, rhs: &Rat) -> bool {
    match op {
        CmpOp::Lt => lhs < rhs,
        CmpOp::Le => lhs <= rhs,
        CmpOp::Eq => lhs == rhs,
        CmpOp::Ne => lhs != rhs,
        CmpOp::Ge => lhs >= rhs,
        CmpOp::Gt => lhs > rhs,
    }
}

/// Tightens `bounds[term.var]` for `term.coeff * x op rhs`, returning `false` on empty.
fn tighten_unary(bounds: &mut [Interval], term: &LinearTerm, op: CmpOp, rhs: &Rat) -> bool {
    let Ok(ratio) = rhs.div(&term.coeff) else {
        return eval_const_cmp(&Rat::zero(), op, rhs);
    };
    let eff_op = if term.coeff.is_negative() {
        op.flip()
    } else {
        op
    };
    let idx = term.var.0 as usize;
    let next = match eff_op {
        CmpOp::Eq => {
            if !ratio.is_integer() {
                return false;
            }
            bounds[idx].meet(&Interval::singleton(ratio.floor()))
        }
        CmpOp::Ne => {
            if !ratio.is_integer() {
                return true;
            }
            exclude_int(&bounds[idx], &ratio.floor())
        }
        CmpOp::Le => bounds[idx].meet(&Interval::at_most(ratio.floor())),
        CmpOp::Lt => {
            let hi = if ratio.is_integer() {
                ratio.floor().sub(&Int::one())
            } else {
                ratio.floor()
            };
            bounds[idx].meet(&Interval::at_most(hi))
        }
        CmpOp::Ge => bounds[idx].meet(&Interval::at_least(ratio.ceil())),
        CmpOp::Gt => {
            let lo = if ratio.is_integer() {
                ratio.ceil().add(&Int::one())
            } else {
                ratio.ceil()
            };
            bounds[idx].meet(&Interval::at_least(lo))
        }
    };
    bounds[idx] = next;
    !bounds[idx].is_empty()
}

pub(crate) fn exclude_int(iv: &Interval, value: &Int) -> Interval {
    let Interval::Range { lo, hi } = iv else {
        return Interval::Empty;
    };
    let val_b = Bound::Finite(value.clone());
    if *lo == val_b && *hi == val_b {
        Interval::Empty
    } else if *lo == val_b {
        Interval::closed(Bound::Finite(value.add(&Int::one())), hi.clone())
    } else if *hi == val_b {
        Interval::closed(lo.clone(), Bound::Finite(value.sub(&Int::one())))
    } else {
        iv.clone()
    }
}

fn check_diseq_if_all_singletons(bounds: &[Interval], c: &LinearConstraint) -> bool {
    let mut sum = Rat::zero();
    for t in &c.terms {
        let Some(v) = bounds[t.var.0 as usize].as_singleton() else {
            return true;
        };
        sum = sum.add(&t.coeff.mul(&Rat::from_int(v.clone())));
    }
    sum != c.rhs
}

/// Peels an acyclic / triangular constraint system by eliminating leaf variables
/// (`var_deg == 1`) in deterministic ascending order (`O((V + E) log V)`).
fn peel_acyclic_constraints(
    var_count: usize,
    constraints: &[&LinearConstraint],
) -> Result<Vec<usize>, DomainRefusal> {
    let mut var_cs: Vec<Vec<usize>> = vec![Vec::new(); var_count];
    let mut var_deg = vec![0usize; var_count];
    for (ci, c) in constraints.iter().enumerate() {
        for t in &c.terms {
            let v = t.var.0 as usize;
            var_cs[v].push(ci);
            var_deg[v] += 1;
        }
    }

    let mut done = vec![false; constraints.len()];
    let mut leaf_vars: BinaryHeap<Reverse<u32>> = BinaryHeap::new();
    for (v, &deg) in var_deg.iter().enumerate() {
        if deg == 1 {
            leaf_vars.push(Reverse(u32::try_from(v).unwrap_or(u32::MAX)));
        }
    }

    let mut order: Vec<usize> = Vec::with_capacity(constraints.len());
    while let Some(Reverse(v_raw)) = leaf_vars.pop() {
        let v = v_raw as usize;
        if var_deg[v] != 1 {
            continue;
        }
        let Some(&ci) = var_cs[v].iter().find(|&&idx| !done[idx]) else {
            continue;
        };
        done[ci] = true;
        order.push(ci);
        for t in &constraints[ci].terms {
            let u = t.var.0 as usize;
            var_deg[u] = var_deg[u].saturating_sub(1);
            if var_deg[u] == 1 {
                leaf_vars.push(Reverse(t.var.0));
            }
        }
    }

    if order.len() < constraints.len() {
        let remaining = constraints.len() - order.len();
        return Err(DomainRefusal::coupled_dense_system(format!(
            "linear constraint core has {remaining} coupled cyclic constraints outside the acyclic/triangular fragment"
        )));
    }
    Ok(order)
}

fn verify_bipartite_forest(
    var_count: usize,
    constraints: &[&LinearConstraint],
) -> Result<(), DomainRefusal> {
    let total_nodes = var_count + constraints.len();
    if u32::try_from(total_nodes).is_err() {
        return Err(DomainRefusal::coupled_dense_system(
            "constraint graph exceeded u32 capacity",
        ));
    }
    let mut uf = UnionFind::with_len(total_nodes);
    for (ci, c) in constraints.iter().enumerate() {
        let c_node = u32::try_from(var_count + ci).unwrap_or(u32::MAX);
        for t in &c.terms {
            if uf.find(t.var.0) == uf.find(c_node) {
                return Err(DomainRefusal::coupled_dense_system(
                    "multi-variable linear constraints form a coupled cycle outside the acyclic fragment",
                ));
            }
            let _ = uf.union(t.var.0, c_node);
        }
    }
    Ok(())
}

fn propagate_ordered(
    bounds: &mut [Interval],
    constraints: &[&LinearConstraint],
    order: &[usize],
) -> bool {
    for &ci in order {
        if !tighten_all_terms_from_constraint(bounds, constraints[ci]) {
            return false;
        }
    }
    for &ci in order.iter().rev() {
        if !tighten_all_terms_from_constraint(bounds, constraints[ci]) {
            return false;
        }
    }
    for &ci in order {
        if !tighten_all_terms_from_constraint(bounds, constraints[ci]) {
            return false;
        }
    }
    true
}

fn tighten_all_terms_from_constraint(bounds: &mut [Interval], c: &LinearConstraint) -> bool {
    for term in &c.terms {
        if !tighten_single_term(bounds, c, term) {
            return false;
        }
    }
    true
}

/// Solves `term.coeff * x op rhs - sum_{other} other.coeff * other.var` for `x`.
fn tighten_single_term(bounds: &mut [Interval], c: &LinearConstraint, target: &LinearTerm) -> bool {
    let mut sum_lo: Option<Rat> = Some(Rat::zero());
    let mut sum_hi: Option<Rat> = Some(Rat::zero());
    for other in &c.terms {
        if other.var == target.var {
            continue;
        }
        let (lo, hi) = scale_interval_rat(&bounds[other.var.0 as usize], &other.coeff);
        sum_lo = match (sum_lo, lo) {
            (Some(a), Some(b)) => Some(a.add(&b)),
            _ => None,
        };
        sum_hi = match (sum_hi, hi) {
            (Some(a), Some(b)) => Some(a.add(&b)),
            _ => None,
        };
    }

    match c.op {
        CmpOp::Eq => {
            if let Some(lo) = &sum_lo
                && !tighten_unary(bounds, target, CmpOp::Le, &c.rhs.sub(lo))
            {
                return false;
            }
            if let Some(hi) = &sum_hi
                && !tighten_unary(bounds, target, CmpOp::Ge, &c.rhs.sub(hi))
            {
                return false;
            }
            true
        }
        CmpOp::Le | CmpOp::Lt => match &sum_lo {
            Some(lo) => tighten_unary(bounds, target, c.op, &c.rhs.sub(lo)),
            None => true,
        },
        CmpOp::Ge | CmpOp::Gt => match &sum_hi {
            Some(hi) => tighten_unary(bounds, target, c.op, &c.rhs.sub(hi)),
            None => true,
        },
        CmpOp::Ne => true,
    }
}

fn scale_interval_rat(iv: &Interval, coeff: &Rat) -> (Option<Rat>, Option<Rat>) {
    let Interval::Range { lo, hi } = iv else {
        return (None, None);
    };
    let r_lo = lo.as_finite().map(|n| Rat::from_int(n.clone()).mul(coeff));
    let r_hi = hi.as_finite().map(|n| Rat::from_int(n.clone()).mul(coeff));
    if coeff.is_negative() {
        (r_hi, r_lo)
    } else {
        (r_lo, r_hi)
    }
}
