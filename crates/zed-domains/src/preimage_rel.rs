//! Relational backward preimage narrowing powered by [`UtvpiSolver`] (via
//! [`crate::preimage::guard_to_utvpi`]) and [`AcyclicLinearSolver`].
//!
//! Operates strictly over a compacted index of active relational variables
//! (`k <= O(|guards|)`) so worst-case complexity stays `O((k + m) log k)`
//! independent of the ambient environment size `env.len()`.

use zed_hash::FastHashMap;
use zed_num::{Int, Rat};

use crate::acyclic_lin::{AcyclicLinearSolver, LinearSolution};
use crate::bound::Bound;
use crate::constraint::{CmpOp, LinearConstraint, LinearTerm, UtvpiConstraint, VarId};
use crate::interval::Interval;
use crate::preimage::Guard;
use crate::product::{IntDomain, ScalarDomain};
use crate::refusal::DomainRefusal;
use crate::utvpi::{UtvpiSolution, UtvpiSolver};

/// Maximum alternating UTVPI <-> AcyclicLinear tightening rounds.
const MAX_REL_ROUNDS: usize = 2;

/// Translates a relational [`Guard`] into zero or more exact [`UtvpiConstraint`]s
/// when it fits cleanly inside the UTVPI fragment.
#[must_use]
pub fn guard_to_utvpi(guard: &Guard) -> Vec<UtvpiConstraint> {
    match guard {
        Guard::VarCmpConst { var, op, rhs } => match op {
            CmpOp::Le => vec![UtvpiConstraint::upper(*var, rhs.clone())],
            CmpOp::Lt => vec![UtvpiConstraint::upper(*var, rhs.sub(&Int::one()))],
            CmpOp::Ge => vec![UtvpiConstraint::lower(*var, rhs.clone())],
            CmpOp::Gt => vec![UtvpiConstraint::lower(*var, rhs.add(&Int::one()))],
            CmpOp::Eq => vec![
                UtvpiConstraint::upper(*var, rhs.clone()),
                UtvpiConstraint::lower(*var, rhs.clone()),
            ],
            CmpOp::Ne => Vec::new(),
        },
        Guard::AddCmpConst { x, y, op, rhs } => match op {
            CmpOp::Le => vec![UtvpiConstraint::sum(*x, *y, rhs.clone())],
            CmpOp::Lt => vec![UtvpiConstraint::sum(*x, *y, rhs.sub(&Int::one()))],
            CmpOp::Ge => vec![UtvpiConstraint::neg_sum(*x, *y, rhs.neg())],
            CmpOp::Gt => vec![UtvpiConstraint::neg_sum(*x, *y, rhs.add(&Int::one()).neg())],
            CmpOp::Eq => vec![
                UtvpiConstraint::sum(*x, *y, rhs.clone()),
                UtvpiConstraint::neg_sum(*x, *y, rhs.neg()),
            ],
            CmpOp::Ne => Vec::new(),
        },
        Guard::SubCmpConst { x, y, op, rhs } => match op {
            CmpOp::Le => vec![UtvpiConstraint::diff(*x, *y, rhs.clone())],
            CmpOp::Lt => vec![UtvpiConstraint::diff(*x, *y, rhs.sub(&Int::one()))],
            CmpOp::Ge => vec![UtvpiConstraint::diff(*y, *x, rhs.neg())],
            CmpOp::Gt => vec![UtvpiConstraint::diff(*y, *x, rhs.add(&Int::one()).neg())],
            CmpOp::Eq => vec![
                UtvpiConstraint::diff(*x, *y, rhs.clone()),
                UtvpiConstraint::diff(*y, *x, rhs.neg()),
            ],
            CmpOp::Ne => Vec::new(),
        },
        Guard::VarCmpVar { x, op, y } => match op {
            CmpOp::Le => vec![UtvpiConstraint::diff(*x, *y, Int::zero())],
            CmpOp::Lt => vec![UtvpiConstraint::diff(*x, *y, Int::from(-1))],
            CmpOp::Ge => vec![UtvpiConstraint::diff(*y, *x, Int::zero())],
            CmpOp::Gt => vec![UtvpiConstraint::diff(*y, *x, Int::from(-1))],
            CmpOp::Eq => vec![
                UtvpiConstraint::diff(*x, *y, Int::zero()),
                UtvpiConstraint::diff(*y, *x, Int::zero()),
            ],
            CmpOp::Ne => Vec::new(),
        },
        Guard::Linear(lc) => linear_to_utvpi(lc),
        Guard::ScaleCmpConst { .. } | Guard::ModEq { .. } => Vec::new(),
    }
}

/// Converts a scalar or relational [`Guard`] into an exact [`LinearConstraint`]
/// when representable as a linear inequality/equality over [`Rat`].
#[must_use]
pub fn guard_to_linear(guard: &Guard) -> Option<LinearConstraint> {
    let one = Rat::one();
    let neg_one = Rat::from_int(Int::from(-1));
    match guard {
        Guard::VarCmpConst { var, op, rhs } => Some(LinearConstraint::new(
            vec![LinearTerm {
                var: *var,
                coeff: one,
            }],
            *op,
            Rat::from_int(rhs.clone()),
        )),
        Guard::AddCmpConst { x, y, op, rhs } => Some(LinearConstraint::new(
            vec![
                LinearTerm {
                    var: *x,
                    coeff: one.clone(),
                },
                LinearTerm {
                    var: *y,
                    coeff: one,
                },
            ],
            *op,
            Rat::from_int(rhs.clone()),
        )),
        Guard::SubCmpConst { x, y, op, rhs } => Some(LinearConstraint::new(
            vec![
                LinearTerm {
                    var: *x,
                    coeff: one,
                },
                LinearTerm {
                    var: *y,
                    coeff: neg_one,
                },
            ],
            *op,
            Rat::from_int(rhs.clone()),
        )),
        Guard::ScaleCmpConst { coeff, x, op, rhs } => Some(LinearConstraint::new(
            vec![LinearTerm {
                var: *x,
                coeff: Rat::from_int(coeff.clone()),
            }],
            *op,
            Rat::from_int(rhs.clone()),
        )),
        Guard::VarCmpVar { x, op, y } => Some(LinearConstraint::new(
            vec![
                LinearTerm {
                    var: *x,
                    coeff: one,
                },
                LinearTerm {
                    var: *y,
                    coeff: neg_one,
                },
            ],
            *op,
            Rat::zero(),
        )),
        Guard::Linear(lc) => Some(lc.clone()),
        Guard::ModEq { .. } => None,
    }
}

/// Translates a [`LinearConstraint`] into [`UtvpiConstraint`]s when it falls
/// inside the exact unit two-variable integer fragment (`|c_i| == 1`, integer
/// `rhs`, `op != Ne`).
#[must_use]
pub(crate) fn linear_to_utvpi(lc: &LinearConstraint) -> Vec<UtvpiConstraint> {
    if lc.op == CmpOp::Ne || !lc.rhs.is_integer() {
        return Vec::new();
    }
    let rhs = lc.rhs.floor();
    let unit_sign = |r: &Rat| -> Option<i8> {
        if *r == Rat::one() {
            Some(1)
        } else if *r == Rat::from_int(Int::from(-1)) {
            Some(-1)
        } else {
            None
        }
    };
    match lc.terms.as_slice() {
        [t] => match unit_sign(&t.coeff) {
            Some(1) => guard_to_utvpi(&Guard::VarCmpConst {
                var: t.var,
                op: lc.op,
                rhs,
            }),
            Some(-1) => guard_to_utvpi(&Guard::VarCmpConst {
                var: t.var,
                op: lc.op.flip(),
                rhs: rhs.neg(),
            }),
            _ => Vec::new(),
        },
        [a, b] => match (unit_sign(&a.coeff), unit_sign(&b.coeff)) {
            (Some(1), Some(1)) => guard_to_utvpi(&Guard::AddCmpConst {
                x: a.var,
                y: b.var,
                op: lc.op,
                rhs,
            }),
            (Some(-1), Some(-1)) => guard_to_utvpi(&Guard::AddCmpConst {
                x: a.var,
                y: b.var,
                op: lc.op.flip(),
                rhs: rhs.neg(),
            }),
            (Some(1), Some(-1)) => guard_to_utvpi(&Guard::SubCmpConst {
                x: a.var,
                y: b.var,
                op: lc.op,
                rhs,
            }),
            (Some(-1), Some(1)) => guard_to_utvpi(&Guard::SubCmpConst {
                x: b.var,
                y: a.var,
                op: lc.op,
                rhs,
            }),
            _ => Vec::new(),
        },
        _ => Vec::new(),
    }
}

/// Validates variable bounds and nonzero coefficients of a [`Guard::Linear`].
pub(crate) fn validate_linear_guard(
    env: &[ScalarDomain],
    lc: &LinearConstraint,
) -> Result<(), DomainRefusal> {
    for term in &lc.terms {
        if (term.var.0 as usize) >= env.len() {
            return Err(DomainRefusal::var_out_of_bounds(term.var.0, env.len()));
        }
        if term.coeff.is_zero() {
            return Err(DomainRefusal::invalid_constraint(
                "linear constraint term has zero coefficient",
            ));
        }
    }
    Ok(())
}

/// Runs joint relational tightening over `guards` using [`UtvpiSolver`] and
/// [`AcyclicLinearSolver`] on compacted active variables.
///
/// Returns `Ok((true, changed))` when satisfiable (with `changed` indicating
/// whether any domain in `env` tightened) or `Ok((false, _))` when unsatisfiable.
pub(crate) fn solve_relational_guards(
    env: &mut [ScalarDomain],
    guards: &[Guard],
) -> Result<(bool, bool), DomainRefusal> {
    let collected = collect_relational_constraints(env, guards);
    if !collected.has_multi_var_utvpi && collected.linear_only.is_empty() {
        return Ok((true, false));
    }

    let mut map = LocalVarMap::default();
    let utvpi_local: Vec<UtvpiConstraint> =
        collected.utvpi.iter().map(|c| map.remap_utvpi(c)).collect();
    let linear_local: Vec<LinearConstraint> = collected
        .linear_only
        .iter()
        .map(|lc| map.remap_linear(lc))
        .collect();

    let mut any_changed = false;
    let has_utvpi = collected.has_multi_var_utvpi;
    let has_linear = !linear_local.is_empty();

    for round in 0..MAX_REL_ROUNDS {
        let mut round_changed = false;
        if has_utvpi {
            let (sat, ch) = run_utvpi_pass(env, &map.local_to_global, &utvpi_local)?;
            if !sat {
                return Ok((false, true));
            }
            round_changed |= ch;
        }
        if has_linear {
            let (sat, ch) = run_acyclic_linear_pass(env, &map.local_to_global, &linear_local)?;
            if !sat {
                return Ok((false, true));
            }
            round_changed |= ch;
        }
        any_changed |= round_changed;
        if !round_changed || (round == 0 && !(has_utvpi && has_linear)) {
            break;
        }
    }
    Ok((true, any_changed))
}

struct CollectedRel<'a> {
    utvpi: Vec<UtvpiConstraint>,
    linear_only: Vec<&'a LinearConstraint>,
    has_multi_var_utvpi: bool,
}

fn is_int_or_top(dom: &ScalarDomain) -> bool {
    matches!(dom, ScalarDomain::Int(_) | ScalarDomain::Top)
}

fn guard_all_int_or_top(env: &[ScalarDomain], guard: &Guard) -> bool {
    match guard {
        Guard::VarCmpConst { var, .. }
        | Guard::ScaleCmpConst { x: var, .. }
        | Guard::ModEq { x: var, .. } => is_int_or_top(&env[var.0 as usize]),
        Guard::AddCmpConst { x, y, .. }
        | Guard::SubCmpConst { x, y, .. }
        | Guard::VarCmpVar { x, y, .. } => {
            is_int_or_top(&env[x.0 as usize]) && is_int_or_top(&env[y.0 as usize])
        }
        Guard::Linear(lc) => lc
            .terms
            .iter()
            .all(|t| is_int_or_top(&env[t.var.0 as usize])),
    }
}

fn collect_relational_constraints<'a>(
    env: &[ScalarDomain],
    guards: &'a [Guard],
) -> CollectedRel<'a> {
    let mut utvpi = Vec::new();
    let mut linear_only = Vec::new();
    let mut has_multi_var_utvpi = false;

    for g in guards {
        if !guard_all_int_or_top(env, g) {
            continue;
        }
        let ucs = guard_to_utvpi(g);
        if !ucs.is_empty() {
            if matches!(g, Guard::Linear(_)) {
                has_multi_var_utvpi = true;
            }
            for c in ucs {
                if matches!(
                    c,
                    UtvpiConstraint::Diff { .. }
                        | UtvpiConstraint::Sum { .. }
                        | UtvpiConstraint::NegSum { .. }
                ) {
                    has_multi_var_utvpi = true;
                }
                utvpi.push(c);
            }
        } else if let Guard::Linear(lc) = g {
            linear_only.push(lc);
        }
    }
    CollectedRel {
        utvpi,
        linear_only,
        has_multi_var_utvpi,
    }
}

#[derive(Default)]
struct LocalVarMap {
    global_to_local: FastHashMap<u32, u32>,
    local_to_global: Vec<u32>,
}

impl LocalVarMap {
    fn intern(&mut self, global: VarId) -> VarId {
        if let Some(&loc) = self.global_to_local.get(&global.0) {
            return VarId(loc);
        }
        let loc = u32::try_from(self.local_to_global.len()).unwrap_or(u32::MAX);
        self.local_to_global.push(global.0);
        self.global_to_local.insert(global.0, loc);
        VarId(loc)
    }

    fn remap_utvpi(&mut self, c: &UtvpiConstraint) -> UtvpiConstraint {
        match c {
            UtvpiConstraint::Diff { x, y, bound } => {
                UtvpiConstraint::diff(self.intern(*x), self.intern(*y), bound.clone())
            }
            UtvpiConstraint::Sum { x, y, bound } => {
                UtvpiConstraint::sum(self.intern(*x), self.intern(*y), bound.clone())
            }
            UtvpiConstraint::NegSum { x, y, bound } => {
                UtvpiConstraint::neg_sum(self.intern(*x), self.intern(*y), bound.clone())
            }
            UtvpiConstraint::Upper { var, bound } => {
                UtvpiConstraint::upper(self.intern(*var), bound.clone())
            }
            UtvpiConstraint::Lower { var, bound } => {
                UtvpiConstraint::lower(self.intern(*var), bound.clone())
            }
        }
    }

    fn remap_linear(&mut self, lc: &LinearConstraint) -> LinearConstraint {
        let terms = lc
            .terms
            .iter()
            .map(|t| LinearTerm {
                var: self.intern(t.var),
                coeff: t.coeff.clone(),
            })
            .collect();
        LinearConstraint::new(terms, lc.op, lc.rhs.clone())
    }
}

fn run_utvpi_pass(
    env: &mut [ScalarDomain],
    local_to_global: &[u32],
    constraints: &[UtvpiConstraint],
) -> Result<(bool, bool), DomainRefusal> {
    let mut solver = UtvpiSolver::new(local_to_global.len());
    for (li, &g_raw) in local_to_global.iter().enumerate() {
        let lv = VarId(u32::try_from(li).unwrap_or(u32::MAX));
        if let ScalarDomain::Int(d) = &env[g_raw as usize] {
            if let Some(Bound::Finite(lo)) = d.interval().lo() {
                solver.add(UtvpiConstraint::lower(lv, lo.clone()))?;
            }
            if let Some(Bound::Finite(hi)) = d.interval().hi() {
                solver.add(UtvpiConstraint::upper(lv, hi.clone()))?;
            }
        }
    }
    for c in constraints {
        solver.add(c.clone())?;
    }
    match solver.solve()? {
        UtvpiSolution::Unsat => Ok((false, true)),
        UtvpiSolution::Sat { bounds, .. } => merge_bounds_into_env(env, local_to_global, &bounds),
    }
}

fn run_acyclic_linear_pass(
    env: &mut [ScalarDomain],
    local_to_global: &[u32],
    constraints: &[LinearConstraint],
) -> Result<(bool, bool), DomainRefusal> {
    let init_bounds: Vec<Interval> = local_to_global
        .iter()
        .map(|&g_raw| match &env[g_raw as usize] {
            ScalarDomain::Int(d) => d.interval().clone(),
            _ => Interval::top(),
        })
        .collect();
    let mut solver = AcyclicLinearSolver::with_bounds(init_bounds);
    for lc in constraints {
        solver.add(lc.clone())?;
    }
    match solver.solve()? {
        LinearSolution::Unsat => Ok((false, true)),
        LinearSolution::Narrowed { bounds } => merge_bounds_into_env(env, local_to_global, &bounds),
    }
}

fn merge_bounds_into_env(
    env: &mut [ScalarDomain],
    local_to_global: &[u32],
    bounds: &[Interval],
) -> Result<(bool, bool), DomainRefusal> {
    let mut changed = false;
    for (&g_raw, new_iv) in local_to_global.iter().zip(bounds.iter()) {
        let idx = g_raw as usize;
        match &env[idx] {
            ScalarDomain::Int(dom) => {
                let met_iv = dom.interval().meet(new_iv);
                let Some(reduced) =
                    IntDomain::reduce(met_iv, dom.congruence().clone(), dom.finite_set().cloned())
                else {
                    env[idx] = ScalarDomain::Bottom;
                    return Ok((false, true));
                };
                if reduced != *dom {
                    env[idx] = ScalarDomain::Int(reduced);
                    changed = true;
                }
            }
            ScalarDomain::Top if *new_iv != Interval::top() => {
                let next = ScalarDomain::int_interval(new_iv.clone());
                if next.is_bottom() {
                    env[idx] = ScalarDomain::Bottom;
                    return Ok((false, true));
                }
                env[idx] = next;
                changed = true;
            }
            _ => {}
        }
    }
    Ok((true, changed))
}
