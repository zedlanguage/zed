//! Exact backward preimage propagation for arithmetic and comparison guards.
//!
//! Tightens [`ScalarDomain`] environments under `x op c`, `x + y op c`,
//! `x - y op c`, `k * x op c`, `x % m == r`, and `x op y` guards, and converts
//! relational guards into [`crate::UtvpiConstraint`]s for joint relational solving.

use zed_num::{DEFAULT_CRT_MAX_BITS, Int, ceil_div, floor_div};

use crate::acyclic_lin::exclude_int;
use crate::congruence::Congruence;
use crate::constraint::{CmpOp, LinearConstraint, VarId};
use crate::interval::Interval;
use crate::preimage_float::{narrow_float_same_var, narrow_float_var_cmp_var};
use crate::preimage_rel::{solve_relational_guards, validate_linear_guard};
use crate::product::{IntDomain, ScalarDomain};
use crate::refusal::DomainRefusal;

pub use crate::preimage_float::narrow_float_cmp_const;
pub use crate::preimage_rel::{guard_to_linear, guard_to_utvpi};

/// Guard expression whose truth tightens variable domains via backward preimage.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Guard {
    /// `var op rhs`.
    VarCmpConst {
        /// Constrained variable.
        var: VarId,
        /// Comparison operator.
        op: CmpOp,
        /// Constant integer right-hand side.
        rhs: Int,
    },
    /// `x + y op rhs`.
    AddCmpConst {
        /// First summand variable.
        x: VarId,
        /// Second summand variable.
        y: VarId,
        /// Comparison operator.
        op: CmpOp,
        /// Constant integer right-hand side.
        rhs: Int,
    },
    /// `x - y op rhs`.
    SubCmpConst {
        /// Left variable.
        x: VarId,
        /// Subtracted variable.
        y: VarId,
        /// Comparison operator.
        op: CmpOp,
        /// Constant integer right-hand side.
        rhs: Int,
    },
    /// `coeff * x op rhs`.
    ScaleCmpConst {
        /// Constant integer multiplier.
        coeff: Int,
        /// Constrained variable.
        x: VarId,
        /// Comparison operator.
        op: CmpOp,
        /// Constant integer right-hand side.
        rhs: Int,
    },
    /// `x rem_euclid modulus == rem` (`modulus >= 1`).
    ModEq {
        /// Constrained variable.
        x: VarId,
        /// Strictly positive modulus.
        modulus: Int,
        /// Target Euclidean residue (`0 <= rem < modulus`).
        rem: Int,
    },
    /// `x op y`.
    VarCmpVar {
        /// Left variable.
        x: VarId,
        /// Comparison operator.
        op: CmpOp,
        /// Right variable.
        y: VarId,
    },
    /// General multi-variable linear guard `Σ (c_i * x_i) op rhs` narrowed via
    /// [`crate::UtvpiSolver`] / [`crate::AcyclicLinearSolver`].
    Linear(LinearConstraint),
}

/// Result of backward preimage narrowing over a [`ScalarDomain`] environment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PreimageOutcome {
    /// Guard is provably unsatisfiable in the given environment.
    Empty,
    /// Tightened per-variable [`ScalarDomain`]s.
    Narrowed(Vec<ScalarDomain>),
}

/// Tightens `env` by taking the sound backward preimage of `guard`.
pub fn narrow_guard(env: &[ScalarDomain], guard: &Guard) -> Result<PreimageOutcome, DomainRefusal> {
    narrow_guards(env, std::slice::from_ref(guard))
}

/// Narrowing over a conjunction of `guards` using scalar reduced-product
/// preimages coupled with joint [`crate::UtvpiSolver`] and
/// [`crate::AcyclicLinearSolver`] relational propagation in `<= O((k + m) log k)`.
pub fn narrow_guards(
    env: &[ScalarDomain],
    guards: &[Guard],
) -> Result<PreimageOutcome, DomainRefusal> {
    let mut next = env.to_vec();
    if next.iter().any(ScalarDomain::is_bottom) {
        return Ok(PreimageOutcome::Empty);
    }
    for guard in guards {
        if !apply_guard_in_place(&mut next, guard)? {
            return Ok(PreimageOutcome::Empty);
        }
    }
    let (sat, changed) = solve_relational_guards(&mut next, guards)?;
    if !sat {
        return Ok(PreimageOutcome::Empty);
    }
    if changed {
        for guard in guards {
            if needs_post_rel_recheck(guard) && !apply_guard_in_place(&mut next, guard)? {
                return Ok(PreimageOutcome::Empty);
            }
        }
    }
    Ok(PreimageOutcome::Narrowed(next))
}

const fn needs_post_rel_recheck(guard: &Guard) -> bool {
    match guard {
        Guard::ModEq { .. } => true,
        Guard::VarCmpConst { op, .. }
        | Guard::ScaleCmpConst { op, .. }
        | Guard::AddCmpConst { op, .. }
        | Guard::SubCmpConst { op, .. }
        | Guard::VarCmpVar { op, .. } => matches!(op, CmpOp::Ne | CmpOp::Eq),
        Guard::Linear(_) => false,
    }
}

fn check_var(env: &[ScalarDomain], v: VarId) -> Result<usize, DomainRefusal> {
    let idx = v.0 as usize;
    if idx >= env.len() {
        Err(DomainRefusal::var_out_of_bounds(v.0, env.len()))
    } else {
        Ok(idx)
    }
}

fn extract_int_domain(env: &[ScalarDomain], idx: usize) -> Option<IntDomain> {
    match &env[idx] {
        ScalarDomain::Int(d) => Some(d.clone()),
        ScalarDomain::Top => Some(IntDomain::top()),
        _ => None,
    }
}

fn apply_guard_in_place(env: &mut [ScalarDomain], guard: &Guard) -> Result<bool, DomainRefusal> {
    match guard {
        Guard::VarCmpConst { var, op, rhs } => {
            let idx = check_var(env, *var)?;
            let Some(dom) = extract_int_domain(env, idx) else {
                return Ok(true);
            };
            Ok(store_int_opt(
                env,
                idx,
                narrow_int_cmp_const(&dom, *op, rhs),
            ))
        }
        Guard::ScaleCmpConst { coeff, x, op, rhs } => {
            let idx = check_var(env, *x)?;
            let Some(dom) = extract_int_domain(env, idx) else {
                return Ok(true);
            };
            Ok(store_int_opt(
                env,
                idx,
                narrow_scale_cmp_const(&dom, coeff, *op, rhs),
            ))
        }
        Guard::ModEq { x, modulus, rem } => {
            if !modulus.is_positive() {
                return Err(DomainRefusal::invalid_constraint(
                    "ModEq guard requires a strictly positive modulus",
                ));
            }
            if rem.is_negative() || rem >= modulus {
                return Ok(false);
            }
            let idx = check_var(env, *x)?;
            let Some(dom) = extract_int_domain(env, idx) else {
                return Ok(true);
            };
            let target = IntDomain::reduce(
                Interval::top(),
                Congruence::new(modulus.clone(), rem.clone()),
                None,
            );
            let Some(t) = target else {
                return Ok(false);
            };
            let met = dom.meet(&t, DEFAULT_CRT_MAX_BITS)?;
            Ok(store_int_opt(env, idx, met))
        }
        Guard::AddCmpConst { x, y, op, rhs } => narrow_add_sub(env, *x, *y, *op, rhs, true),
        Guard::SubCmpConst { x, y, op, rhs } => narrow_add_sub(env, *x, *y, *op, rhs, false),
        Guard::VarCmpVar { x, op, y } => narrow_var_cmp_var(env, *x, *op, *y),
        Guard::Linear(lc) => {
            validate_linear_guard(env, lc)?;
            Ok(true)
        }
    }
}

fn store_int_opt(env: &mut [ScalarDomain], idx: usize, dom: Option<IntDomain>) -> bool {
    match dom {
        Some(d) => {
            env[idx] = ScalarDomain::Int(d);
            true
        }
        None => {
            env[idx] = ScalarDomain::Bottom;
            false
        }
    }
}

fn narrow_int_cmp_const(dom: &IntDomain, op: CmpOp, rhs: &Int) -> Option<IntDomain> {
    let (new_iv, new_finite) = match op {
        CmpOp::Eq => (
            dom.interval().meet(&Interval::singleton(rhs.clone())),
            dom.finite_set().cloned(),
        ),
        CmpOp::Ne => (
            exclude_int(dom.interval(), rhs),
            dom.finite_set().map(|s| s.without(rhs)),
        ),
        CmpOp::Le => (
            dom.interval().meet(&Interval::at_most(rhs.clone())),
            dom.finite_set().cloned(),
        ),
        CmpOp::Lt => (
            dom.interval()
                .meet(&Interval::at_most(rhs.sub(&Int::one()))),
            dom.finite_set().cloned(),
        ),
        CmpOp::Ge => (
            dom.interval().meet(&Interval::at_least(rhs.clone())),
            dom.finite_set().cloned(),
        ),
        CmpOp::Gt => (
            dom.interval()
                .meet(&Interval::at_least(rhs.add(&Int::one()))),
            dom.finite_set().cloned(),
        ),
    };
    IntDomain::reduce(new_iv, dom.congruence().clone(), new_finite)
}

fn narrow_scale_cmp_const(dom: &IntDomain, coeff: &Int, op: CmpOp, rhs: &Int) -> Option<IntDomain> {
    if coeff.is_zero() {
        let holds = match op {
            CmpOp::Lt => Int::zero() < *rhs,
            CmpOp::Le => Int::zero() <= *rhs,
            CmpOp::Eq => rhs.is_zero(),
            CmpOp::Ne => !rhs.is_zero(),
            CmpOp::Ge => Int::zero() >= *rhs,
            CmpOp::Gt => Int::zero() > *rhs,
        };
        return holds.then(|| dom.clone());
    }
    let (a, eff_op, b) = if coeff.is_negative() {
        (coeff.neg(), op.flip(), rhs.neg())
    } else {
        (coeff.clone(), op, rhs.clone())
    };
    // Now `a > 0` and constraint is `a * x eff_op b`.
    match eff_op {
        CmpOp::Eq => {
            if !b.rem_positive(&a).is_ok_and(|r| r.is_zero()) {
                return None;
            }
            let exact = floor_div(&b, &a).unwrap_or_default();
            narrow_int_cmp_const(dom, CmpOp::Eq, &exact)
        }
        CmpOp::Ne => {
            if !b.rem_positive(&a).is_ok_and(|r| r.is_zero()) {
                return Some(dom.clone());
            }
            let exact = floor_div(&b, &a).unwrap_or_default();
            narrow_int_cmp_const(dom, CmpOp::Ne, &exact)
        }
        CmpOp::Le => {
            let hi = floor_div(&b, &a).unwrap_or_default();
            narrow_int_cmp_const(dom, CmpOp::Le, &hi)
        }
        CmpOp::Lt => {
            let hi = floor_div(&b.sub(&Int::one()), &a).unwrap_or_default();
            narrow_int_cmp_const(dom, CmpOp::Le, &hi)
        }
        CmpOp::Ge => {
            let lo = ceil_div(&b, &a).unwrap_or_default();
            narrow_int_cmp_const(dom, CmpOp::Ge, &lo)
        }
        CmpOp::Gt => {
            let lo = ceil_div(&b.add(&Int::one()), &a).unwrap_or_default();
            narrow_int_cmp_const(dom, CmpOp::Ge, &lo)
        }
    }
}

fn narrow_add_sub(
    env: &mut [ScalarDomain],
    x: VarId,
    y: VarId,
    op: CmpOp,
    rhs: &Int,
    is_add: bool,
) -> Result<bool, DomainRefusal> {
    let ix = check_var(env, x)?;
    let iy = check_var(env, y)?;
    let (Some(dx), Some(dy)) = (extract_int_domain(env, ix), extract_int_domain(env, iy)) else {
        return Ok(true);
    };
    if x == y {
        let coeff = if is_add { Int::from(2) } else { Int::zero() };
        return Ok(store_int_opt(
            env,
            ix,
            narrow_scale_cmp_const(&dx, &coeff, op, rhs),
        ));
    }
    let rhs_iv = match op {
        CmpOp::Eq => Interval::singleton(rhs.clone()),
        CmpOp::Le => Interval::at_most(rhs.clone()),
        CmpOp::Lt => Interval::at_most(rhs.sub(&Int::one())),
        CmpOp::Ge => Interval::at_least(rhs.clone()),
        CmpOp::Gt => Interval::at_least(rhs.add(&Int::one())),
        CmpOp::Ne => {
            let sum = if is_add {
                dx.interval().add(dy.interval())
            } else {
                dx.interval().sub(dy.interval())
            };
            return Ok(sum.as_singleton() != Some(rhs));
        }
    };
    let (target_x, target_y) = if is_add {
        (rhs_iv.sub(dy.interval()), rhs_iv.sub(dx.interval()))
    } else {
        (rhs_iv.add(dy.interval()), dx.interval().sub(&rhs_iv))
    };
    let Some((cx, cy)) = meet_add_sub_congruences(&dx, &dy, op, rhs, is_add)? else {
        env[ix] = ScalarDomain::Bottom;
        env[iy] = ScalarDomain::Bottom;
        return Ok(false);
    };
    let nx = IntDomain::reduce(dx.interval().meet(&target_x), cx, dx.finite_set().cloned());
    if !store_int_opt(env, ix, nx) {
        return Ok(false);
    }
    let ny = IntDomain::reduce(dy.interval().meet(&target_y), cy, dy.finite_set().cloned());
    Ok(store_int_opt(env, iy, ny))
}

fn meet_add_sub_congruences(
    dx: &IntDomain,
    dy: &IntDomain,
    op: CmpOp,
    rhs: &Int,
    is_add: bool,
) -> Result<Option<(Congruence, Congruence)>, DomainRefusal> {
    if op != CmpOp::Eq {
        return Ok(Some((dx.congruence().clone(), dy.congruence().clone())));
    }
    let rc = Congruence::singleton(rhs.clone());
    let (target_cx, target_cy) = if is_add {
        (rc.sub(dy.congruence()), rc.sub(dx.congruence()))
    } else {
        (rc.add(dy.congruence()), dx.congruence().sub(&rc))
    };
    let Some(mx) = dx.congruence().meet(&target_cx, DEFAULT_CRT_MAX_BITS)? else {
        return Ok(None);
    };
    let Some(my) = dy.congruence().meet(&target_cy, DEFAULT_CRT_MAX_BITS)? else {
        return Ok(None);
    };
    Ok(Some((mx, my)))
}

fn narrow_var_cmp_var(
    env: &mut [ScalarDomain],
    x: VarId,
    op: CmpOp,
    y: VarId,
) -> Result<bool, DomainRefusal> {
    let ix = check_var(env, x)?;
    let iy = check_var(env, y)?;
    if x == y {
        if let Some(holds) = narrow_float_same_var(env, ix, op) {
            return Ok(holds);
        }
        let holds = match &env[ix] {
            ScalarDomain::Top => !matches!(op, CmpOp::Lt | CmpOp::Gt),
            _ => matches!(op, CmpOp::Eq | CmpOp::Le | CmpOp::Ge),
        };
        if !holds {
            env[ix] = ScalarDomain::Bottom;
        }
        return Ok(holds);
    }
    if let Some(holds) = narrow_float_var_cmp_var(env, ix, op, iy) {
        return Ok(holds);
    }
    if op == CmpOp::Eq {
        let met = env[ix].meet(&env[iy], DEFAULT_CRT_MAX_BITS)?;
        if met.is_bottom() {
            env[ix] = ScalarDomain::Bottom;
            env[iy] = ScalarDomain::Bottom;
            return Ok(false);
        }
        env[ix] = met.clone();
        env[iy] = met;
        return Ok(true);
    }
    if !matches!(env[ix], ScalarDomain::Int(_)) && !matches!(env[iy], ScalarDomain::Int(_)) {
        return Ok(true);
    }
    let (Some(dx), Some(dy)) = (extract_int_domain(env, ix), extract_int_domain(env, iy)) else {
        return Ok(true);
    };
    if op == CmpOp::Ne {
        if let Some(vy) = dy.interval().as_singleton()
            && !store_int_opt(env, ix, narrow_int_cmp_const(&dx, CmpOp::Ne, vy))
        {
            return Ok(false);
        }
        if let Some(vx) = dx.interval().as_singleton()
            && !store_int_opt(env, iy, narrow_int_cmp_const(&dy, CmpOp::Ne, vx))
        {
            return Ok(false);
        }
        return Ok(true);
    }
    narrow_add_sub(env, x, y, op, &Int::zero(), false)
}
