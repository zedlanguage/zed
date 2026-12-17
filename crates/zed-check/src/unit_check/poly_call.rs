//! Polymorphic unit call instantiation enforcing `§4.1`, `§4.7` (no unit-variable
//! rescaling), `§4.10.3` (no point unit in product), and `§4.12.5` (no log unit var).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_domains::units::{
    GradedUnit, Unit, UnitError, UnitInferSolver, UnitSolution, UnitTerm, UnitVarId, UnitVec,
};
use zed_domains::units_affine::{AffinePointOp, LogUnitOp, check_log_op, check_point_op};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_num::Rat;
use zed_span::Span;

use super::convert::{CheckedRescale, affine_error_to_diag, check_arg_rescale};
use super::model::{QuantityType, RescaleSite, UnitOrigin};
use super::poly::{
    InstantiatedCall, PolyParamSpec, PolyUnitScheme, PolyUnitType, poly_solver_err_to_diag,
};
use super::{E_UNIT_POLYMORPHIC_ERROR, UnitCheckEnv};

struct CallInstState {
    solver: UnitInferSolver,
    point_bindings: FastHashMap<UnitVarId, Unit>,
    linear_bindings: FastHashMap<UnitVarId, Unit>,
    kind_bindings: FastHashMap<UnitVarId, Option<SymId>>,
    arg_rescales: Vec<Option<CheckedRescale>>,
}

/// Instantiates a polymorphic [`PolyUnitScheme`] against concrete call arguments
/// (`§4.1`, `§4.7`, `§4.10.3`, `§4.12.5`).
pub fn instantiate_poly_call(
    env: &UnitCheckEnv,
    scheme: &PolyUnitScheme,
    args: &[QuantityType],
    interner: &Interner,
    span: Span,
) -> Result<InstantiatedCall, Box<DiagDoc>> {
    if args.len() != scheme.params.len() {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_POLYMORPHIC_ERROR,
            span,
            format!(
                "call arity mismatch: expected {} argument(s), found {}",
                scheme.params.len(),
                args.len()
            ),
        )));
    }
    let mut state = CallInstState {
        solver: UnitInferSolver::new(),
        point_bindings: FastHashMap::default(),
        linear_bindings: FastHashMap::default(),
        kind_bindings: FastHashMap::default(),
        arg_rescales: Vec::with_capacity(args.len()),
    };
    let max_var = scheme
        .quantified_vars
        .iter()
        .map(|v| v.0 + 1)
        .max()
        .unwrap_or(0);
    state.solver.ensure_vars(max_var);

    for (param, arg) in scheme.params.iter().zip(args) {
        bind_one_arg(env, scheme, param, arg, &mut state, interner, span)?;
    }

    let sol = state
        .solver
        .solve()
        .map_err(|err| Box::new(poly_call_mismatch_diag(env, err, interner, span)))?;
    let mut var_bindings = Vec::with_capacity(scheme.quantified_vars.len());
    for &v in &scheme.quantified_vars {
        let bound_u =
            resolve_bound_var(v, &sol, &state.point_bindings, &state.kind_bindings, span)?;
        var_bindings.push((v, bound_u));
    }
    let ret_u = materialize_ret_unit(
        &scheme.ret_unit,
        &sol,
        &state.point_bindings,
        &state.kind_bindings,
        &scheme.product_vars,
        span,
    )?;
    let result = QuantityType {
        numeric: scheme.ret_numeric,
        unit: Some(GradedUnit {
            unit: ret_u,
            assumed: scheme.ret_assumed,
        }),
        origin: UnitOrigin::Derived,
        written: None,
        const_val: None,
        int_bounds: None,
    };
    Ok(InstantiatedCall {
        var_bindings,
        arg_rescales: state.arg_rescales,
        result,
    })
}

fn bind_one_arg(
    env: &UnitCheckEnv,
    scheme: &PolyUnitScheme,
    param: &PolyParamSpec,
    arg: &QuantityType,
    state: &mut CallInstState,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if arg.numeric != param.numeric {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_POLYMORPHIC_ERROR,
            span,
            format!(
                "polymorphic argument numeric mismatch: expected `{}`, found `{}`",
                param.numeric.name(),
                arg.numeric.name()
            ),
        )));
    }
    match &param.unit {
        PolyUnitType::Concrete(u) => {
            let target = GradedUnit {
                unit: u.clone(),
                assumed: param.assumed,
            };
            let resc = check_arg_rescale(
                env,
                arg,
                Some(&target),
                param.numeric,
                false,
                RescaleSite::Parameter,
                interner,
                span,
            )?;
            state.arg_rescales.push(Some(resc));
        }
        PolyUnitType::Term { term, kind } if term.is_concrete() => {
            let target = GradedUnit {
                unit: Unit::linear(term.known.clone(), *kind),
                assumed: param.assumed,
            };
            let resc = check_arg_rescale(
                env,
                arg,
                Some(&target),
                param.numeric,
                false,
                RescaleSite::Parameter,
                interner,
                span,
            )?;
            state.arg_rescales.push(Some(resc));
        }
        PolyUnitType::Term { term, kind } => {
            constrain_poly_arg(env, scheme, term, *kind, arg, state, interner, span)?;
            state.arg_rescales.push(None);
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "polymorphic arg constraint enforces log/point/kind rules and linear unification"
)]
fn constrain_poly_arg(
    env: &UnitCheckEnv,
    scheme: &PolyUnitScheme,
    term: &UnitTerm,
    fixed_kind: Option<SymId>,
    arg: &QuantityType,
    state: &mut CallInstState,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let arg_u = arg.effective_unit();
    if arg_u.is_log() {
        let _ = check_log_op(&LogUnitOp::InstantiateVar, &arg_u, None).map_err(|err| {
            Box::new(affine_error_to_diag(
                E_UNIT_POLYMORPHIC_ERROR,
                env,
                err,
                interner,
                span,
            ))
        })?;
    }
    let single_var = single_unit_var(term);
    if arg_u.is_point() {
        return constrain_point_arg(
            env, scheme, term, fixed_kind, single_var, arg_u, state, interner, span,
        );
    }
    if let Some(v) = single_var
        && let Some(prev_pt) = state.point_bindings.get(&v)
    {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_POLYMORPHIC_ERROR,
            span,
            format!(
                "unit variable `u{}` bound to point unit `{}`, cannot also match linear `{}`",
                v.0,
                env.format_unit_diag(prev_pt, interner),
                env.format_unit_diag(&arg_u, interner),
            ),
        )));
    }
    check_poly_kind(
        env,
        fixed_kind,
        single_var,
        &arg_u,
        &mut state.kind_bindings,
        interner,
        span,
    )?;
    if let Some(v) = single_var {
        state
            .linear_bindings
            .entry(v)
            .or_insert_with(|| arg_u.clone());
    }
    state
        .solver
        .add_eq(term.clone(), UnitTerm::known(arg_u.vec));
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "point-arg check verifies pass-through eligibility and consistent binding"
)]
fn constrain_point_arg(
    env: &UnitCheckEnv,
    scheme: &PolyUnitScheme,
    term: &UnitTerm,
    fixed_kind: Option<SymId>,
    single_var: Option<UnitVarId>,
    arg_u: Unit,
    state: &mut CallInstState,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let allow = single_var.filter(|v| fixed_kind.is_none() && !scheme.product_vars.contains(v));
    let Some(v) = allow else {
        let _ = check_point_op(
            env.registry(),
            interner,
            AffinePointOp::InstantiateVarInProduct,
            &arg_u,
            None,
        )
        .map_err(|err| {
            Box::new(affine_error_to_diag(
                E_UNIT_POLYMORPHIC_ERROR,
                env,
                err,
                interner,
                span,
            ))
        })?;
        return Ok(());
    };
    if let Some(prev_lin) = state.linear_bindings.get(&v) {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_POLYMORPHIC_ERROR,
            span,
            format!(
                "unit variable `u{}` bound to linear unit `{}`, cannot also match point `{}`",
                v.0,
                env.format_unit_diag(prev_lin, interner),
                env.format_unit_diag(&arg_u, interner),
            ),
        )));
    }
    if let Some(prev) = state.point_bindings.get(&v)
        && prev != &arg_u
    {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_POLYMORPHIC_ERROR,
            span,
            format!(
                "conflicting point-unit instantiation for unit variable `u{}`: `{}` vs `{}`",
                v.0,
                env.format_unit_diag(prev, interner),
                env.format_unit_diag(&arg_u, interner),
            ),
        )));
    }
    state.point_bindings.insert(v, arg_u.clone());
    state
        .solver
        .add_eq(term.clone(), UnitTerm::known(arg_u.vec));
    Ok(())
}

fn check_poly_kind(
    env: &UnitCheckEnv,
    fixed_kind: Option<SymId>,
    single_var: Option<UnitVarId>,
    arg_u: &Unit,
    kind_bindings: &mut FastHashMap<UnitVarId, Option<SymId>>,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if let Some(fk) = fixed_kind {
        if arg_u.kind != Some(fk) {
            return Err(Box::new(DiagDoc::error(
                E_UNIT_POLYMORPHIC_ERROR,
                span,
                format!(
                    "polymorphic unit kind mismatch: expected `#{}`, found `{}`",
                    interner.resolve(fk).unwrap_or("kind"),
                    env.format_unit_diag(arg_u, interner),
                ),
            )));
        }
    } else if let Some(v) = single_var {
        if let Some(&prev_k) = kind_bindings.get(&v) {
            if prev_k != arg_u.kind {
                return Err(Box::new(DiagDoc::error(
                    E_UNIT_POLYMORPHIC_ERROR,
                    span,
                    format!(
                        "conflicting unit kinds for unit variable `u{}` (use explicit `.to(...)`)",
                        v.0
                    ),
                )));
            }
        } else {
            kind_bindings.insert(v, arg_u.kind);
        }
    } else if arg_u.kind.is_some() {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_POLYMORPHIC_ERROR,
            span,
            format!(
                "polymorphic compound unit parameter cannot accept kinded unit `{}` (use explicit \
                    `.to(...)`)",
                env.format_unit_diag(arg_u, interner),
            ),
        )));
    }
    Ok(())
}

fn single_unit_var(term: &UnitTerm) -> Option<UnitVarId> {
    if term.known.is_one() && term.vars.len() == 1 && term.vars[0].1 == Rat::one() {
        Some(term.vars[0].0)
    } else {
        None
    }
}

fn resolve_bound_var(
    v: UnitVarId,
    sol: &UnitSolution,
    point_bindings: &FastHashMap<UnitVarId, Unit>,
    kind_bindings: &FastHashMap<UnitVarId, Option<SymId>>,
    span: Span,
) -> Result<Unit, Box<DiagDoc>> {
    if let Some(pt) = point_bindings.get(&v) {
        return Ok(pt.clone());
    }
    let Some(t) = sol.get(v) else {
        return Ok(Unit::one());
    };
    if !t.is_concrete() {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_POLYMORPHIC_ERROR,
            span,
            format!("unit variable `u{}` is unconstrained at call site", v.0),
        )));
    }
    let kind = kind_bindings.get(&v).copied().flatten();
    Ok(Unit::linear(t.known.clone(), kind))
}

fn materialize_ret_unit(
    ret: &PolyUnitType,
    sol: &UnitSolution,
    point_bindings: &FastHashMap<UnitVarId, Unit>,
    kind_bindings: &FastHashMap<UnitVarId, Option<SymId>>,
    product_vars: &FastHashSet<UnitVarId>,
    span: Span,
) -> Result<Unit, Box<DiagDoc>> {
    match ret {
        PolyUnitType::Concrete(u) => Ok(u.clone()),
        PolyUnitType::Term { term, kind } => {
            if let Some(v) = single_unit_var(term)
                && let Some(pt) = point_bindings.get(&v)
            {
                return Ok(pt.clone());
            }
            let applied = sol.apply(term);
            if !applied.is_concrete() {
                return Err(Box::new(DiagDoc::error(
                    E_UNIT_POLYMORPHIC_ERROR,
                    span,
                    "polymorphic return unit still contains unresolved unit variable(s)",
                )));
            }
            let out_kind = if kind.is_some() {
                *kind
            } else if let Some(v) = single_unit_var(term)
                && !product_vars.contains(&v)
            {
                kind_bindings.get(&v).copied().flatten()
            } else {
                None
            };
            Ok(Unit::linear(applied.known, out_kind))
        }
    }
}

fn poly_call_mismatch_diag(
    env: &UnitCheckEnv,
    err: UnitError,
    interner: &Interner,
    span: Span,
) -> DiagDoc {
    let mut doc = poly_solver_err_to_diag(env, err.clone(), interner, span);
    if let UnitError::DimensionMismatch { mismatch, .. } = err {
        let base_exp = env.registry().expand_vec_to_base(&mismatch);
        if base_exp.base_vec == UnitVec::one() {
            doc = doc
                .with_note(
                    "arguments share the same base dimension but differ in scale; unit-variable \
                        parameters never implicitly rescale (§4.7)",
                )
                .with_repair(
                    RepairOption::single(
                        span,
                        ".to(...)",
                        "convert arguments to a common unit explicitly via `.to(...)`",
                    )
                    .with_safety(RepairSafety::BehaviorPreserving),
                );
        }
    }
    doc
}
