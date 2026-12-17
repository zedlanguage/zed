//! Subtyping & diagnostic helpers for higher-order function-parameter unit checking
//! (`design/04-04 §4.6`, line 498).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::GradedUnit;
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Param, TypeId};
use zed_types::TypeNode;

use super::extract_arrow_units;
use super::ho_fn::{HoFnUnits, HoParamUnit};
use super::sigs::{Shared, TupleElemUnit, UnitCallee};
use crate::unit_check::{
    E_UNIT_MISMATCH, QuantityType, UnitCheckEnv, fn_param_subtype_ok, fn_return_subtype_ok,
};

fn describe_opt_graded(
    env: &UnitCheckEnv,
    graded: Option<&GradedUnit>,
    interner: &Interner,
) -> String {
    match graded {
        None => "unitless".to_owned(),
        Some(g) => {
            let rendered = env.format_unit_diag(&g.unit, interner);
            if g.assumed {
                format!("assumedUnits(\"{rendered}\")")
            } else {
                format!("units(\"{rendered}\")")
            }
        }
    }
}

/// Records the full [`HoFnUnits`] signature (including nested arrow parameters and returns) for
/// declared function or method `def`.
#[expect(
    clippy::too_many_arguments,
    reason = "assembles declared function HoFnUnits from pre-graded scalar params and AST return"
)]
pub(super) fn register_fn_ho_def(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    def: DefId,
    params: &[Param],
    slot_sig: &[Option<usize>],
    sig_params: &[QuantityType],
    is_method: bool,
    ret_ty: Option<TypeId>,
    ret_scalar: Option<QuantityType>,
    ret_tuple: Option<Vec<Option<TupleElemUnit>>>,
    span: Span,
) {
    let offset = usize::from(is_method);
    let mut ho_params = Vec::with_capacity(params.len());
    let mut has_units =
        ret_scalar.is_some() || ret_tuple.as_ref().is_some_and(|ts| tuple_has_units(ts));
    let mut has_numeric = has_units;
    for (idx, p) in params.iter().enumerate() {
        let p_def = sh.binders.get(&(p.name, p.span)).copied();
        if let Some(inner) = p_def.and_then(|d| sh.ho_fn_defs.get(&d)).cloned() {
            has_units |= inner.has_units;
            has_numeric |= inner.has_numeric;
            ho_params.push(HoParamUnit::Fn(Box::new(inner)));
        } else {
            let q = slot_sig
                .get(offset + idx)
                .copied()
                .flatten()
                .and_then(|k| sig_params.get(k).cloned());
            has_units |= q.is_some();
            has_numeric |= q.is_some() || p_def.and_then(|d| sh.numeric_of_def(d)).is_some();
            ho_params.push(HoParamUnit::Scalar(q));
        }
    }
    let ret_fn = ret_ty.and_then(|rt| {
        let TypeNode::Fn { ret: sem_ret, .. } =
            sh.typed.def_type(def).and_then(|t| sh.typed.arena.get(t))?
        else {
            return None;
        };
        extract_arrow_units(sh, env, rt, *sem_ret, span, 0).map(Box::new)
    });
    if let Some(rf) = &ret_fn {
        has_units |= rf.has_units;
        has_numeric |= rf.has_numeric;
    }
    if has_units || has_numeric {
        sh.ho_fn_defs.insert(
            def,
            HoFnUnits {
                params: ho_params,
                ret_scalar,
                ret_tuple,
                ret_fn,
                has_units,
                has_numeric,
            },
        );
    }
}

/// Builds an unannotated [`HoFnUnits`] fallback for a function `def` without unit annotations.
pub(super) fn unannotated_fn_units(sh: &Shared<'_>, def: DefId) -> Option<HoFnUnits> {
    let TypeNode::Fn { params, ret, .. } =
        sh.typed.def_type(def).and_then(|t| sh.typed.arena.get(t))?
    else {
        return None;
    };
    let ret_tuple = match sh.typed.arena.get(*ret) {
        Some(TypeNode::Tuple(es)) => Some(vec![None; es.len()]),
        _ => None,
    };
    Some(HoFnUnits {
        params: vec![HoParamUnit::Scalar(None); params.len()],
        ret_scalar: None,
        ret_tuple,
        ret_fn: None,
        has_units: false,
        has_numeric: true,
    })
}

/// Converts a registered [`UnitCallee`] into a normalized [`HoFnUnits`] signature.
pub(super) fn callee_to_ho(c: &UnitCallee) -> HoFnUnits {
    let offset = usize::from(c.is_method);
    let params: Vec<HoParamUnit> = c
        .slot_sig
        .iter()
        .skip(offset)
        .map(|slot| HoParamUnit::Scalar(slot.and_then(|k| c.param_q.get(k).cloned())))
        .collect();
    let has_units = params.iter().any(HoParamUnit::has_units)
        || c.ret.is_some()
        || c.tuple_ret.as_ref().is_some_and(|ts| tuple_has_units(ts));
    HoFnUnits {
        params,
        ret_scalar: c.ret.clone(),
        ret_tuple: c.tuple_ret.clone(),
        ret_fn: None,
        has_units,
        has_numeric: true,
    }
}

/// Returns `true` iff any scalar leaf inside a nested tuple unit descriptor carries a unit.
pub(super) fn tuple_has_units(elems: &[Option<TupleElemUnit>]) -> bool {
    let mut stack: Vec<&[Option<TupleElemUnit>]> = vec![elems];
    while let Some(cur) = stack.pop() {
        for el in cur {
            match el {
                Some(TupleElemUnit::Scalar(_) | TupleElemUnit::CotangentScaled { .. }) => {
                    return true;
                }
                Some(TupleElemUnit::Nested(inner)) => stack.push(inner),
                None => {}
            }
        }
    }
    false
}

/// Verifies `actual <: expected` across arity, parameters (scalar contravariance via
/// `fn_param_subtype_ok`, nested arrow contravariance via recursive `check_ho_fn_subtype`),
/// and scalar, tuple, or nested-arrow return types (covariance).
pub(super) fn check_ho_fn_subtype(
    env: &UnitCheckEnv,
    actual: &HoFnUnits,
    expected: &HoFnUnits,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if actual.params.len() != expected.params.len() {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_MISMATCH,
            span,
            format!(
                "function arity mismatch: expected {} parameter(s), found {}",
                expected.params.len(),
                actual.params.len()
            ),
        )));
    }
    for (idx, (exp_p, act_p)) in expected.params.iter().zip(&actual.params).enumerate() {
        match (exp_p, act_p) {
            (HoParamUnit::Scalar(exp_q), HoParamUnit::Scalar(act_q)) => {
                let exp_u = exp_q.as_ref().and_then(|q| q.unit.as_ref());
                let act_u = act_q.as_ref().and_then(|q| q.unit.as_ref());
                let num_ok = match (exp_q, act_q) {
                    (Some(e), Some(a)) => e.numeric == a.numeric,
                    _ => true,
                };
                if !num_ok || !fn_param_subtype_ok(exp_u, act_u) {
                    return Err(param_mismatch_diag(env, idx, exp_u, act_u, interner, span));
                }
            }
            (HoParamUnit::Fn(exp_fn), HoParamUnit::Fn(act_fn)) => {
                // Contravariant function parameter: caller supplies `exp_fn`, callee expects `act_fn`.
                check_ho_fn_subtype(env, exp_fn, act_fn, interner, span)?;
            }
            (HoParamUnit::Fn(_), HoParamUnit::Scalar(_))
            | (HoParamUnit::Scalar(_), HoParamUnit::Fn(_)) => {
                return Err(Box::new(DiagDoc::error(
                    E_UNIT_MISMATCH,
                    span,
                    format!(
                        "function parameter #{} unit subtyping mismatch: function-typed parameter mismatch",
                        idx + 1
                    ),
                )));
            }
        }
    }
    if let Some(exp_ret_fn) = &expected.ret_fn {
        let Some(act_ret_fn) = &actual.ret_fn else {
            return Err(Box::new(DiagDoc::error(
                E_UNIT_MISMATCH,
                span,
                "function return unit subtyping mismatch: expected function return with units",
            )));
        };
        return check_ho_fn_subtype(env, act_ret_fn, exp_ret_fn, interner, span);
    }
    if let Some(exp_tup) = &expected.ret_tuple {
        let Some(act_tup) = &actual.ret_tuple else {
            return Err(Box::new(DiagDoc::error(
                E_UNIT_MISMATCH,
                span,
                "function return unit subtyping mismatch: expected tuple return with units",
            )));
        };
        return check_tuple_return_subtype(env, act_tup, exp_tup, interner, span);
    }
    let exp_u = expected.ret_scalar.as_ref().and_then(|q| q.unit.as_ref());
    let act_u = actual.ret_scalar.as_ref().and_then(|q| q.unit.as_ref());
    let num_ok = match (&expected.ret_scalar, &actual.ret_scalar) {
        (Some(e), Some(a)) => e.numeric == a.numeric,
        _ => true,
    };
    if !num_ok || !fn_return_subtype_ok(exp_u, act_u) {
        return Err(ret_mismatch_diag(env, exp_u, act_u, interner, span));
    }
    Ok(())
}

fn check_tuple_return_subtype(
    env: &UnitCheckEnv,
    actual: &[Option<TupleElemUnit>],
    expected: &[Option<TupleElemUnit>],
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let mut stack = vec![(actual, expected)];
    while let Some((act_s, exp_s)) = stack.pop() {
        if act_s.len() != exp_s.len() {
            return Err(Box::new(DiagDoc::error(
                E_UNIT_MISMATCH,
                span,
                format!(
                    "function tuple return arity mismatch: expected {}, found {}",
                    exp_s.len(),
                    act_s.len()
                ),
            )));
        }
        for (a, e) in act_s.iter().zip(exp_s) {
            match (a, e) {
                (None, None) => {}
                (Some(TupleElemUnit::Nested(ai)), Some(TupleElemUnit::Nested(ei))) => {
                    stack.push((ai, ei));
                }
                (a_opt, e_opt) => {
                    let act_q = scalar_of_elem(a_opt.as_ref());
                    let exp_q = scalar_of_elem(e_opt.as_ref());
                    let exp_u = exp_q.and_then(|q| q.unit.as_ref());
                    let act_u = act_q.and_then(|q| q.unit.as_ref());
                    let num_ok = match (exp_q, act_q) {
                        (Some(eq), Some(aq)) => eq.numeric == aq.numeric,
                        _ => true,
                    };
                    if !num_ok || !fn_return_subtype_ok(exp_u, act_u) {
                        return Err(ret_mismatch_diag(env, exp_u, act_u, interner, span));
                    }
                }
            }
        }
    }
    Ok(())
}

fn scalar_of_elem(elem: Option<&TupleElemUnit>) -> Option<&QuantityType> {
    match elem? {
        TupleElemUnit::Scalar(q) | TupleElemUnit::CotangentScaled { base: q, .. } => Some(q),
        TupleElemUnit::Nested(_) => None,
    }
}

fn param_mismatch_diag(
    env: &UnitCheckEnv,
    idx: usize,
    exp_u: Option<&GradedUnit>,
    act_u: Option<&GradedUnit>,
    interner: &Interner,
    span: Span,
) -> Box<DiagDoc> {
    let exp_desc = describe_opt_graded(env, exp_u, interner);
    let act_desc = describe_opt_graded(env, act_u, interner);
    Box::new(
        DiagDoc::error(
            E_UNIT_MISMATCH,
            span,
            format!(
                "function parameter #{} unit subtyping mismatch: expected `{exp_desc}`, found `{act_desc}`",
                idx + 1
            ),
        )
        .with_note(
            "an `assumedUnits(u)` parameter accepts `units(u)` or `assumedUnits(u)`, whereas a strict `units(u)` parameter accepts only `units(u)`",
        ),
    )
}

fn ret_mismatch_diag(
    env: &UnitCheckEnv,
    exp_u: Option<&GradedUnit>,
    act_u: Option<&GradedUnit>,
    interner: &Interner,
    span: Span,
) -> Box<DiagDoc> {
    let exp_desc = describe_opt_graded(env, exp_u, interner);
    let act_desc = describe_opt_graded(env, act_u, interner);
    Box::new(DiagDoc::error(
        E_UNIT_MISMATCH,
        span,
        format!(
            "function return unit subtyping mismatch: expected `{exp_desc}`, found `{act_desc}`"
        ),
    ))
}

/// Peels `depth` nested `ret_fn` layers from `ho` when resolving indirect call results.
pub(super) fn peel_ret_fn(mut ho: HoFnUnits, depth: u8) -> Option<HoFnUnits> {
    for _ in 0..depth {
        ho = *ho.ret_fn?;
    }
    Some(ho)
}

#[cfg(test)]
#[path = "ho_fn_sub_tests.rs"]
mod tests;

#[cfg(test)]
mod cov_tests {
    use super::{HoFnUnits, HoParamUnit};

    #[test]
    fn ho_param_unit_fn_variant_has_units() {
        let inner = HoFnUnits {
            params: Vec::new(),
            ret_scalar: None,
            ret_tuple: None,
            ret_fn: None,
            has_units: true,
            has_numeric: true,
        };
        assert!(HoParamUnit::Fn(Box::new(inner)).has_units());
        let mut stack = Vec::new();
        let e0 = zed_syntax::ast::ExprId(0);
        assert!(super::super::ho_fn::push_join_children(
            &zed_syntax::ast::Expr::Annotated {
                annots: Vec::new(),
                expr: e0,
            },
            &mut stack,
        ));
        assert!(super::super::ho_fn::push_join_children(
            &zed_syntax::ast::Expr::If {
                cond: e0,
                then_branch: e0,
                else_branch: None,
            },
            &mut stack,
        ));
        assert_eq!(stack.len(), 2);
    }
}
