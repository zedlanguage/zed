//! Subtyping & diagnostic helpers for higher-order function-parameter unit checking
//! (`design/04-04 §4.6`, line 498).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::GradedUnit;
use zed_intern::Interner;
use zed_span::Span;

use super::ho_fn::HoFnUnits;
use super::sigs::{TupleElemUnit, UnitCallee};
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

/// Converts a registered [`UnitCallee`] into a normalized [`HoFnUnits`] signature.
pub(super) fn callee_to_ho(c: &UnitCallee) -> HoFnUnits {
    let offset = usize::from(c.is_method);
    let params: Vec<Option<QuantityType>> = c
        .slot_sig
        .iter()
        .skip(offset)
        .map(|slot| slot.and_then(|k| c.param_q.get(k).cloned()))
        .collect();
    let has_units = params.iter().any(Option::is_some)
        || c.ret.is_some()
        || c.tuple_ret.as_ref().is_some_and(|ts| tuple_has_units(ts));
    HoFnUnits {
        params,
        ret_scalar: c.ret.clone(),
        ret_tuple: c.tuple_ret.clone(),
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

/// Verifies `actual <: expected` across arity, parameters (`fn_param_subtype_ok`), and scalar
/// or tuple return types (`fn_return_subtype_ok`).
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
    for (idx, (exp_q, act_q)) in expected.params.iter().zip(&actual.params).enumerate() {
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

#[cfg(test)]
mod tests {
    use super::super::sigs::declared;
    use super::*;
    use crate::unit_check::NumericKind;

    fn mk_q(
        env: &mut UnitCheckEnv,
        int: &mut Interner,
        txt: &str,
        assumed: bool,
    ) -> Result<QuantityType, Box<dyn std::error::Error>> {
        let sp = Span::synthetic();
        let Ok(u) = env.resolve_unit_text(txt, int, sp) else {
            return Err(format!("bad unit {txt}").into());
        };
        Ok(declared(NumericKind::F64, GradedUnit { unit: u, assumed }))
    }

    #[test]
    fn ho_fn_sub_covers_arity_tuple_nested_and_assumed_branches()
    -> Result<(), Box<dyn std::error::Error>> {
        let mut int = Interner::new();
        let mut env = UnitCheckEnv::with_prelude(&mut int)?;
        let q_m = mk_q(&mut env, &mut int, "m", false)?;
        let q_s = mk_q(&mut env, &mut int, "s", false)?;
        let q_sa = mk_q(&mut env, &mut int, "s", true)?;
        let sp = Span::synthetic();

        assert!(!tuple_has_units(&[
            None,
            Some(TupleElemUnit::Nested(vec![None]))
        ]));
        assert!(tuple_has_units(&[Some(TupleElemUnit::Nested(vec![Some(
            TupleElemUnit::Scalar(q_m.clone())
        )]))]));
        assert!(scalar_of_elem(None).is_none());
        assert!(scalar_of_elem(Some(&TupleElemUnit::Nested(vec![]))).is_none());

        let exp = HoFnUnits {
            params: vec![Some(q_s.clone())],
            ret_scalar: Some(q_m.clone()),
            ret_tuple: None,
            has_units: true,
            has_numeric: true,
        };
        let wrong_arity = HoFnUnits {
            params: vec![],
            ..exp.clone()
        };
        assert!(check_ho_fn_subtype(&env, &wrong_arity, &exp, &int, sp).is_err());

        let act_assumed = HoFnUnits {
            params: vec![Some(q_sa)],
            ..exp.clone()
        };
        assert!(check_ho_fn_subtype(&env, &act_assumed, &exp, &int, sp).is_err());
        let act_unitless_ret = HoFnUnits {
            ret_scalar: None,
            ..exp.clone()
        };
        assert!(check_ho_fn_subtype(&env, &act_unitless_ret, &exp, &int, sp).is_err());

        let tup_exp = HoFnUnits {
            params: vec![None],
            ret_scalar: None,
            ret_tuple: Some(vec![
                None,
                Some(TupleElemUnit::Nested(vec![Some(TupleElemUnit::Scalar(
                    q_m,
                ))])),
            ]),
            has_units: true,
            has_numeric: true,
        };
        assert!(check_ho_fn_subtype(&env, &exp, &tup_exp, &int, sp).is_err());
        let tup_bad_len = HoFnUnits {
            ret_tuple: Some(vec![None]),
            ..tup_exp.clone()
        };
        assert!(check_ho_fn_subtype(&env, &tup_bad_len, &tup_exp, &int, sp).is_err());
        let tup_bad_el = HoFnUnits {
            ret_tuple: Some(vec![
                None,
                Some(TupleElemUnit::Nested(vec![Some(TupleElemUnit::Scalar(
                    q_s,
                ))])),
            ]),
            ..tup_exp.clone()
        };
        assert!(check_ho_fn_subtype(&env, &tup_bad_el, &tup_exp, &int, sp).is_err());
        let tup_none_el = HoFnUnits {
            ret_tuple: Some(vec![None, Some(TupleElemUnit::Nested(vec![None]))]),
            ..tup_exp.clone()
        };
        assert!(check_ho_fn_subtype(&env, &tup_none_el, &tup_exp, &int, sp).is_err());
        assert!(check_ho_fn_subtype(&env, &tup_exp, &tup_exp, &int, sp).is_ok());
        let callee_tup = UnitCallee {
            sym: int.intern("mk_pair"),
            param_q: Vec::new(),
            slot_sig: vec![None],
            params: Vec::new(),
            is_method: false,
            ret: None,
            tuple_ret: tup_exp.ret_tuple.clone(),
            is_vjp: false,
        };
        assert!(callee_to_ho(&callee_tup).has_units);
        Ok(())
    }
}
