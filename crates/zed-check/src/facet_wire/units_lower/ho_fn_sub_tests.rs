//! Unit tests for higher-order physical-unit subtyping helpers (`ho_fn_sub`).

#![forbid(unsafe_code)]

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

fn mk_fn(params: Vec<HoParamUnit>, ret_scalar: Option<QuantityType>) -> HoFnUnits {
    let has_units = ret_scalar.is_some() || params.iter().any(HoParamUnit::has_units);
    HoFnUnits {
        params,
        ret_scalar,
        ret_tuple: None,
        ret_fn: None,
        has_units,
        has_numeric: true,
    }
}

#[test]
fn ho_fn_sub_covers_arity_tuple_nested_and_assumed_branches()
-> Result<(), Box<dyn std::error::Error>> {
    let mut int = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut int)?;
    let (q_m, q_s, q_sa) = (
        mk_q(&mut env, &mut int, "m", false)?,
        mk_q(&mut env, &mut int, "s", false)?,
        mk_q(&mut env, &mut int, "s", true)?,
    );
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

    let exp = mk_fn(
        vec![HoParamUnit::Scalar(Some(q_s.clone()))],
        Some(q_m.clone()),
    );
    assert!(check_ho_fn_subtype(&env, &mk_fn(vec![], Some(q_m.clone())), &exp, &int, sp).is_err());
    assert!(
        check_ho_fn_subtype(
            &env,
            &mk_fn(vec![HoParamUnit::Scalar(Some(q_sa))], Some(q_m.clone())),
            &exp,
            &int,
            sp
        )
        .is_err()
    );
    assert!(
        check_ho_fn_subtype(
            &env,
            &HoFnUnits {
                ret_scalar: None,
                ..exp.clone()
            },
            &exp,
            &int,
            sp
        )
        .is_err()
    );

    let tup_exp = HoFnUnits {
        ret_scalar: None,
        ret_tuple: Some(vec![
            None,
            Some(TupleElemUnit::Nested(vec![Some(TupleElemUnit::Scalar(
                q_m,
            ))])),
        ]),
        has_units: true,
        ..mk_fn(vec![HoParamUnit::Scalar(None)], None)
    };
    assert!(
        check_ho_fn_subtype(
            &env,
            &mk_fn(vec![HoParamUnit::Scalar(None)], None),
            &tup_exp,
            &int,
            sp
        )
        .is_err()
    );
    assert!(check_ho_fn_subtype(&env, &exp, &tup_exp, &int, sp).is_err());
    assert!(
        check_ho_fn_subtype(
            &env,
            &HoFnUnits {
                ret_tuple: Some(vec![None]),
                ..tup_exp.clone()
            },
            &tup_exp,
            &int,
            sp
        )
        .is_err()
    );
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
        tuple_ret: tup_exp.ret_tuple,
        is_vjp: false,
    };
    assert!(callee_to_ho(&callee_tup).has_units);
    Ok(())
}

#[test]
fn ho_fn_sub_covers_nested_arrow_params_and_return_fn() -> Result<(), Box<dyn std::error::Error>> {
    let mut int = Interner::new();
    let mut env = UnitCheckEnv::with_prelude(&mut int)?;
    let q_m = mk_q(&mut env, &mut int, "m", false)?;
    let q_s = mk_q(&mut env, &mut int, "s", false)?;
    let sp = Span::synthetic();
    let exp = mk_fn(vec![HoParamUnit::Scalar(Some(q_s))], Some(q_m));
    let act_unitless_ret = HoFnUnits {
        ret_scalar: None,
        ..exp.clone()
    };
    let nested_s = HoFnUnits {
        params: vec![HoParamUnit::Fn(Box::new(exp.clone()))],
        ret_fn: Some(Box::new(exp.clone())),
        has_units: true,
        ..mk_fn(vec![], None)
    };
    let nested_bad_param = HoFnUnits {
        params: vec![HoParamUnit::Fn(Box::new(act_unitless_ret))],
        ..nested_s.clone()
    };
    assert!(check_ho_fn_subtype(&env, &nested_s, &nested_s, &int, sp).is_ok());
    assert!(check_ho_fn_subtype(&env, &nested_bad_param, &nested_s, &int, sp).is_err());
    assert!(check_ho_fn_subtype(&env, &exp, &nested_s, &int, sp).is_err());
    assert!(
        check_ho_fn_subtype(
            &env,
            &HoFnUnits {
                ret_fn: None,
                ..nested_s.clone()
            },
            &nested_s,
            &int,
            sp
        )
        .is_err()
    );
    assert!(peel_ret_fn(nested_s, 1).is_some());
    assert!(peel_ret_fn(exp, 1).is_none());
    Ok(())
}
