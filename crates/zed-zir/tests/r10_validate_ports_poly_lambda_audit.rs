//! Adversarial soundness regression tests for polymorphic `Lambda` linear port-token
//! capture and outer-reference checking in `zed-zir::validate_ports`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirError, ZirType, validate_module,
};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_unknown() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}

fn f_port_state(interner: &mut Interner) -> EdgeFact {
    EdgeFact::typed(ZirType::State(interner.intern("PortState")))
}

/// Polymorphic function `poly_ret_outer(x: Unknown)` creates a `Lambda` whose body returns `x`
/// directly without listing `x` in `ins`. Passing a linear `State` token into
/// `poly_ret_outer` MUST be rejected with `PortStateViolation`.
#[test]
fn poly_lambda_returning_outer_port_token_is_rejected() -> Res {
    let mut interner = Interner::new();
    let f_port = f_port_state(&mut interner);
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Unknown],
    });

    let mut b = ModuleBuilder::new();
    let (poly_fn, r_poly, p_poly) = b.begin_function(
        interner.intern("poly_ret_outer"),
        &[ParamSpec {
            name: Some(interner.intern("x")),
            fact: f_unknown(),
        }],
        false,
        sp(),
    )?;
    let (r_lam, _) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec {
            name: Some(interner.intern("k")),
            fact: f_int(),
        }],
    )?;
    b.set_region_results(r_lam, &[p_poly[0]])?;
    let (_, lam_val) = b.emit_lambda(r_poly, r_lam, 1, 1, &[], fn_ty.clone(), sp())?;
    b.set_region_results(r_poly, &[lam_val])?;

    let (caller, r_call, p_call) = b.begin_function(
        interner.intern("caller"),
        &[ParamSpec {
            name: Some(interner.intern("tok")),
            fact: f_port,
        }],
        true,
        sp(),
    )?;
    b.set_entry(caller);
    let (_, call_out) = b.emit_apply(
        r_call,
        ApplyTarget::Direct(poly_fn),
        &[p_call[0]],
        &[fn_ty],
        sp(),
    )?;
    b.set_region_results(r_call, &call_out)?;
    let module = b.finish();

    let err = validate_module(&module);
    assert!(
        matches!(err, Err(ZirError::PortStateViolation { .. })),
        "expected PortStateViolation when passing linear State to poly Lambda outer-ref, got: {err:?}"
    );
    Ok(())
}

/// Polymorphic function `poly_consume_outer(x: Unknown)` creates a `Lambda` whose body passes
/// outer `x` into a helper call (consuming `x` inside the lambda). Passing a linear
/// `State` token into `poly_consume_outer` MUST be rejected with `PortStateViolation`.
#[test]
fn poly_lambda_consuming_outer_port_token_is_rejected() -> Res {
    let mut interner = Interner::new();
    let f_port = f_port_state(&mut interner);
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Unknown],
    });

    let mut b = ModuleBuilder::new();
    let (id_fn, r_id, p_id) = b.begin_function(
        interner.intern("id_any"),
        &[ParamSpec {
            name: Some(interner.intern("v")),
            fact: f_unknown(),
        }],
        false,
        sp(),
    )?;
    b.set_region_results(r_id, &[p_id[0]])?;

    let (poly_fn, r_poly, p_poly) = b.begin_function(
        interner.intern("poly_consume_outer"),
        &[ParamSpec {
            name: Some(interner.intern("x")),
            fact: f_unknown(),
        }],
        false,
        sp(),
    )?;
    let (r_lam, _) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec {
            name: Some(interner.intern("k")),
            fact: f_int(),
        }],
    )?;
    let (_, id_out) = b.emit_apply(
        r_lam,
        ApplyTarget::Direct(id_fn),
        &[p_poly[0]],
        &[f_unknown()],
        sp(),
    )?;
    b.set_region_results(r_lam, &id_out)?;
    let (_, lam_val) = b.emit_lambda(r_poly, r_lam, 1, 1, &[], fn_ty.clone(), sp())?;
    b.set_region_results(r_poly, &[lam_val])?;

    let (caller, r_call, p_call) = b.begin_function(
        interner.intern("caller"),
        &[ParamSpec {
            name: Some(interner.intern("tok")),
            fact: f_port,
        }],
        true,
        sp(),
    )?;
    b.set_entry(caller);
    let (_, call_out) = b.emit_apply(
        r_call,
        ApplyTarget::Direct(poly_fn),
        &[p_call[0]],
        &[fn_ty],
        sp(),
    )?;
    b.set_region_results(r_call, &call_out)?;
    let module = b.finish();

    let err = validate_module(&module);
    assert!(
        matches!(err, Err(ZirError::PortStateViolation { .. })),
        "expected PortStateViolation when passing linear State to poly Lambda consumer, got: {err:?}"
    );
    Ok(())
}

/// Negative control: passing a non-linear `Int` into `poly_ret_outer` MUST still be accepted.
#[test]
fn poly_lambda_with_non_linear_int_arg_is_accepted() -> Res {
    let mut interner = Interner::new();
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Unknown],
    });

    let mut b = ModuleBuilder::new();
    let (poly_fn, r_poly, p_poly) = b.begin_function(
        interner.intern("poly_ret_outer"),
        &[ParamSpec {
            name: Some(interner.intern("x")),
            fact: f_unknown(),
        }],
        false,
        sp(),
    )?;
    let (r_lam, _) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec {
            name: Some(interner.intern("k")),
            fact: f_int(),
        }],
    )?;
    b.set_region_results(r_lam, &[p_poly[0]])?;
    let (_, lam_val) = b.emit_lambda(r_poly, r_lam, 1, 1, &[], fn_ty.clone(), sp())?;
    b.set_region_results(r_poly, &[lam_val])?;

    let (caller, r_call, p_call) = b.begin_function(
        interner.intern("caller"),
        &[ParamSpec {
            name: Some(interner.intern("n")),
            fact: f_int(),
        }],
        true,
        sp(),
    )?;
    b.set_entry(caller);
    let (_, call_out) = b.emit_apply(
        r_call,
        ApplyTarget::Direct(poly_fn),
        &[p_call[0]],
        &[fn_ty],
        sp(),
    )?;
    b.set_region_results(r_call, &call_out)?;
    let module = b.finish();

    validate_module(&module)?;
    Ok(())
}
