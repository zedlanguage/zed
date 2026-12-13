//! Per-operator dimensional-unit signature derivation for AD and symbolic
//! calculus calls (`R9-04`, `design/04-05 §9.4`, `design/04-04 §4.10`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::UnitForm;
use zed_domains::units_affine::NumericKind;
use zed_span::Span;

use super::super::sigs::TupleElemUnit;
use super::super::{combine_delta, delta_quantity};
use super::DerivedFnUnits;
use crate::ad::E_AD_UNIT_MISMATCH;
use crate::ad::wire::{AdCallPlan, AdInvokeMode, AdSurfaceKind};
use crate::unit_check::{QuantityType, UnitCheckEnv};

fn with_tangent_params(
    env: &UnitCheckEnv,
    primal_params: &[Option<QuantityType>],
    span: Span,
    interner: &zed_intern::Interner,
) -> Result<Vec<Option<QuantityType>>, Box<DiagDoc>> {
    let mut out = primal_params.to_vec();
    for p in primal_params {
        let tang = p
            .as_ref()
            .map(|q| delta_quantity(env, q, span, interner))
            .transpose()?;
        out.push(tang);
    }
    Ok(out)
}

pub(super) fn derive_ad_sig(
    env: &UnitCheckEnv,
    plan: &AdCallPlan,
    primal: &DerivedFnUnits,
    interner: &zed_intern::Interner,
) -> Result<Option<DerivedFnUnits>, Box<DiagDoc>> {
    let sp = plan.span;
    let fb = primal.fallback_num;
    let y = primal.ret_scalar.as_ref();
    let out = match plan.kind {
        AdSurfaceKind::SymDiff => {
            let xk = primal.params.get(plan.axis).and_then(Option::as_ref);
            let ret = combine_delta(env, y, xk, true, fb, sp, interner)?;
            scalar_derived(primal.params.clone(), ret, fb)
        }
        AdSurfaceKind::SymIntegral => integral_sig(env, primal, sp, interner)?,
        AdSurfaceKind::Grad => {
            let (ret_scalar, ret_tuple) =
                split_scalar_or_tuple(derive_grad_vec(env, primal, sp, interner)?);
            DerivedFnUnits {
                params: primal.params.clone(),
                ret_scalar,
                ret_tuple,
                is_vjp: false,
                fallback_num: fb,
            }
        }
        AdSurfaceKind::Jvp => jvp_sig(env, primal, sp, interner)?,
        AdSurfaceKind::Vjp => derive_vjp_sig(env, primal, plan.mode, sp, interner)?,
        AdSurfaceKind::Hvp => {
            let (ret_scalar, ret_tuple) =
                split_scalar_or_tuple(derive_grad_vec(env, primal, sp, interner)?);
            let params = with_tangent_params(env, &primal.params, sp, interner)?;
            DerivedFnUnits {
                params,
                ret_scalar,
                ret_tuple,
                is_vjp: false,
                fallback_num: fb,
            }
        }
        AdSurfaceKind::SymSimplify
        | AdSurfaceKind::SymExpand
        | AdSurfaceKind::SymCollect
        | AdSurfaceKind::SymNnf
        | AdSurfaceKind::SymAnf
        | AdSurfaceKind::SymDnf
        | AdSurfaceKind::SymCnf => primal.clone(),
    };
    Ok(out.has_any_unit().then_some(out))
}

/// `integral(f)`: `(x: U_0, c: Δ(U_y)·Δ(U_0)) -> Δ(U_y)·Δ(U_0)`.
///
/// A point-unit output (such as `degC`) has no origin-independent linear
/// integral, so it fails closed with [`E_AD_UNIT_MISMATCH`] per
/// `design/04-04 §4.10` rule 3.
fn integral_sig(
    env: &UnitCheckEnv,
    primal: &DerivedFnUnits,
    sp: Span,
    interner: &zed_intern::Interner,
) -> Result<DerivedFnUnits, Box<DiagDoc>> {
    let fb = primal.fallback_num;
    let y = primal.ret_scalar.as_ref();
    if y.is_some_and(|q| matches!(q.effective_unit().form, UnitForm::Point { .. })) {
        let msg = "integral of a point-unit reading is not linear; use `.to(...)` first";
        return Err(Box::new(DiagDoc::error(E_AD_UNIT_MISMATCH, sp, msg)));
    }
    let x0 = primal.params.first().and_then(Option::as_ref);
    let u_int = combine_delta(env, y, x0, false, fb, sp, interner)?;
    Ok(scalar_derived(vec![x0.cloned(), u_int.clone()], u_int, fb))
}

fn jvp_sig(
    env: &UnitCheckEnv,
    primal: &DerivedFnUnits,
    sp: Span,
    interner: &zed_intern::Interner,
) -> Result<DerivedFnUnits, Box<DiagDoc>> {
    let y = primal.ret_scalar.as_ref();
    let dy = y
        .map(|q| delta_quantity(env, q, sp, interner))
        .transpose()?;
    let params = with_tangent_params(env, &primal.params, sp, interner)?;
    let ret_tuple = Some(vec![
        y.cloned().map(TupleElemUnit::Scalar),
        dy.map(TupleElemUnit::Scalar),
    ]);
    Ok(DerivedFnUnits {
        params,
        ret_scalar: None,
        ret_tuple,
        is_vjp: false,
        fallback_num: primal.fallback_num,
    })
}

fn derive_vjp_sig(
    env: &UnitCheckEnv,
    primal: &DerivedFnUnits,
    mode: AdInvokeMode,
    sp: Span,
    interner: &zed_intern::Interner,
) -> Result<DerivedFnUnits, Box<DiagDoc>> {
    if mode == AdInvokeMode::VjpPullback {
        return Ok(DerivedFnUnits {
            params: primal.params.clone(),
            ret_scalar: None,
            ret_tuple: Some(vec![
                primal.ret_scalar.clone().map(TupleElemUnit::Scalar),
                None,
            ]),
            is_vjp: false,
            fallback_num: primal.fallback_num,
        });
    }
    let grads = derive_grad_vec(env, primal, sp, interner)?;
    let dx_slot = if grads.len() == 1 {
        grads[0]
            .clone()
            .map(|base| TupleElemUnit::CotangentScaled { base, seed: None })
    } else {
        Some(TupleElemUnit::Nested(
            grads
                .into_iter()
                .map(|g| g.map(|base| TupleElemUnit::CotangentScaled { base, seed: None }))
                .collect(),
        ))
    };
    let mut params = primal.params.clone();
    params.push(None);
    Ok(DerivedFnUnits {
        params,
        ret_scalar: None,
        ret_tuple: Some(vec![
            primal.ret_scalar.clone().map(TupleElemUnit::Scalar),
            dx_slot,
        ]),
        is_vjp: true,
        fallback_num: primal.fallback_num,
    })
}

fn derive_grad_vec(
    env: &UnitCheckEnv,
    primal: &DerivedFnUnits,
    span: Span,
    interner: &zed_intern::Interner,
) -> Result<Vec<Option<QuantityType>>, Box<DiagDoc>> {
    let y = primal.ret_scalar.as_ref();
    let mut out = Vec::with_capacity(primal.params.len());
    for p in &primal.params {
        out.push(combine_delta(
            env,
            y,
            p.as_ref(),
            true,
            primal.fallback_num,
            span,
            interner,
        )?);
    }
    Ok(out)
}

fn split_scalar_or_tuple(
    mut elems: Vec<Option<QuantityType>>,
) -> (Option<QuantityType>, Option<Vec<Option<TupleElemUnit>>>) {
    if elems.len() == 1 {
        (elems.pop().flatten(), None)
    } else {
        (
            None,
            Some(
                elems
                    .into_iter()
                    .map(|e| e.map(TupleElemUnit::Scalar))
                    .collect(),
            ),
        )
    }
}

fn scalar_derived(
    params: Vec<Option<QuantityType>>,
    ret_scalar: Option<QuantityType>,
    fallback_num: NumericKind,
) -> DerivedFnUnits {
    DerivedFnUnits {
        params,
        ret_scalar,
        ret_tuple: None,
        is_vjp: false,
        fallback_num,
    }
}
