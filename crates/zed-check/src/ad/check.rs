//! Core `jvp` call type-checking rule integrating purity (`ExternalEffects`),
//! tangent-space projection, subtype checking, physical units, and shapes.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_span::Span;
use zed_types::{TypeArena, TypeId, TypeNode, format_type, is_subtype};

use super::tangent::{DiffClass, classify_differentiability, jvp_curried_type};
use super::units::{check_jvp_shapes, check_jvp_units};
use super::{
    AdCheckError, E_AD_ARITY_MISMATCH, E_AD_IMPURE_CALLEE, E_AD_NON_DIFFERENTIABLE_CALLEE,
    E_AD_NON_DIFFERENTIABLE_TYPE, E_AD_TANGENT_MISMATCH, JvpCheckRequest, JvpTypedCall,
};

/// Type-checks a curried `jvp(f)` or applied `jvp(f, x..., dx...)` call against
/// all normative `design/04-05 §9.3` rules:
///
/// 1. Callee `f` must be pure (`!readsExternal && !writesExternal`).
/// 2. Callee `f` must have a function type `(P_0..) -> R`.
/// 3. Every parameter `P_i` and return `R` must have a valid tangent space.
/// 4. Applied arguments must match arity and satisfy `x_i <: P_i` and `dx_i <: dP_i`.
/// 5. Physical units and affine point-vs-delta constraints must hold.
/// 6. Tensor/array shapes must match (`shape(dx_i) == shape(x_i)`).
pub fn check_jvp_call(
    arena: &mut TypeArena,
    req: &JvpCheckRequest<'_>,
    interner: &Interner,
) -> Result<JvpTypedCall, Box<DiagDoc>> {
    check_callee_purity(req)?;

    let not_diff_opt = if req.may_kink {
        req.not_diff_atom
    } else {
        None
    };
    let (param_tangent_tys, primal_ret_ty, tangent_ret_ty, curried_fn_ty) =
        jvp_curried_type(arena, req.callee_ty, not_diff_opt)
            .map_err(|err| ad_err_to_diag(arena, err, req.span, interner))?;
    let params: Vec<TypeId> = match arena.get(req.callee_ty) {
        Some(TypeNode::Fn { params, .. }) => params.to_vec(),
        _ => Vec::new(),
    };

    let is_applied = resolve_and_check_applied(arena, req, &params, &param_tangent_tys, interner)?;
    let tangent_unit = if let Some(uenv) = req.unit_env {
        check_jvp_units(
            uenv,
            interner,
            req.unit_mode,
            req.primal_units,
            req.tangent_units,
            req.return_unit,
            req.span,
        )?
    } else {
        None
    };
    let tangent_shape = check_jvp_shapes(
        req.primal_shapes,
        req.tangent_shapes,
        req.return_shape,
        req.span,
    )?;
    let result_ty = if is_applied {
        arena.tuple([primal_ret_ty, tangent_ret_ty])
    } else {
        curried_fn_ty
    };
    let may_produce_not_diff = req.may_kink
        && req.not_diff_atom.is_some()
        && classify_differentiability(arena, primal_ret_ty) == DiffClass::Continuous;

    Ok(JvpTypedCall {
        param_tangent_tys,
        primal_ret_ty,
        tangent_ret_ty,
        result_ty,
        curried_fn_ty,
        tangent_unit,
        tangent_shape,
        may_produce_not_diff,
    })
}

fn resolve_and_check_applied(
    arena: &mut TypeArena,
    req: &JvpCheckRequest<'_>,
    params: &[TypeId],
    param_tangent_tys: &[TypeId],
    interner: &Interner,
) -> Result<bool, Box<DiagDoc>> {
    match (req.primal_arg_tys, req.tangent_arg_tys) {
        (None, None) => Ok(false),
        (Some(p_args), Some(t_args)) => {
            check_applied_args(
                arena,
                params,
                param_tangent_tys,
                p_args,
                t_args,
                req.span,
                interner,
            )?;
            Ok(true)
        }
        (Some(p_args), None) => Err(Box::new(DiagDoc::error(
            E_AD_ARITY_MISMATCH,
            req.span,
            format!(
                "jvp received {} primal argument(s) without matching tangent arguments",
                p_args.len()
            ),
        ))),
        (None, Some(t_args)) => Err(Box::new(DiagDoc::error(
            E_AD_ARITY_MISMATCH,
            req.span,
            format!(
                "jvp received {} tangent argument(s) without matching primal arguments",
                t_args.len()
            ),
        ))),
    }
}

fn check_callee_purity(req: &JvpCheckRequest<'_>) -> Result<(), Box<DiagDoc>> {
    let effect_label = match (
        req.callee_effects.reads_external,
        req.callee_effects.writes_external,
    ) {
        (false, false) => return Ok(()),
        (true, true) => "readsExternal and writesExternal",
        (true, false) => "readsExternal",
        (false, true) => "writesExternal",
    };
    Err(Box::new(
        DiagDoc::error(
            E_AD_IMPURE_CALLEE,
            req.span,
            format!("cannot differentiate impure callee carrying `{effect_label}`"),
        )
        .with_note("Forward-mode jvp requires a structurally pure function with no port reads or external writes."),
    ))
}

fn check_applied_args(
    arena: &mut TypeArena,
    params: &[TypeId],
    param_tans: &[TypeId],
    primal_args: &[TypeId],
    tangent_args: &[TypeId],
    span: Span,
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    if primal_args.len() != params.len() || tangent_args.len() != params.len() {
        return Err(Box::new(DiagDoc::error(
            E_AD_ARITY_MISMATCH,
            span,
            format!(
                "jvp expected {} primal and {} tangent argument(s), found {} primal and {} tangent",
                params.len(),
                params.len(),
                primal_args.len(),
                tangent_args.len()
            ),
        )));
    }
    for (idx, ((&expected_p, &got_p), (&expected_t, &got_t))) in params
        .iter()
        .zip(primal_args)
        .zip(param_tans.iter().zip(tangent_args))
        .enumerate()
    {
        if !is_subtype(arena, got_p, expected_p).unwrap_or(false) {
            return Err(Box::new(DiagDoc::error(
                E_AD_NON_DIFFERENTIABLE_TYPE,
                span,
                format!(
                    "jvp primal argument #{idx} has type `{}`, expected `{}`",
                    format_type(arena, interner, got_p),
                    format_type(arena, interner, expected_p),
                ),
            )));
        }
        if !is_subtype(arena, got_t, expected_t).unwrap_or(false) {
            return Err(Box::new(
                DiagDoc::error(
                    E_AD_TANGENT_MISMATCH,
                    span,
                    format!(
                        "jvp tangent argument #{idx} has type `{}`, expected tangent type `{}`",
                        format_type(arena, interner, got_t),
                        format_type(arena, interner, expected_t),
                    ),
                )
                .with_note("Tangent arguments must inhabit the tangent vector space of the corresponding primal parameter."),
            ));
        }
    }
    Ok(())
}

fn ad_err_to_diag(
    arena: &TypeArena,
    err: AdCheckError,
    span: Span,
    interner: &Interner,
) -> Box<DiagDoc> {
    match err {
        AdCheckError::NotAFunction { ty } => Box::new(DiagDoc::error(
            E_AD_NON_DIFFERENTIABLE_CALLEE,
            span,
            format!(
                "jvp requires a function callee, found `{}`",
                format_type(arena, interner, ty)
            ),
        )),
        AdCheckError::NonDifferentiableType { ty, reason } => Box::new(DiagDoc::error(
            E_AD_NON_DIFFERENTIABLE_TYPE,
            span,
            format!(
                "non-differentiable type `{}` in jvp: {reason}",
                format_type(arena, interner, ty)
            ),
        )),
        AdCheckError::UnknownType { ty } => Box::new(DiagDoc::error(
            E_AD_NON_DIFFERENTIABLE_TYPE,
            span,
            format!("unknown type handle `{ty}` in jvp"),
        )),
    }
}
