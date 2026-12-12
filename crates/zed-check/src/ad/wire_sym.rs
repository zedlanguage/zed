//! Symbolic algebra surface rules (`diff`/`derivative`, `integral`, `simplify`,
//! `expand`, `nnf`, `anf`, `dnf`, `cnf`, `collect`) and local callable binding
//! tracking for [`super::wire`] (`design/04-05 §9.1–§9.2`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};
use zed_types::{TypeId, TypeNode, without_atoms};

use crate::calls::ResolvedCallArg;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::wire::{AdInvokeMode, AdOptions, AdSurfaceKind, E_SYM_FLOAT_LAWS, unwrap_zir_facet};
use super::wire_rules::check_arg_slice;
use super::{E_AD_ARITY_MISMATCH, E_AD_NON_DIFFERENTIABLE_TYPE};

/// Records `def_id -> rhs` when a binding RHS is an inline lambda, curried
/// AD/symbolic call, or alias thereof so downstream `derivative(d)` /
/// `integral(d)` and dimensional-unit calculus resolve transparently.
pub(crate) fn record_local_fn_binding(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: DefId,
    val_expr: ExprId,
) {
    let rhs = unwrap_zir_facet(inputs.ast, inputs.interner, val_expr);
    if env.linalg_ad.ad_calls.contains_key(&rhs)
        || matches!(inputs.ast.expr(rhs), Some(Expr::Lambda { .. }))
    {
        env.linalg_ad.local_fn_bindings.insert(def_id, rhs);
    } else if let Some(Resolution::Single(src)) = inputs.resolved.expr_resolution(rhs)
        && let Some(&target) = env.linalg_ad.local_fn_bindings.get(src)
    {
        env.linalg_ad.local_fn_bindings.insert(def_id, target);
    }
}

pub(super) fn check_sym_surface(
    env: &mut TypeEnv,
    kind: AdSurfaceKind,
    param_tys: &[TypeId],
    ret_ty: TypeId,
    pos_tys: &[TypeId],
    opts: &AdOptions,
    span: Span,
) -> Option<(AdInvokeMode, TypeId)> {
    let base_ret = without_atoms(&mut env.arena, ret_ty);
    let is_float = |t: TypeId| matches!(env.arena.get(t), Some(TypeNode::Float(_)));
    let has_float = is_float(base_ret) || param_tys.iter().any(|&t| is_float(t));
    if matches!(kind, AdSurfaceKind::SymSimplify | AdSurfaceKind::SymExpand)
        && has_float
        && !opts.use_reals
    {
        env.push_diag(DiagDoc::error(
            E_SYM_FLOAT_LAWS,
            span,
            format!(
                "symbolic `{}` on floating-point carriers requires explicit `laws: #reals` opt-in",
                kind.name()
            ),
        ));
        return None;
    }
    if kind == AdSurfaceKind::SymDiff && opts.axis >= param_tys.len() && !param_tys.is_empty() {
        env.push_diag(DiagDoc::error(
            E_AD_ARITY_MISMATCH,
            span,
            format!(
                "symbolic `diff` axis {} out of bounds for {} parameters",
                opts.axis,
                param_tys.len()
            ),
        ));
        return None;
    }
    if pos_tys.is_empty() {
        return Some((
            AdInvokeMode::Curried,
            env.arena.func(param_tys.iter().copied(), ret_ty),
        ));
    }
    if pos_tys.len() == param_tys.len() {
        check_arg_slice(env, pos_tys, param_tys, "argument", span)?;
        return Some((AdInvokeMode::Applied, ret_ty));
    }
    env.push_diag(DiagDoc::error(
        E_AD_ARITY_MISMATCH,
        span,
        format!(
            "`{}` expects 0 or {} value arguments, got {}",
            kind.name(),
            param_tys.len(),
            pos_tys.len()
        ),
    ));
    None
}

pub(super) fn check_integral_surface(
    env: &mut TypeEnv,
    param_tys: &[TypeId],
    ret_ty: TypeId,
    pos_tys: &[TypeId],
    span: Span,
) -> Option<(AdInvokeMode, TypeId)> {
    if param_tys.len() != 1 {
        env.push_diag(DiagDoc::error(
            E_AD_ARITY_MISMATCH,
            span,
            format!(
                "`integral` requires a single-parameter function, got {} parameters",
                param_tys.len()
            ),
        ));
        return None;
    }
    let base_ret = without_atoms(&mut env.arena, ret_ty);
    let is_num = |t: TypeId| {
        matches!(
            env.arena.get(t),
            Some(TypeNode::Int(_) | TypeNode::Rat | TypeNode::Float(_))
        )
    };
    if !is_num(base_ret) || !is_num(param_tys[0]) {
        env.push_diag(DiagDoc::error(
            E_AD_NON_DIFFERENTIABLE_TYPE,
            span,
            "`integral` requires scalar numeric (`int`, `rat`, `f64`, or `f32`) parameter and return types",
        ));
        return None;
    }
    let expected = [param_tys[0], ret_ty];
    if pos_tys.is_empty() {
        return Some((AdInvokeMode::Curried, env.arena.func(expected, ret_ty)));
    }
    if pos_tys.len() == 2 {
        check_arg_slice(env, pos_tys, &expected, "integral", span)?;
        return Some((AdInvokeMode::Applied, ret_ty));
    }
    env.push_diag(DiagDoc::error(
        E_AD_ARITY_MISMATCH,
        span,
        format!(
            "`{}` expects 0 or 2 value arguments (x, c), got {}",
            AdSurfaceKind::SymIntegral.name(),
            pos_tys.len()
        ),
    ));
    None
}

pub(super) fn check_bool_sym_surface(
    env: &mut TypeEnv,
    kind: AdSurfaceKind,
    param_tys: &[TypeId],
    ret_ty: TypeId,
    pos_tys: &[TypeId],
    span: Span,
) -> Option<(AdInvokeMode, TypeId)> {
    let base_ret = without_atoms(&mut env.arena, ret_ty);
    let ok = matches!(
        env.arena.get(base_ret),
        Some(TypeNode::Bool | TypeNode::Int(_))
    );
    if !ok {
        env.push_diag(DiagDoc::error(
            E_AD_NON_DIFFERENTIABLE_TYPE,
            span,
            format!(
                "symbolic `{}` requires a `bool` or bit-word `int` return type",
                kind.name()
            ),
        ));
        return None;
    }
    if pos_tys.is_empty() {
        return Some((
            AdInvokeMode::Curried,
            env.arena.func(param_tys.iter().copied(), ret_ty),
        ));
    }
    if pos_tys.len() == param_tys.len() {
        check_arg_slice(env, pos_tys, param_tys, "argument", span)?;
        return Some((AdInvokeMode::Applied, ret_ty));
    }
    env.push_diag(DiagDoc::error(
        E_AD_ARITY_MISMATCH,
        span,
        format!(
            "`{}` expects 0 or {} value arguments, got {}",
            kind.name(),
            param_tys.len(),
            pos_tys.len()
        ),
    ));
    None
}

pub(super) fn parse_ad_options(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    raw_args: &[CallArg],
    args: &[ResolvedCallArg],
) -> (Vec<ExprId>, Vec<TypeId>, AdOptions) {
    let mut pos_exprs = Vec::new();
    let mut pos_tys = Vec::new();
    let mut opts = AdOptions::default();
    for (raw, resolved) in raw_args.iter().zip(args.iter()).skip(1) {
        let Some(val_eid) = raw.value else {
            continue;
        };
        let Some(lbl_sym) = resolved.label else {
            pos_exprs.push(val_eid);
            pos_tys.push(resolved.ty);
            continue;
        };
        match inputs.interner.resolve(lbl_sym) {
            Some("laws") => {
                if let Some(Expr::Atom(tag)) = inputs.ast.expr(val_eid) {
                    opts.use_reals = inputs.interner.resolve(*tag) == Some("reals");
                }
            }
            Some("kinks") => {
                if let Some(Expr::Atom(tag)) = inputs.ast.expr(val_eid) {
                    opts.kinks_zero = inputs.interner.resolve(*tag) == Some("zero");
                }
            }
            Some("axis") => {
                if let Some(n) = parse_nonneg_int_lit(inputs.ast, inputs.interner, val_eid) {
                    opts.axis = n;
                }
            }
            Some("checkpoints") => {
                opts.checkpoints = parse_nonneg_int_lit(inputs.ast, inputs.interner, val_eid);
                if opts.checkpoints == Some(0) {
                    env.push_diag(DiagDoc::error(
                        E_AD_ARITY_MISMATCH,
                        resolved.span,
                        "Revolve `checkpoints` budget must be >= 1",
                    ));
                }
            }
            Some("steps") => {
                opts.steps = parse_nonneg_int_lit(inputs.ast, inputs.interner, val_eid);
            }
            _ => {
                pos_exprs.push(val_eid);
                pos_tys.push(resolved.ty);
            }
        }
    }
    (pos_exprs, pos_tys, opts)
}

fn parse_nonneg_int_lit(ast: &AstArena, interner: &Interner, eid: ExprId) -> Option<usize> {
    if let Some(Expr::Int(sym)) = ast.expr(eid) {
        return interner
            .resolve(*sym)?
            .replace('_', "")
            .parse::<usize>()
            .ok();
    }
    None
}
