//! Per-operator surface typing rules (`jvp`, `vjp`, `grad`, `hvp`, `diff`,
//! `simplify`, `expand`) and AST kink detection for [`super::wire`] (`R6-02b`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{Decl, DeclId, Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, is_subtype, without_atoms};

use crate::effects::{ExternalEffects, push_non_block_children, push_stmt_body_exprs};
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::check::check_jvp_call;
use super::tangent::{DiffClass, classify_differentiability, tangent_space_type};
use super::wire::{AdInvokeMode, AdOptions, AdSurfaceKind, AdTarget, E_SYM_FLOAT_LAWS};
use super::{
    E_AD_ARITY_MISMATCH, E_AD_NON_DIFFERENTIABLE_TYPE, E_AD_TANGENT_MISMATCH, JvpCheckRequest,
};

#[expect(
    clippy::too_many_arguments,
    reason = "surface JVP rule checks callee, args, kinks, and interner"
)]
pub(super) fn check_jvp_surface(
    env: &mut TypeEnv,
    interner: &Interner,
    callee_ty: TypeId,
    param_tys: &[TypeId],
    pos_tys: &[TypeId],
    not_diff: Option<SymId>,
    may_kink: bool,
    span: Span,
) -> Option<(AdInvokeMode, TypeId)> {
    let m = param_tys.len();
    let (mode, primals, tangents) = if pos_tys.is_empty() {
        (AdInvokeMode::Curried, None, None)
    } else if pos_tys.len() == 2 * m {
        (
            AdInvokeMode::Applied,
            Some(&pos_tys[..m]),
            Some(&pos_tys[m..]),
        )
    } else {
        env.push_diag(DiagDoc::error(
            E_AD_ARITY_MISMATCH,
            span,
            format!(
                "`jvp` expects 0 or {} value arguments, got {}",
                2 * m,
                pos_tys.len()
            ),
        ));
        return None;
    };
    let mut req = JvpCheckRequest::curried(callee_ty, ExternalEffects::default(), span);
    req.primal_arg_tys = primals;
    req.tangent_arg_tys = tangents;
    req.not_diff_atom = not_diff;
    req.may_kink = may_kink;
    match check_jvp_call(&mut env.arena, &req, interner) {
        Ok(res) => Some((mode, res.result_ty)),
        Err(diag) => {
            env.push_diag(*diag);
            None
        }
    }
}

fn pack_cotangents(
    arena: &mut TypeArena,
    param_tys: &[TypeId],
    not_diff: Option<SymId>,
    may_kink: bool,
) -> Result<TypeId, super::AdCheckError> {
    let mut t_params = Vec::with_capacity(param_tys.len());
    for &pt in param_tys {
        let mut tt = tangent_space_type(arena, pt)?;
        if may_kink && let Some(sym) = not_diff {
            let atom = arena.atom(sym);
            tt = arena.union([tt, atom]);
        }
        t_params.push(tt);
    }
    let packed = match t_params.as_slice() {
        [] => arena.unit,
        [only] => *only,
        many => arena.tuple(many.iter().copied()),
    };
    if may_kink
        && param_tys.len() != 1
        && let Some(sym) = not_diff
    {
        let atom = arena.atom(sym);
        return Ok(arena.union([packed, atom]));
    }
    Ok(packed)
}

pub(super) fn check_vjp_surface(
    env: &mut TypeEnv,
    param_tys: &[TypeId],
    ret_ty: TypeId,
    pos_tys: &[TypeId],
    not_diff: Option<SymId>,
    may_kink: bool,
    span: Span,
) -> Option<(AdInvokeMode, TypeId)> {
    let t_ret = match tangent_space_type(&mut env.arena, ret_ty) {
        Ok(t) => t,
        Err(e) => {
            env.push_diag(DiagDoc::error(
                E_AD_NON_DIFFERENTIABLE_TYPE,
                span,
                e.to_string(),
            ));
            return None;
        }
    };
    let dx_packed = match pack_cotangents(&mut env.arena, param_tys, not_diff, may_kink) {
        Ok(t) => t,
        Err(e) => {
            env.push_diag(DiagDoc::error(
                E_AD_NON_DIFFERENTIABLE_TYPE,
                span,
                e.to_string(),
            ));
            return None;
        }
    };
    let m = param_tys.len();
    if pos_tys.is_empty() {
        let mut all_p = param_tys.to_vec();
        all_p.push(t_ret);
        let out = env.arena.tuple([ret_ty, dx_packed]);
        return Some((AdInvokeMode::Curried, env.arena.func(all_p, out)));
    }
    if pos_tys.len() == m + 1 {
        check_arg_slice(env, &pos_tys[..m], param_tys, "primal", span)?;
        if !is_subtype(&env.arena, pos_tys[m], t_ret).unwrap_or(false) {
            env.push_diag(DiagDoc::error(
                E_AD_TANGENT_MISMATCH,
                span,
                "vjp cotangent argument does not match callee output tangent space",
            ));
            return None;
        }
        return Some((AdInvokeMode::Applied, env.arena.tuple([ret_ty, dx_packed])));
    }
    if m >= 1 && pos_tys.len() == m {
        check_arg_slice(env, pos_tys, param_tys, "primal", span)?;
        let pb_ty = env.arena.func([t_ret], dx_packed);
        return Some((AdInvokeMode::VjpPullback, env.arena.tuple([ret_ty, pb_ty])));
    }
    env.push_diag(DiagDoc::error(
        E_AD_ARITY_MISMATCH,
        span,
        format!(
            "`vjp` expects 0, {m}, or {} value arguments, got {}",
            m + 1,
            pos_tys.len()
        ),
    ));
    None
}

pub(super) fn check_grad_surface(
    env: &mut TypeEnv,
    param_tys: &[TypeId],
    ret_ty: TypeId,
    pos_tys: &[TypeId],
    not_diff: Option<SymId>,
    may_kink: bool,
    span: Span,
) -> Option<(AdInvokeMode, TypeId)> {
    let base_ret = without_atoms(&mut env.arena, ret_ty);
    if classify_differentiability(&mut env.arena, ret_ty) != DiffClass::Continuous
        || !matches!(
            env.arena.get(base_ret),
            Some(TypeNode::Float(_) | TypeNode::Rat)
        )
    {
        env.push_diag(DiagDoc::error(
            E_AD_NON_DIFFERENTIABLE_TYPE,
            span,
            "`grad` requires a scalar continuous return type (`f64`, `f32`, or `rat`)",
        ));
        return None;
    }
    let dx_packed = match pack_cotangents(&mut env.arena, param_tys, not_diff, may_kink) {
        Ok(t) => t,
        Err(e) => {
            env.push_diag(DiagDoc::error(
                E_AD_NON_DIFFERENTIABLE_TYPE,
                span,
                e.to_string(),
            ));
            return None;
        }
    };
    if pos_tys.is_empty() {
        return Some((
            AdInvokeMode::Curried,
            env.arena.func(param_tys.iter().copied(), dx_packed),
        ));
    }
    if pos_tys.len() == param_tys.len() {
        check_arg_slice(env, pos_tys, param_tys, "primal", span)?;
        return Some((AdInvokeMode::Applied, dx_packed));
    }
    env.push_diag(DiagDoc::error(
        E_AD_ARITY_MISMATCH,
        span,
        format!(
            "`grad` expects 0 or {} value arguments, got {}",
            param_tys.len(),
            pos_tys.len()
        ),
    ));
    None
}

pub(super) fn check_hvp_surface(
    env: &mut TypeEnv,
    param_tys: &[TypeId],
    ret_ty: TypeId,
    pos_tys: &[TypeId],
    not_diff: Option<SymId>,
    may_kink: bool,
    span: Span,
) -> Option<(AdInvokeMode, TypeId)> {
    let base_ret = without_atoms(&mut env.arena, ret_ty);
    if !matches!(
        env.arena.get(base_ret),
        Some(TypeNode::Float(_) | TypeNode::Rat)
    ) {
        env.push_diag(DiagDoc::error(
            E_AD_NON_DIFFERENTIABLE_TYPE,
            span,
            "`hvp` requires a scalar continuous return type (`f64`, `f32`, or `rat`)",
        ));
        return None;
    }
    let m = param_tys.len();
    let mut t_params = Vec::with_capacity(m);
    for &pt in param_tys {
        match tangent_space_type(&mut env.arena, pt) {
            Ok(tt) => t_params.push(tt),
            Err(e) => {
                env.push_diag(DiagDoc::error(
                    E_AD_NON_DIFFERENTIABLE_TYPE,
                    span,
                    e.to_string(),
                ));
                return None;
            }
        }
    }
    let hv_ty = match pack_cotangents(&mut env.arena, param_tys, not_diff, may_kink) {
        Ok(t) => t,
        Err(e) => {
            env.push_diag(DiagDoc::error(
                E_AD_NON_DIFFERENTIABLE_TYPE,
                span,
                e.to_string(),
            ));
            return None;
        }
    };
    if pos_tys.is_empty() {
        let mut all_p = param_tys.to_vec();
        all_p.extend(t_params);
        return Some((AdInvokeMode::Curried, env.arena.func(all_p, hv_ty)));
    }
    if pos_tys.len() == 2 * m {
        check_arg_slice(env, &pos_tys[..m], param_tys, "primal", span)?;
        check_arg_slice(env, &pos_tys[m..], &t_params, "tangent", span)?;
        return Some((AdInvokeMode::Applied, hv_ty));
    }
    env.push_diag(DiagDoc::error(
        E_AD_ARITY_MISMATCH,
        span,
        format!(
            "`hvp` expects 0 or {} value arguments, got {}",
            2 * m,
            pos_tys.len()
        ),
    ));
    None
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

fn check_arg_slice(
    env: &mut TypeEnv,
    actual: &[TypeId],
    expected: &[TypeId],
    role: &str,
    span: Span,
) -> Option<()> {
    for (idx, (&a, &e)) in actual.iter().zip(expected.iter()).enumerate() {
        if !is_subtype(&env.arena, a, e).unwrap_or(false) {
            env.push_diag(DiagDoc::error(
                E_AD_TANGENT_MISMATCH,
                span,
                format!("AD {role} argument {idx} type mismatch"),
            ));
            return None;
        }
    }
    Some(())
}

pub(super) fn target_calls_kink_prim(inputs: &CheckInputs<'_>, target: AdTarget) -> bool {
    let mut stack = Vec::new();
    match target {
        AdTarget::InlineLambda(eid) => stack.push(eid),
        AdTarget::TopFunc(def_id) => {
            if let Some(body) = find_top_func_body(inputs, def_id) {
                stack.push(body);
            }
        }
        AdTarget::NestedAd(_) => return false,
    }
    let mut seen_defs: FastHashSet<DefId> = FastHashSet::default();
    let mut kids = Vec::new();
    while let Some(eid) = stack.pop() {
        let Some(expr) = inputs.ast.expr(eid) else {
            continue;
        };
        if let Expr::Call { callee, .. } = expr {
            if let Some(Expr::Name(sym)) = inputs.ast.expr(*callee)
                && matches!(inputs.interner.resolve(*sym), Some("abs" | "min" | "max"))
            {
                return true;
            }
            if let Some(Resolution::Single(d)) = inputs.resolved.expr_resolution(*callee)
                && seen_defs.insert(*d)
                && let Some(b) = find_top_func_body(inputs, *d)
            {
                stack.push(b);
            }
        }
        match expr {
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    kids.clear();
                    push_stmt_body_exprs(inputs.ast, sid, &mut kids);
                    stack.extend(kids.iter().copied());
                }
            }
            Expr::Lambda { body, .. } => stack.push(*body),
            _ => {
                kids.clear();
                push_non_block_children(expr, &mut kids);
                stack.extend(kids.iter().copied());
            }
        }
    }
    false
}

fn find_top_func_body(inputs: &CheckInputs<'_>, def_id: DefId) -> Option<ExprId> {
    for i in 0..inputs.ast.decl_count() {
        let did = DeclId(i as u32);
        if inputs.resolved.decl_def(did) == Some(def_id)
            && let Some(Decl::Function { body, .. } | Decl::Method { body, .. }) =
                inputs.ast.decl(did)
        {
            return Some(*body);
        }
    }
    None
}
