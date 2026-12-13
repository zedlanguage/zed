//! Higher-order function-parameter physical-unit checking (`design/04-04 §4.6`, line 498).
//!
//! Extracts declared unit signatures from function-typed parameters (`f: (f64 with units("s")) ->
//! f64 with units("m")`), registers them as callable unit signatures so calls through `f(...)`
//! inside the enclosing body are unit-checked, and validates every higher-order call argument
//! (`apply(pos)`, `apply(jvp(pos))`, `apply((t: ...) -> ...)`) against the expected parameter
//! signature.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId, Param, Type as AstType, TypeId as AstTypeId};
use zed_types::{TypeId as TyId, TypeNode};

use super::ad_units::extract_lambda_units;
use super::ho_fn_sub::{callee_to_ho, check_ho_fn_subtype, tuple_has_units};
use super::sigs::{
    Shared, TupleElemUnit, build_derived_callee, declared, facet_texts, grade, numeric_of_ty,
};
use crate::elab::{ArgSource, match_call_args};
use crate::unit_check::{AssumedUnitPosition, QuantityType, UnitCheckContext, UnitCheckEnv};

/// Normalized unit signature of a first-class function value or function-typed parameter.
#[derive(Clone, Debug)]
pub(super) struct HoFnUnits {
    pub(super) params: Vec<Option<QuantityType>>,
    pub(super) ret_scalar: Option<QuantityType>,
    pub(super) ret_tuple: Option<Vec<Option<TupleElemUnit>>>,
    pub(super) has_units: bool,
    pub(super) has_numeric: bool,
}

/// Higher-order function-typed parameter slots on a declared function or method.
#[derive(Clone, Debug)]
pub(super) struct HoCalleeSlots {
    pub(super) params: Vec<Param>,
    pub(super) is_method: bool,
    pub(super) fn_slots: Vec<(usize, HoFnUnits)>,
}

struct HoCheckCtx<'s, 'a> {
    sh: &'s mut Shared<'a>,
    env: &'s mut UnitCheckEnv,
    ctx: &'s mut UnitCheckContext,
    diags: &'s mut Vec<DiagDoc>,
}

/// Registers unit signatures for any function-typed parameters on `fn_def` (and populates
/// `sh.callees` for each parameter so calls `f(...)` inside the body are unit-checked).
pub(super) fn register_fn_ho_params(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    fn_def: Option<DefId>,
    params: &[Param],
    is_method: bool,
) {
    let slot_offset = usize::from(is_method);
    let mut fn_slots = Vec::new();
    for (idx, p) in params.iter().enumerate() {
        let Some(p_def) = sh.binders.get(&(p.name, p.span)).copied() else {
            continue;
        };
        let Some(ho) = extract_param_arrow_units(sh, env, p_def, p.ty, p.span) else {
            continue;
        };
        if ho.has_units {
            let sym = sh.def_sym(p_def);
            let callee = build_derived_callee(
                sym,
                &ho.params,
                ho.ret_scalar.clone(),
                ho.ret_tuple.clone(),
                false,
            );
            sh.callees.insert(p_def, callee);
        }
        if ho.has_units || ho.has_numeric {
            fn_slots.push((slot_offset + idx, ho));
        }
    }
    if let Some(def) = fn_def
        && !fn_slots.is_empty()
    {
        sh.ho_callees.insert(
            def,
            HoCalleeSlots {
                params: params.to_vec(),
                is_method,
                fn_slots,
            },
        );
    }
}

/// Registers unit signatures for any function-typed parameters on an inline lambda.
pub(super) fn register_lambda_ho_params(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    params: &[Param],
) {
    for p in params {
        let Some(p_def) = sh.binders.get(&(p.name, p.span)).copied() else {
            continue;
        };
        let Some(ho) = extract_param_arrow_units(sh, env, p_def, p.ty, p.span) else {
            continue;
        };
        if ho.has_units {
            let sym = sh.def_sym(p_def);
            let callee = build_derived_callee(
                sym,
                &ho.params,
                ho.ret_scalar.clone(),
                ho.ret_tuple.clone(),
                false,
            );
            sh.callees.insert(p_def, callee);
        }
    }
}

/// Checks every call site passing a function argument to a function-typed parameter in `ast`.
pub(super) fn check_ho_fn_call_sites(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    ctx: &mut UnitCheckContext,
    diags: &mut Vec<DiagDoc>,
) {
    if sh.ho_callees.is_empty() {
        return;
    }
    let count = sh.ast.expr_count();
    let mut hc = HoCheckCtx {
        sh,
        env,
        ctx,
        diags,
    };
    for raw in 0..count {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        let (def, recv, args) = match hc.sh.ast.expr(eid).cloned() {
            Some(Expr::Call { callee, args }) => (resolve_callee(hc.sh, eid, callee), None, args),
            Some(Expr::MethodCall { receiver, args, .. }) => {
                (resolve_callee(hc.sh, eid, eid), Some(receiver), args)
            }
            _ => continue,
        };
        let Some(ho_callee) = def.and_then(|d| hc.sh.ho_callees.get(&d)).cloned() else {
            continue;
        };
        check_one_ho_call(&mut hc, &ho_callee, recv, &args);
    }
}

fn check_one_ho_call(
    hc: &mut HoCheckCtx<'_, '_>,
    ho_callee: &HoCalleeSlots,
    recv: Option<ExprId>,
    args: &[CallArg],
) {
    let slots = match_call_args(&ho_callee.params, ho_callee.is_method, recv, args);
    for (slot_idx, expected) in &ho_callee.fn_slots {
        let Some(ArgSource::Expr(arg_eid)) = slots.get(*slot_idx) else {
            continue;
        };
        let Some(actual) = resolve_actual_fn_units(hc.sh, hc.env, hc.ctx, *arg_eid) else {
            continue;
        };
        if !expected.has_units && !actual.has_units {
            continue;
        }
        let span = hc
            .sh
            .ast
            .expr_span(*arg_eid)
            .unwrap_or_else(Span::synthetic);
        if let Err(d) = check_ho_fn_subtype(hc.env, &actual, expected, hc.sh.interner, span) {
            hc.diags.push(*d);
        }
    }
}

fn resolve_callee(sh: &Shared<'_>, call: ExprId, callee: ExprId) -> Option<DefId> {
    sh.typed
        .selected_call(call)
        .or_else(|| match sh.resolved.expr_resolution(callee) {
            Some(Resolution::Single(d)) => Some(*d),
            _ => None,
        })
}

fn extract_param_arrow_units(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    p_def: DefId,
    p_ty: Option<AstTypeId>,
    span: Span,
) -> Option<HoFnUnits> {
    let arrow_ty = p_ty?;
    let (
        Some(AstType::Arrow { params, ret, .. }),
        Some(TypeNode::Fn {
            params: sem_params,
            ret: sem_ret,
            ..
        }),
    ) = (
        sh.ast.ty(arrow_ty).cloned(),
        sh.typed
            .def_type(p_def)
            .and_then(|t| sh.typed.arena.get(t))
            .cloned(),
    )
    else {
        return None;
    };
    let mut param_qs = Vec::with_capacity(params.len());
    let mut has_numeric = false;
    for (ap, &sp) in params.iter().zip(sem_params.iter()) {
        let num = numeric_of_ty(&sh.typed.arena, sp);
        has_numeric |= num.is_some();
        let texts = facet_texts(sh.ast, sh.interner, Some(ap.ty));
        let g = grade(
            env,
            sh.interner,
            texts,
            AssumedUnitPosition::ParamOrStructField,
            span,
        )
        .flatten();
        param_qs.push(num.zip(g).map(|(n, gu)| declared(n, gu)));
    }
    let (ret_scalar, ret_tuple, ret_num) =
        extract_ret_arrow_units(sh, env, arrow_ty, ret, sem_ret, span);
    has_numeric |= ret_num;
    let has_units = param_qs.iter().any(Option::is_some)
        || ret_scalar.is_some()
        || ret_tuple.as_ref().is_some_and(|ts| tuple_has_units(ts));
    Some(HoFnUnits {
        params: param_qs,
        ret_scalar,
        ret_tuple,
        has_units,
        has_numeric,
    })
}

/// Extracts per-element unit annotations from a declared function's tuple return type, if any.
pub(super) fn extract_decl_tuple_ret(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    fn_def: Option<DefId>,
    ret_ty: Option<AstTypeId>,
    span: Span,
) -> Option<Vec<Option<TupleElemUnit>>> {
    let (Some(ast_ret), Some(TypeNode::Fn { ret: sem_ret, .. })) = (
        ret_ty,
        fn_def
            .and_then(|d| sh.typed.def_type(d))
            .and_then(|t| sh.typed.arena.get(t)),
    ) else {
        return None;
    };
    let (_, tup, _) = extract_ret_arrow_units(sh, env, ast_ret, ast_ret, *sem_ret, span);
    tup.filter(|ts| tuple_has_units(ts))
}

fn extract_ret_arrow_units(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    arrow_ty: AstTypeId,
    ast_ret: AstTypeId,
    sem_ret: TyId,
    span: Span,
) -> (
    Option<QuantityType>,
    Option<Vec<Option<TupleElemUnit>>>,
    bool,
) {
    if let (Some(AstType::Tuple(a_elems)), Some(TypeNode::Tuple(s_elems))) = (
        sh.ast.ty(ast_ret).cloned(),
        sh.typed.arena.get(sem_ret).cloned(),
    ) {
        let mut elems = Vec::with_capacity(a_elems.len());
        let mut any_num = false;
        for (&ae, &se) in a_elems.iter().zip(s_elems.iter()) {
            let (elem, num) = extract_tuple_elem(sh, env, ae, se, span);
            any_num |= num;
            elems.push(elem);
        }
        return (None, Some(elems), any_num);
    }
    let num = numeric_of_ty(&sh.typed.arena, sem_ret);
    let mut texts = facet_texts(sh.ast, sh.interner, Some(ast_ret));
    if texts.0.is_none() && texts.1.is_none() {
        texts = facet_texts(sh.ast, sh.interner, Some(arrow_ty));
    }
    let g = grade(
        env,
        sh.interner,
        texts,
        AssumedUnitPosition::ResultType,
        span,
    )
    .flatten();
    (
        num.zip(g).map(|(n, gu)| declared(n, gu)),
        None,
        num.is_some(),
    )
}

fn extract_tuple_elem(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    ast_ty: AstTypeId,
    sem_ty: TyId,
    span: Span,
) -> (Option<TupleElemUnit>, bool) {
    if let (Some(AstType::Tuple(a_elems)), Some(TypeNode::Tuple(s_elems))) = (
        sh.ast.ty(ast_ty).cloned(),
        sh.typed.arena.get(sem_ty).cloned(),
    ) {
        let mut inner = Vec::with_capacity(a_elems.len());
        let mut any_num = false;
        for (&ae, &se) in a_elems.iter().zip(s_elems.iter()) {
            let num = numeric_of_ty(&sh.typed.arena, se);
            any_num |= num.is_some();
            let texts = facet_texts(sh.ast, sh.interner, Some(ae));
            let g = grade(
                env,
                sh.interner,
                texts,
                AssumedUnitPosition::ResultType,
                span,
            )
            .flatten();
            inner.push(
                num.zip(g)
                    .map(|(n, gu)| TupleElemUnit::Scalar(declared(n, gu))),
            );
        }
        return (Some(TupleElemUnit::Nested(inner)), any_num);
    }
    let num = numeric_of_ty(&sh.typed.arena, sem_ty);
    let texts = facet_texts(sh.ast, sh.interner, Some(ast_ty));
    let g = grade(
        env,
        sh.interner,
        texts,
        AssumedUnitPosition::ResultType,
        span,
    )
    .flatten();
    (
        num.zip(g)
            .map(|(n, gu)| TupleElemUnit::Scalar(declared(n, gu))),
        num.is_some(),
    )
}

fn resolve_actual_fn_units(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    ctx: &mut UnitCheckContext,
    arg_eid: ExprId,
) -> Option<HoFnUnits> {
    if let Some(c) = sh.ad_expr_callees.get(&arg_eid) {
        return Some(callee_to_ho(c));
    }
    match sh.ast.expr(arg_eid) {
        Some(Expr::Name(_)) => {
            let Some(Resolution::Single(def)) = sh.resolved.expr_resolution(arg_eid) else {
                return None;
            };
            if let Some(c) = sh.callees.get(def) {
                return Some(callee_to_ho(c));
            }
            let Some(TypeNode::Fn { params, ret, .. }) =
                sh.typed.def_type(*def).and_then(|t| sh.typed.arena.get(t))
            else {
                return None;
            };
            let ret_tuple = match sh.typed.arena.get(*ret) {
                Some(TypeNode::Tuple(es)) => Some(vec![None; es.len()]),
                _ => None,
            };
            Some(HoFnUnits {
                params: vec![None; params.len()],
                ret_scalar: None,
                ret_tuple,
                has_units: false,
                has_numeric: true,
            })
        }
        Some(Expr::Lambda { .. }) => {
            let sig = extract_lambda_units(sh, env, ctx, arg_eid)?;
            let has_units = sig.has_any_unit();
            Some(HoFnUnits {
                params: sig.params,
                ret_scalar: sig.ret_scalar,
                ret_tuple: sig.ret_tuple,
                has_units,
                has_numeric: true,
            })
        }
        _ => None,
    }
}
