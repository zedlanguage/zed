//! Integration hooks wiring [`ArrowNameShape`] checks, indirect named/mixed
//! call slot resolution, bidirectional indirect arg typing, and overload-name
//! disambiguation across all 9 `zed-check` checking sites (`R9-04c` `A7`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, CallArg, Expr, ExprId, Param, TypeId as AstTypeId};

pub(crate) use super::dispatch::{
    resolve_indirect_arrow_slots, try_emit_ambiguous_overload_by_names,
    try_select_overload_arm_by_shape,
};
use crate::arrow_names::{
    ArrowNameShape, arrow_name_mismatch_diag, check_arrow_name_compat, shape_from_fn_sig,
};
use crate::calls::ResolvedCallArg;
use crate::diag_constraints::push_constrained_diag;
use crate::env::{FnSig, TypeEnv};
use crate::infer::CheckInputs;

/// Extracts and records higher-order parameter shapes, return shape, and full
/// callable [`ArrowNameShape`] for `def_id` from already-lowered AST type shapes.
pub fn record_callable_shapes(
    env: &mut TypeEnv,
    def_id: DefId,
    params: &[Param],
    param_offset: usize,
    ret_ty_ast: Option<AstTypeId>,
) {
    for (idx, p) in params.iter().enumerate() {
        if let Some(tid) = p.ty
            && let Some(sh) = env.arrow_shapes.ast_type_shapes.get(&tid).cloned()
            && !sh.is_none()
        {
            env.arrow_shapes
                .fn_param_shapes
                .insert((def_id, idx + param_offset), sh);
        }
    }
    if let Some(rtid) = ret_ty_ast
        && let Some(rsh) = env.arrow_shapes.ast_type_shapes.get(&rtid).cloned()
        && !rsh.is_none()
    {
        env.arrow_shapes.fn_ret_shapes.insert(def_id, rsh);
    }
    if let Some(sig) = env.fn_sigs.get(&def_id).cloned() {
        let shape = shape_from_fn_sig(&sig, env);
        env.arrow_shapes.def_shapes.insert(def_id, shape);
    }
}

/// Copies parameter `slot`'s [`ArrowNameShape`] onto parameter binder `pdef`.
pub fn bind_param_shape(env: &mut TypeEnv, fn_def: Option<DefId>, slot: usize, pdef: DefId) {
    let Some(fdef) = fn_def else {
        return;
    };
    if let Some(sh) = env.arrow_shapes.fn_param_shapes.get(&(fdef, slot)).cloned() {
        env.arrow_shapes.def_shapes.insert(pdef, sh);
    }
}

/// Sets expected return [`ArrowNameShape`] on `expr_id` when `fn_def` declares one.
pub fn set_expected_fn_ret_shape(env: &mut TypeEnv, fn_def: Option<DefId>, expr_id: ExprId) {
    if let Some(d) = fn_def
        && let Some(sh) = env.arrow_shapes.fn_ret_shapes.get(&d).cloned()
    {
        env.arrow_shapes.set_expected_expr_shape(expr_id, sh);
    }
}

/// Sets expected parameter [`ArrowNameShape`] on a default expression before checking.
pub fn set_expected_param_default_shape(
    env: &mut TypeEnv,
    fn_def: Option<DefId>,
    slot: usize,
    def_expr: ExprId,
) {
    if let Some(d) = fn_def
        && let Some(sh) = env.arrow_shapes.fn_param_shapes.get(&(d, slot)).cloned()
    {
        env.arrow_shapes.set_expected_expr_shape(def_expr, sh);
    }
}

/// Checks a parameter default expression's [`ArrowNameShape`] against its param shape.
pub fn check_param_default_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    fn_def: Option<DefId>,
    slot: usize,
    def_expr: ExprId,
    dspan: Span,
    annot_span: Option<Span>,
) {
    if let Some(d) = fn_def
        && let Some(exp) = env.arrow_shapes.fn_param_shapes.get(&(d, slot)).cloned()
    {
        check_expr_arrow_compat(env, inputs, def_expr, &exp, dspan, annot_span);
    }
}

/// Records the inferred return [`ArrowNameShape`] of an unannotated function body.
pub(crate) fn record_inferred_fn_ret_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: Option<DefId>,
    body: ExprId,
) {
    let Some(d) = def_id else {
        return;
    };
    let rsh = resolve_expr_shape(env, inputs, body);
    if !rsh.is_none() {
        env.arrow_shapes.fn_ret_shapes.insert(d, rsh);
        if let Some(sig) = env.fn_sigs.get(&d).cloned() {
            let shape = shape_from_fn_sig(&sig, env);
            env.arrow_shapes.def_shapes.insert(d, shape);
        }
    }
}

/// Records a cached [`ArrowNameShape`] for a top-level signature/binding prepass.
pub fn record_def_ast_shape(env: &mut TypeEnv, def_id: DefId, ast_ty: AstTypeId) {
    if let Some(sh) = env.arrow_shapes.ast_type_shapes.get(&ast_ty).cloned()
        && !sh.is_none()
    {
        env.arrow_shapes.def_shapes.insert(def_id, sh);
    }
}

/// Records the [`ArrowNameShape`] of a struct field declaration from the lowered cache.
pub(crate) fn record_struct_field_shape(
    env: &mut TypeEnv,
    struct_def: DefId,
    field: SymId,
    ast_ty: AstTypeId,
) {
    if let Some(sh) = env.arrow_shapes.ast_type_shapes.get(&ast_ty).cloned()
        && !sh.is_none()
    {
        env.arrow_shapes
            .struct_field_shapes
            .insert((struct_def, field), sh);
    }
}

/// Records a local binding's annotated [`ArrowNameShape`] keyed by `stmt_span`.
pub(crate) fn record_bind_shape(
    env: &mut TypeEnv,
    tid: AstTypeId,
    stmt_span: Span,
    val_expr: ExprId,
) {
    if let Some(sh) = env.arrow_shapes.ast_type_shapes.get(&tid).cloned()
        && !sh.is_none()
    {
        env.arrow_shapes.bind_shapes.insert(stmt_span, sh.clone());
        env.arrow_shapes.set_expected_expr_shape(val_expr, sh);
    }
}

/// Iteratively resolves the [`ArrowNameShape`] of `expr_id` using cached expression
/// shapes, resolved variable/callable definitions, selected overloads, or field chains.
#[must_use]
pub(crate) fn resolve_expr_shape(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    expr_id: ExprId,
) -> ArrowNameShape {
    let mut cur = expr_id;
    let mut fields: Vec<SymId> = Vec::new();
    let mut base = ArrowNameShape::None;
    let mut steps = 0usize;
    while steps < 4096 {
        steps += 1;
        if let Some(sh) = env.arrow_shapes.expr_shapes.get(&cur)
            && !sh.is_none()
        {
            base = sh.clone();
            break;
        }
        if let Some(&sel) = env.selected_calls.get(cur.0) {
            match inputs.ast.expr(cur) {
                Some(Expr::Call { .. } | Expr::MethodCall { .. } | Expr::InfixCall { .. }) => {
                    if let Some(rsh) = env.arrow_shapes.fn_ret_shapes.get(&sel)
                        && !rsh.is_none()
                    {
                        base = rsh.clone();
                        break;
                    }
                }
                _ => {
                    if let Some(sig) = env.fn_sigs.get(&sel) {
                        base = shape_from_fn_sig(sig, env);
                        break;
                    }
                }
            }
        }
        match inputs.ast.expr(cur) {
            Some(Expr::Annotated { expr: inner, .. }) => cur = *inner,
            Some(Expr::Field { receiver, field } | Expr::SafeField { receiver, field }) => {
                fields.push(*field);
                cur = *receiver;
            }
            Some(Expr::Name(_)) => {
                if let Some(Resolution::Single(def_id)) = inputs.resolved.expr_resolution(cur) {
                    base = resolve_def_shape(env, *def_id);
                }
                break;
            }
            _ => break,
        }
    }
    while let Some(field) = fields.pop() {
        let Some(fsh) = base.record_field(field) else {
            return ArrowNameShape::None;
        };
        base = fsh.clone();
    }
    base
}

fn resolve_def_shape(env: &TypeEnv, def_id: DefId) -> ArrowNameShape {
    if let Some(sh) = env.arrow_shapes.def_shapes.get(&def_id) {
        return sh.clone();
    }
    if let Some(sig) = env.fn_sigs.get(&def_id) {
        return shape_from_fn_sig(sig, env);
    }
    ArrowNameShape::None
}

/// Checks `expr_id`'s [`ArrowNameShape`] against `expected`, emitting
/// `E_PARAM_NAME_OVERLAP_MISMATCH` on overlapping misaligned parameter names.
pub(crate) fn check_expr_arrow_compat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expr_id: ExprId,
    expected: &ArrowNameShape,
    span: Span,
    annot_span: Option<Span>,
) {
    if expected.is_none() {
        return;
    }
    let actual = resolve_expr_shape(env, inputs, expr_id);
    check_actual_arrow_compat(env, inputs, &actual, expected, span, annot_span);
}

fn check_actual_arrow_compat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    actual: &ArrowNameShape,
    expected: &ArrowNameShape,
    span: Span,
    annot_span: Option<Span>,
) {
    if actual.is_none() {
        return;
    }
    if let Err(mm) = check_arrow_name_compat(actual, expected, env.arrow_shapes.wild_sym) {
        let d = arrow_name_mismatch_diag(inputs.interner, &mm, span, annot_span);
        push_constrained_diag(env, inputs.interner, d);
    }
}

/// Checks a function return expression against `def_id`'s declared return shape.
pub(crate) fn check_fn_ret_arrow_compat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: Option<DefId>,
    expr_id: ExprId,
    span: Span,
    ret_span: Option<Span>,
) {
    let Some(d) = def_id else {
        return;
    };
    let Some(exp) = env.arrow_shapes.fn_ret_shapes.get(&d).cloned() else {
        return;
    };
    check_expr_arrow_compat(env, inputs, expr_id, &exp, span, ret_span);
}

/// Checks a binding RHS against its optional annotated [`ArrowNameShape`] and
/// records the resulting shape (annotation override when annotated, else RHS)
/// on the bound [`DefId`].
pub(crate) fn finish_bind_arrow_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    ann_shape: Option<ArrowNameShape>,
    val_expr: ExprId,
    stmt_span: Span,
    annot_span: Option<Span>,
) {
    let vspan = inputs.ast.expr_span(val_expr).unwrap_or(stmt_span);
    if let Some(ref exp) = ann_shape {
        check_expr_arrow_compat(env, inputs, val_expr, exp, vspan, annot_span);
    }
    let final_shape = match ann_shape {
        Some(sh) => sh,
        None => resolve_expr_shape(env, inputs, val_expr),
    };
    super::extract::bind_targets_arrow_shape(env, targets, final_shape, None, stmt_span);
}

/// Checks direct/overloaded call arguments against `sig`'s recorded parameter
/// arrow shapes and propagates any return [`ArrowNameShape`] onto `call_id`.
pub(crate) fn check_direct_call_arrow_shapes(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    sig: &FnSig,
    assigned: &[Option<usize>],
    args: &[ResolvedCallArg],
) {
    let ast_args = call_ast_args(inputs.ast, call_id);
    let offset = usize::from(matches!(
        inputs.ast.expr(call_id),
        Some(Expr::MethodCall { .. })
    ));
    for (slot, opt_arg_idx) in assigned.iter().enumerate() {
        let Some(&arg_idx) = opt_arg_idx.as_ref() else {
            continue;
        };
        let Some(exp) = env
            .arrow_shapes
            .fn_param_shapes
            .get(&(sig.def_id, slot))
            .cloned()
        else {
            continue;
        };
        check_call_arg_arrow_compat(
            env,
            inputs,
            call_id,
            ast_args,
            arg_idx,
            offset,
            &exp,
            args[arg_idx].span,
            Some(sig.params[slot].span),
        );
    }
    if let Some(ret_sh) = env.arrow_shapes.fn_ret_shapes.get(&sig.def_id).cloned() {
        env.arrow_shapes.expr_shapes.insert(call_id, ret_sh);
    }
}

/// Checks a struct constructor field argument against the field's [`ArrowNameShape`].
pub(crate) fn check_ctor_field_arrow_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    struct_def: DefId,
    field: SymId,
    arg_idx: usize,
    arg_span: Span,
) {
    let Some(exp) = env
        .arrow_shapes
        .struct_field_shapes
        .get(&(struct_def, field))
        .cloned()
    else {
        return;
    };
    let ast_args = call_ast_args(inputs.ast, call_id);
    check_call_arg_arrow_compat(
        env, inputs, call_id, ast_args, arg_idx, 0, &exp, arg_span, None,
    );
}

/// Records the synthesized [`ArrowNameShape`] of a struct constructor result so
/// subsequent `box_val.op(b: 1, a: 2)` field projections preserve callback shapes.
pub(crate) fn record_struct_ctor_result_shape(
    env: &mut TypeEnv,
    call_id: ExprId,
    struct_def: DefId,
) {
    let Some(info) = env.struct_defs.get(&struct_def) else {
        return;
    };
    let mut pairs: Vec<(SymId, ArrowNameShape)> = info
        .fields
        .iter()
        .filter_map(|f| {
            env.arrow_shapes
                .struct_field_shapes
                .get(&(struct_def, f.name))
                .filter(|s| !s.is_none())
                .map(|s| (f.name, s.clone()))
        })
        .collect();
    if pairs.is_empty() {
        return;
    }
    pairs.sort_by_key(|(k, _)| *k);
    env.arrow_shapes
        .expr_shapes
        .insert(call_id, ArrowNameShape::Record(pairs.into_boxed_slice()));
}

pub(super) fn call_ast_args(ast: &AstArena, call_id: ExprId) -> &[CallArg] {
    match ast.expr(call_id) {
        Some(Expr::Call { args, .. } | Expr::MethodCall { args, .. }) => args,
        _ => &[],
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "call-arg arrow compatibility checks both explicit and punned arguments at a call site"
)]
pub(super) fn check_call_arg_arrow_compat(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    ast_args: &[CallArg],
    arg_idx: usize,
    offset: usize,
    expected: &ArrowNameShape,
    span: Span,
    annot_span: Option<Span>,
) {
    if expected.is_none() {
        return;
    }
    let Some(ast_idx) = arg_idx.checked_sub(offset) else {
        return;
    };
    let Some(arg) = ast_args.get(ast_idx) else {
        return;
    };
    let actual = if let Some(expr_id) = arg.value {
        resolve_expr_shape(env, inputs, expr_id)
    } else if let Some(lbl) = arg.label {
        match resolve_pun_call_arg_def(env, inputs, call_id, ast_idx, lbl) {
            Some(d) => resolve_def_shape(env, d),
            None => ArrowNameShape::None,
        }
    } else {
        ArrowNameShape::None
    };
    check_actual_arrow_compat(env, inputs, &actual, expected, span, annot_span);
}

fn resolve_pun_call_arg_def(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    ast_idx: usize,
    lbl: SymId,
) -> Option<DefId> {
    let site =
        crate::infer_step::PunSite::CallArg(call_id, u32::try_from(ast_idx).unwrap_or(u32::MAX));
    if let Some(Some(d)) = env.selected_puns.get(&site) {
        return Some(*d);
    }
    if let Some(Resolution::Single(d)) = inputs.resolved.call_arg_pun_resolution(call_id, ast_idx) {
        return Some(*d);
    }
    env.lookup_scope_sym(lbl)
}
