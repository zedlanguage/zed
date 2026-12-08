//! Expression-level [`ArrowNameShape`] propagation and expectation helpers for
//! lambdas, calls, blocks, `if`, `match`, record literals, field projections,
//! and `with` updates (`R9-04c` Bucket `A7`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{CallArg, Expr, ExprId, FieldUpdate, Param, RecordField as AstRecordField};
use zed_types::TypeId;

use crate::arrow_names::dispatch::expected_indirect_call_arg_types;
use crate::arrow_names::sites::{
    check_direct_call_arrow_shapes, check_expr_arrow_compat, resolve_expr_shape,
};
use crate::arrow_names::slots::assign_sig_slots;
use crate::arrow_names::{ArrowNameShape, join_arrow_shapes};
use crate::calls::ResolvedCallArg;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::ufcs_buckets::expected_call_arg_types_labeled;

/// Attaches expected parameter/return [`ArrowNameShape`] when entering a lambda.
pub(crate) fn enter_lambda_shapes(env: &mut TypeEnv, id: ExprId, params: &[Param], body: ExprId) {
    let exp_shape = env.arrow_shapes.expected_expr_shape(id).cloned();
    let (exp_param_shapes, exp_ret_shape) = match exp_shape {
        Some(ArrowNameShape::Arrow {
            param_shapes,
            ret_shape,
            ..
        }) => (Some(param_shapes), Some(*ret_shape)),
        _ => (None, None),
    };
    for (i, p) in params.iter().enumerate() {
        let sh =
            p.ty.and_then(|tid| env.arrow_shapes.ast_type_shapes.get(&tid).cloned())
                .filter(|s| !s.is_none())
                .or_else(|| {
                    exp_param_shapes
                        .as_ref()
                        .and_then(|ps| ps.get(i).cloned())
                        .filter(|s| !s.is_none())
                });
        if let Some(shape) = sh
            && let Some(def_id) = env.binder_def(p.name, p.span)
        {
            env.arrow_shapes.def_shapes.insert(def_id, shape);
        }
    }
    if let Some(rsh) = exp_ret_shape
        && !rsh.is_none()
    {
        env.arrow_shapes.set_expected_expr_shape(body, rsh);
    }
}

/// Records the synthesized [`ArrowNameShape::Arrow`] for a finished lambda.
pub(crate) fn finish_lambda_shape(env: &mut TypeEnv, inputs: &CheckInputs<'_>, id: ExprId) {
    let Some(Expr::Lambda { params, body }) = inputs.ast.expr(id) else {
        return;
    };
    let names: Box<[SymId]> = params.iter().map(|p| p.name).collect();
    let param_shapes: Box<[ArrowNameShape]> = params
        .iter()
        .map(|p| {
            p.ty.and_then(|tid| env.arrow_shapes.ast_type_shapes.get(&tid).cloned())
                .filter(|s| !s.is_none())
                .or_else(|| {
                    env.binder_def(p.name, p.span)
                        .and_then(|d| env.arrow_shapes.def_shapes.get(&d).cloned())
                })
                .unwrap_or(ArrowNameShape::None)
        })
        .collect();
    let ret_shape = Box::new(resolve_expr_shape(env, inputs, *body));
    env.arrow_shapes.expr_shapes.insert(
        id,
        ArrowNameShape::Arrow {
            param_names: Some(names),
            param_shapes,
            ret_shape,
        },
    );
}

/// Sets expected [`ArrowNameShape`] on struct constructor field argument expressions
/// and computes expected field types for bidirectional checking.
pub(crate) fn expected_ctor_arg_types_and_shapes(
    env: &mut TypeEnv,
    struct_def: DefId,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    for arg in args {
        if let (Some(lbl), Some(val_expr)) = (arg.label, arg.value)
            && let Some(sh) = env
                .arrow_shapes
                .struct_field_shapes
                .get(&(struct_def, lbl))
                .cloned()
        {
            env.arrow_shapes.set_expected_expr_shape(val_expr, sh);
        }
    }
    let info = env.struct_defs.get(&struct_def)?;
    let mut out = Vec::with_capacity(args.len());
    for arg in args {
        let ty = arg
            .label
            .and_then(|lbl| info.field_index.get(&lbl).copied())
            .map_or(env.arena.any, |idx| info.fields[idx].ty);
        out.push(ty);
    }
    Some(out)
}

/// Computes expected call argument types (direct, UFCS, or indirect labeled)
/// and sets expected [`ArrowNameShape`] on each argument expression.
pub(crate) fn prepare_call_arg_expectations(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    callee: ExprId,
    callee_ty: Option<TypeId>,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    set_expected_direct_or_indirect_arg_shapes(env, inputs, call_id, Some(callee), args, false);
    if let Some(exp) =
        expected_call_arg_types_labeled(env, inputs.resolved, call_id, callee_ty, args, false)
    {
        let is_direct_fn = matches!(
            inputs.resolved.expr_resolution(call_id),
            Some(Resolution::Single(d)) if env.fn_sigs.contains_key(d)
        ) || matches!(
            inputs.resolved.expr_resolution(call_id),
            Some(Resolution::Ufcs { .. })
        );
        if args.iter().any(|a| a.label.is_some())
            && !is_direct_fn
            && let Some(cty) = callee_ty
            && let Some(ind) = expected_indirect_call_arg_types(env, inputs, callee, cty, args)
        {
            return Some(ind);
        }
        return Some(exp);
    }
    callee_ty.and_then(|cty| expected_indirect_call_arg_types(env, inputs, callee, cty, args))
}

/// Propagates expected [`ArrowNameShape`] onto method-call argument expressions.
pub(crate) fn set_expected_method_arg_shapes(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    args: &[CallArg],
) {
    set_expected_direct_or_indirect_arg_shapes(env, inputs, call_id, None, args, true);
}

fn set_expected_direct_or_indirect_arg_shapes(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    callee: Option<ExprId>,
    args: &[CallArg],
    is_method: bool,
) {
    let single_sig = match inputs.resolved.expr_resolution(call_id) {
        Some(Resolution::Single(d)) => env.fn_sigs.get(d).cloned(),
        Some(Resolution::Ufcs { candidates, .. }) => inputs
            .resolved
            .overload_candidates(*candidates)
            .single()
            .and_then(|d| env.fn_sigs.get(&d).cloned()),
        _ => None,
    };
    if let Some(sig) = single_sig {
        let skip = usize::from(is_method);
        let names: Vec<SymId> = sig
            .params
            .get(skip..)
            .unwrap_or(&[])
            .iter()
            .map(|p| p.name)
            .collect();
        assign_expected_arg_shapes(args, Some(&names), names.len(), |s, val_expr| {
            if let Some(sh) = env
                .arrow_shapes
                .fn_param_shapes
                .get(&(sig.def_id, s + skip))
                .cloned()
            {
                env.arrow_shapes.set_expected_expr_shape(val_expr, sh);
            }
        });
        return;
    }
    let Some(ce) = callee else {
        return;
    };
    let ArrowNameShape::Arrow {
        param_names,
        param_shapes,
        ..
    } = resolve_expr_shape(env, inputs, ce)
    else {
        return;
    };
    assign_expected_arg_shapes(
        args,
        param_names.as_deref(),
        param_shapes.len(),
        |s, val_expr| {
            if let Some(sh) = param_shapes.get(s)
                && !sh.is_none()
            {
                env.arrow_shapes
                    .set_expected_expr_shape(val_expr, sh.clone());
            }
        },
    );
}

fn assign_expected_arg_shapes(
    args: &[CallArg],
    param_names: Option<&[SymId]>,
    arity: usize,
    mut on_slot: impl FnMut(usize, ExprId),
) {
    let large_index: Option<zed_hash::FastHashMap<SymId, usize>> = param_names
        .filter(|ns| ns.len() > 16)
        .map(|ns| ns.iter().enumerate().map(|(i, &n)| (n, i)).collect());
    let mut assigned = vec![false; arity];
    let mut next_pos = 0usize;
    for arg in args {
        let slot = match (arg.label, param_names) {
            (Some(lbl), Some(names)) => match large_index {
                Some(ref m) => m.get(&lbl).copied(),
                None => names.iter().position(|&n| n == lbl),
            },
            (None, _) => {
                while next_pos < assigned.len() && assigned[next_pos] {
                    next_pos += 1;
                }
                (next_pos < arity).then(|| {
                    let s = next_pos;
                    next_pos += 1;
                    s
                })
            }
            _ => None,
        };
        if let Some(s) = slot {
            assigned[s] = true;
            if let Some(val_expr) = arg.value {
                on_slot(s, val_expr);
            }
        }
    }
}

/// Checks arrow parameter-name compatibility on arguments of a resolved direct,
/// UFCS, overloaded, or alias call and propagates its return [`ArrowNameShape`].
pub(crate) fn check_selected_call_arrow_shapes(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    args: &[ResolvedCallArg],
) {
    let Some(&def_id) = env.selected_calls.get(call_id.0) else {
        return;
    };
    let Some(sig) = env.fn_sigs.get(&def_id).cloned() else {
        return;
    };
    let Ok(assigned) = assign_sig_slots(&sig, args) else {
        return;
    };
    check_direct_call_arrow_shapes(env, inputs, call_id, &sig, &assigned, args);
}

/// Propagates expected [`ArrowNameShape`] from a parent expression (`block`, `if`,
/// `match`) down into a child tail/branch expression.
pub(crate) fn forward_expected_shape(env: &mut TypeEnv, parent: ExprId, child: ExprId) {
    if let Some(sh) = env.arrow_shapes.expected_expr_shape(parent).cloned() {
        env.arrow_shapes.set_expected_expr_shape(child, sh);
    }
}

/// Propagates a block's tail expression [`ArrowNameShape`] onto the block expression.
pub(crate) fn propagate_block_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    has_tail: bool,
    diverges: bool,
) {
    if !has_tail || diverges {
        return;
    }
    if let Some(Expr::Block {
        tail: Some(tail_id),
        ..
    }) = inputs.ast.expr(id)
    {
        let sh = resolve_expr_shape(env, inputs, *tail_id);
        if !sh.is_none() {
            env.arrow_shapes.expr_shapes.insert(id, sh);
        }
    }
}

/// Joins reachable `if` / `else` branch [`ArrowNameShape`]s onto the `if` expression.
pub(crate) fn propagate_if_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    then_br: ExprId,
    else_br: Option<ExprId>,
    then_unreachable: bool,
    else_unreachable: bool,
) {
    let t_sh = if then_unreachable {
        ArrowNameShape::None
    } else {
        resolve_expr_shape(env, inputs, then_br)
    };
    let e_sh = match else_br {
        Some(eb) if !else_unreachable => resolve_expr_shape(env, inputs, eb),
        _ => ArrowNameShape::None,
    };
    let joined = match (then_unreachable, else_br.is_none() || else_unreachable) {
        (true, false) => e_sh,
        (false, true) => t_sh,
        (false, false) => join_arrow_shapes(&t_sh, &e_sh),
        (true, true) => ArrowNameShape::None,
    };
    if !joined.is_none() {
        env.arrow_shapes.expr_shapes.insert(id, joined);
    }
}

/// Joins reachable `match` arm [`ArrowNameShape`]s onto the `match` expression.
pub(crate) fn propagate_match_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    reachable_bodies: &[ExprId],
) {
    let mut acc: Option<ArrowNameShape> = None;
    for &body in reachable_bodies {
        let sh = resolve_expr_shape(env, inputs, body);
        acc = Some(match acc {
            None => sh,
            Some(prev) => join_arrow_shapes(&prev, &sh),
        });
    }
    if let Some(joined) = acc
        && !joined.is_none()
    {
        env.arrow_shapes.expr_shapes.insert(id, joined);
    }
}

/// Sets expected field [`ArrowNameShape`] on record literal field expressions.
pub(crate) fn enter_record_lit_shapes(env: &mut TypeEnv, id: ExprId, fields: &[AstRecordField]) {
    let Some(exp) = env.arrow_shapes.expected_expr_shape(id).cloned() else {
        return;
    };
    for f in fields {
        if let Some(val_expr) = f.value
            && let Some(fsh) = exp.record_field(f.name)
            && !fsh.is_none()
        {
            env.arrow_shapes
                .set_expected_expr_shape(val_expr, fsh.clone());
        }
    }
}

/// Synthesizes [`ArrowNameShape::Record`] for a finished record literal.
pub(crate) fn finish_record_lit_shape(env: &mut TypeEnv, inputs: &CheckInputs<'_>, id: ExprId) {
    let Some(Expr::Record(fields)) = inputs.ast.expr(id) else {
        return;
    };
    let mut pairs: Vec<(SymId, ArrowNameShape)> = Vec::new();
    for f in fields {
        let sh = match f.value {
            Some(ve) => resolve_expr_shape(env, inputs, ve),
            None => env
                .lookup_scope_sym(f.name)
                .and_then(|d| {
                    env.arrow_shapes.def_shapes.get(&d).cloned().or_else(|| {
                        env.fn_sigs
                            .get(&d)
                            .map(|s| crate::arrow_names::shape_from_fn_sig(s, env))
                    })
                })
                .unwrap_or(ArrowNameShape::None),
        };
        if !sh.is_none() {
            pairs.push((f.name, sh));
        }
    }
    if pairs.is_empty() {
        return;
    }
    pairs.sort_by_key(|(k, _)| *k);
    pairs.dedup_by_key(|(k, _)| *k);
    env.arrow_shapes
        .expr_shapes
        .insert(id, ArrowNameShape::Record(pairs.into_boxed_slice()));
}

/// Propagates a projected field's [`ArrowNameShape`] onto `id`.
pub(crate) fn finish_field_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    field: SymId,
) {
    let Some(Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. }) = inputs.ast.expr(id)
    else {
        return;
    };
    let rsh = resolve_expr_shape(env, inputs, *receiver);
    if let Some(fsh) = rsh.record_field(field)
        && !fsh.is_none()
    {
        env.arrow_shapes.expr_shapes.insert(id, fsh.clone());
    }
}

/// Checks `with` field updates against base field [`ArrowNameShape`]s and records
/// the updated record shape on `id`.
pub(crate) fn finish_with_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    updates: &[FieldUpdate],
) {
    let Some(Expr::With { base, .. }) = inputs.ast.expr(id) else {
        return;
    };
    let base_shape = resolve_expr_shape(env, inputs, *base);
    let mut top_fields: Vec<(SymId, ArrowNameShape)> = match &base_shape {
        ArrowNameShape::Record(fs) => fs.to_vec(),
        _ => Vec::new(),
    };
    for u in updates {
        let mut cur = &base_shape;
        for &seg in &u.path {
            cur = cur.record_field(seg).unwrap_or(&ArrowNameShape::None);
        }
        if !cur.is_none() {
            let vspan = inputs.ast.expr_span(u.value).unwrap_or(u.span);
            check_expr_arrow_compat(env, inputs, u.value, cur, vspan, None);
        }
        if let [single] = u.path.as_slice() {
            let new_sh = resolve_expr_shape(env, inputs, u.value);
            if let Some(entry) = top_fields.iter_mut().find(|(k, _)| *k == *single) {
                if !new_sh.is_none() {
                    entry.1 = new_sh;
                }
            } else if !new_sh.is_none() {
                top_fields.push((*single, new_sh));
            }
        }
    }
    if !top_fields.is_empty() {
        top_fields.sort_by_key(|(k, _)| *k);
        env.arrow_shapes
            .expr_shapes
            .insert(id, ArrowNameShape::Record(top_fields.into_boxed_slice()));
    }
}
