//! Bidirectional remap lambda expectation, `.where` / `discard` / `discardTopDown`
//! filtering with `is` narrowing, and `.map` checking (`R3-02a`).

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};
use zed_zir::{EmptyLevelPolicy, LineageTransform, RemapMoveKind};

use crate::calls::ResolvedCallArg;
use crate::coll_seq::{expect_arity, split_arg};
use crate::diag::{
    E_ARITY_MISMATCH, E_TYPE_MISMATCH, MismatchDiag, invalid_op_diag, type_mismatch_diag,
};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::remap::{
    CollShape, RemapOpKind, RemapPlan, extract_collection_shape, type_empty_level_filter,
    wrap_atoms,
};
use crate::remap_lit::synthesize_identity_cert;
use crate::ty_lower::lower_type;

/// Input bundle for validating a collection/remap callback closure's arity and parameter types.
pub(crate) struct CallbackInput {
    pub(crate) op_name: &'static str,
    pub(crate) fn_ty: TypeId,
    pub(crate) unary_in: TypeId,
    pub(crate) binary_in: (TypeId, TypeId),
    pub(crate) span: Span,
}

/// Validates a collection/remap callback argument: checks callable shape,
/// enforces `1..=2` arity (`E_ARITY_MISMATCH`), and checks parameter subtyping
/// (`unary_in <: params[0]` or `binary_in <: (params[0], params[1])`, emitting
/// `E_TYPE_MISMATCH`), returning `(two_arg, fn_atoms, ret_ty)`.
pub(crate) fn check_remap_callback(
    env: &mut TypeEnv,
    interner: &Interner,
    spec: CallbackInput,
) -> (bool, TypeId, TypeId) {
    let fn_atoms = extract_atoms(&mut env.arena, spec.fn_ty);
    let pure = without_atoms(&mut env.arena, spec.fn_ty);
    if pure == env.arena.never {
        return (false, fn_atoms, env.arena.never);
    }
    match env.arena.get(pure).cloned() {
        Some(TypeNode::Fn { params, ret }) => {
            let two_arg = check_fn_callback_params(env, interner, &spec, &params);
            (two_arg, fn_atoms, ret)
        }
        Some(TypeNode::Inter(members)) => {
            check_inter_callback(env, interner, &spec, &members, fn_atoms)
        }
        _ => emit_non_fn_cb(env, interner, &spec, fn_atoms),
    }
}

fn emit_non_fn_cb(
    env: &mut TypeEnv,
    interner: &Interner,
    spec: &CallbackInput,
    fn_atoms: TypeId,
) -> (bool, TypeId, TypeId) {
    let d = invalid_op_diag(
        &env.arena,
        interner,
        spec.span,
        spec.op_name,
        &[spec.fn_ty],
        "expected a function or lambda argument",
    );
    push_constrained_diag(env, interner, d);
    (false, fn_atoms, env.arena.any)
}

fn check_fn_callback_params(
    env: &mut TypeEnv,
    interner: &Interner,
    spec: &CallbackInput,
    params: &[TypeId],
) -> bool {
    match params {
        [p0] => {
            check_cb_param_sub(
                env,
                interner,
                spec.span,
                (spec.unary_in, *p0),
                "callback parameter type mismatch",
            );
            false
        }
        [p0, p1] => {
            check_cb_param_sub(
                env,
                interner,
                spec.span,
                (spec.binary_in.0, *p0),
                "callback key parameter type mismatch",
            );
            check_cb_param_sub(
                env,
                interner,
                spec.span,
                (spec.binary_in.1, *p1),
                "callback value parameter type mismatch",
            );
            true
        }
        _ => {
            let d = DiagDoc::error(
                E_ARITY_MISMATCH,
                spec.span,
                format!(
                    "`{}` callback expects 1 or 2 parameters, found {}",
                    spec.op_name,
                    params.len()
                ),
            );
            push_constrained_diag(env, interner, d);
            false
        }
    }
}

fn check_cb_param_sub(
    env: &mut TypeEnv,
    interner: &Interner,
    span: Span,
    (input_ty, param_ty): (TypeId, TypeId),
    context: &'static str,
) {
    if !is_subtype(&env.arena, input_ty, param_ty).unwrap_or(false) {
        let d = type_mismatch_diag(
            &env.arena,
            interner,
            MismatchDiag {
                code: E_TYPE_MISMATCH,
                span,
                expected: param_ty,
                found: input_ty,
                context,
                expected_span: None,
                repairs: Vec::new(),
            },
        );
        push_constrained_diag(env, interner, d);
    }
}

fn check_inter_callback(
    env: &mut TypeEnv,
    interner: &Interner,
    spec: &CallbackInput,
    members: &[TypeId],
    fn_atoms: TypeId,
) -> (bool, TypeId, TypeId) {
    let arms: Vec<(Vec<TypeId>, TypeId)> = members
        .iter()
        .filter_map(|&m| match env.arena.get(m) {
            Some(TypeNode::Fn { params, ret }) => Some((params.to_vec(), *ret)),
            _ => None,
        })
        .collect();
    if arms.is_empty() {
        return emit_non_fn_cb(env, interner, spec, fn_atoms);
    }
    for (params, ret) in &arms {
        if params.len() == 1 && is_subtype(&env.arena, spec.unary_in, params[0]).unwrap_or(false) {
            return (false, fn_atoms, *ret);
        }
    }
    for (params, ret) in &arms {
        if params.len() == 2
            && is_subtype(&env.arena, spec.binary_in.0, params[0]).unwrap_or(false)
            && is_subtype(&env.arena, spec.binary_in.1, params[1]).unwrap_or(false)
        {
            return (true, fn_atoms, *ret);
        }
    }
    let first = &arms[0];
    let two_arg = check_fn_callback_params(env, interner, spec, &first.0);
    (two_arg, fn_atoms, first.1)
}

fn top_down_input_types(arena: &mut TypeArena, shape: CollShape) -> (TypeId, TypeId) {
    let mut val_tys = vec![shape.val];
    let mut cur = shape.val;
    let mut nested = false;
    while let Some(inner) = extract_collection_shape(arena, cur) {
        nested = true;
        val_tys.push(inner.val);
        if inner.val == cur {
            break;
        }
        cur = inner.val;
    }
    let td_key = if nested { arena.any } else { shape.permission };
    (td_key, arena.union(val_tys))
}

fn inspect_lambda_arity(ast: &AstArena, mut cur: ExprId) -> Option<usize> {
    loop {
        cur = match ast.expr(cur)? {
            Expr::Lambda { params, .. } => return Some(params.len()),
            Expr::Block { tail: Some(t), .. } => *t,
            Expr::Else { expr, .. } => *expr,
            Expr::If {
                then_branch,
                else_branch: Some(eb),
                ..
            } if matches!(ast.expr(*then_branch), Some(Expr::Atom(_))) => *eb,
            Expr::If { then_branch, .. } => *then_branch,
            _ => return None,
        };
    }
}

fn expected_cb_type(
    arena: &mut TypeArena,
    arity: Option<usize>,
    unary_in: TypeId,
    binary_in: (TypeId, TypeId),
    ret_ty: TypeId,
) -> TypeId {
    match arity {
        Some(2) => arena.func([binary_in.0, binary_in.1], ret_ty),
        Some(1) | None => arena.func([unary_in], ret_ty),
        Some(_) => arena.any,
    }
}

/// Computes bidirectional expected lambda parameter types for built-in remap,
/// grouping, filtering, and mapping methods.
pub(crate) fn expected_remap_method_param_types(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    method: zed_intern::SymId,
    recv_ty: Option<TypeId>,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    let mname = inputs.interner.resolve(method)?;
    let rty = recv_ty?;
    let pure = without_atoms(&mut env.arena, rty);
    let shape = extract_collection_shape(&mut env.arena, pure)?;
    let any = env.arena.any;
    let bool_ty = env.arena.bool_ty;
    let bin = (shape.permission, shape.val);

    let arg_arity = |idx: usize| -> Option<usize> {
        args.get(idx)
            .and_then(|a| a.value)
            .and_then(|e| inspect_lambda_arity(inputs.ast, e))
    };

    let (unary, binary, ret, second) = match mname {
        "rekey" | "reindex" => (shape.permission, bin, any, args.len() >= 2),
        "group" | "map" => (shape.val, bin, any, false),
        "where" | "discard" => (shape.val, bin, bool_ty, false),
        "discardTopDown" => {
            let (td_key, td_val) = top_down_input_types(&mut env.arena, shape);
            (td_val, (td_key, td_val), bool_ty, false)
        }
        _ => return None,
    };
    let mut out = vec![expected_cb_type(
        &mut env.arena,
        arg_arity(0),
        unary,
        binary,
        ret,
    )];
    if second {
        out.push(expected_cb_type(
            &mut env.arena,
            arg_arity(1),
            shape.val,
            bin,
            any,
        ));
    }
    Some(out)
}

#[expect(
    clippy::too_many_arguments,
    reason = "discard checker inspects mode, source shape, predicate arg, arg ASTs, and span"
)]
pub(crate) fn check_discard_op(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    top_down: bool,
    pure_r: TypeId,
    shape: CollShape,
    rest: &[ResolvedCallArg],
    arg_exprs: &[ExprId],
    span: Span,
) -> TypeId {
    let op_name = if top_down { "discardTopDown" } else { "where" };
    if !expect_arity(env, op_name, 1, rest.len(), span) {
        return env.arena.map(shape.permission, shape.val);
    }
    let (key_in, val_in) = if top_down {
        top_down_input_types(&mut env.arena, shape)
    } else {
        (shape.permission, shape.val)
    };
    let (two_arg, fn_atoms, pred_ret) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name,
            fn_ty: rest[0].ty,
            unary_in: val_in,
            binary_in: (key_in, val_in),
            span: rest[0].span,
        },
    );
    let (pred_atoms, pure_pred) = split_arg(env, pred_ret);
    check_bool_pred_ret(env, inputs.interner, op_name, pure_pred, rest[0].span);

    let narrowed_opt = arg_exprs
        .first()
        .and_then(|&pe| try_narrow_where_is(env, inputs, pe, shape.val));
    let narrowed_val = narrowed_opt.unwrap_or(shape.val);
    let pred_atom_ty = if narrowed_opt.is_some() {
        env.arena.never
    } else {
        env.arena.union(pred_atoms)
    };
    let val_with_pred = wrap_atoms(env, narrowed_val, pred_atom_ty);

    let out_ty = if shape.is_set {
        env.arena.set(val_with_pred)
    } else if top_down {
        type_top_down_discard(env, pure_r, pred_atom_ty)
    } else {
        env.arena.bounded_morphism(
            env.arena.never,
            shape.permission,
            val_with_pred,
            shape.finite,
        )
    };

    env.remaps.plans.insert(
        call_id,
        RemapPlan {
            op: RemapOpKind::Discard {
                top_down,
                two_arg,
                is_array_src: shape.is_array,
            },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            source_key_ty: shape.permission,
            target_key_ty: shape.permission,
            val_ty: val_with_pred,
        },
    );
    wrap_atoms(env, out_ty, fn_atoms)
}

fn type_top_down_discard(env: &mut TypeEnv, pure_r: TypeId, pred_atoms: TypeId) -> TypeId {
    let base = type_empty_level_filter(env, pure_r, EmptyLevelPolicy::PreserveEmpty, false);
    if pred_atoms == env.arena.never {
        return base;
    }
    let (mut levels, mut cur) = (Vec::new(), base);
    while let Some(sh) = extract_collection_shape(&mut env.arena, cur) {
        if sh.val == cur {
            break;
        }
        cur = sh.val;
        levels.push(sh);
    }
    let mut out = wrap_atoms(env, cur, pred_atoms);
    while let Some(sh) = levels.pop() {
        out = env
            .arena
            .bounded_morphism(sh.guarantee, sh.permission, out, sh.finite);
        if !levels.is_empty() {
            out = wrap_atoms(env, out, pred_atoms);
        }
    }
    out
}

fn check_bool_pred_ret(
    env: &mut TypeEnv,
    interner: &Interner,
    op_name: &str,
    pure_pred: TypeId,
    span: Span,
) {
    if pure_pred != env.arena.never
        && !is_subtype(&env.arena, pure_pred, env.arena.bool_ty).unwrap_or(false)
    {
        let d = invalid_op_diag(
            &env.arena,
            interner,
            span,
            op_name,
            &[pure_pred],
            "filter predicate must return `bool`",
        );
        env.push_diag(d);
    }
}

pub(crate) fn check_map_op(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    shape: CollShape,
    rest: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    if !expect_arity(env, "map", 1, rest.len(), span) {
        return env.arena.map(shape.permission, shape.val);
    }
    let (two_arg, fn_atoms, out_val_ty) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "map",
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    let cert = synthesize_identity_cert();
    let out_ty =
        env.arena
            .bounded_morphism(shape.guarantee, shape.permission, out_val_ty, shape.finite);
    env.remaps.plans.insert(
        call_id,
        RemapPlan {
            op: RemapOpKind::Rekey {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: true,
                key_two_arg: two_arg,
                val_two_arg: two_arg,
                value_only: true,
                is_array_src: shape.is_array,
            },
            cert: Some(cert),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            source_key_ty: shape.permission,
            target_key_ty: shape.permission,
            val_ty: out_val_ty,
        },
    );
    wrap_atoms(env, out_ty, fn_atoms)
}

fn try_narrow_where_is(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pred_expr: ExprId,
    val_ty: TypeId,
) -> Option<TypeId> {
    let Expr::Lambda { params, body } = inputs.ast.expr(pred_expr)? else {
        return None;
    };
    let val_param = if params.len() == 1 {
        params[0].name
    } else if params.len() == 2 {
        params[1].name
    } else {
        return None;
    };
    let Expr::Is { expr, negated, ty } = inputs.ast.expr(*body)? else {
        return None;
    };
    let Expr::Name(sym) = inputs.ast.expr(*expr)? else {
        return None;
    };
    if *sym != val_param {
        return None;
    }
    let test_ty = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
    Some(if *negated {
        env.arena.diff(val_ty, test_ty)
    } else {
        env.arena.inter([val_ty, test_ty])
    })
}
