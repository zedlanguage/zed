//! Bidirectional remap lambda expectation, `.where` / `discard` / `discardTopDown`
//! filtering with `is` narrowing, and `.map` checking (`R3-02a`).

use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};
use zed_types::{TypeId, is_subtype, without_atoms};
use zed_zir::{EmptyLevelPolicy, LineageTransform, RemapMoveKind};

use crate::calls::ResolvedCallArg;
use crate::coll_seq::{expect_arity, split_arg};
use crate::diag::invalid_op_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::remap::{
    CollShape, RemapOpKind, RemapPlan, extract_collection_shape, extract_fn_ret,
    type_empty_level_filter, wrap_atoms,
};
use crate::remap_lit::synthesize_identity_cert;
use crate::ty_lower::lower_type;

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

    let arg_arity = |idx: usize| -> usize {
        args.get(idx)
            .and_then(|a| a.value)
            .and_then(|e| inputs.ast.expr(e))
            .map_or(1, |ex| match ex {
                Expr::Lambda { params, .. } => params.len(),
                _ => 1,
            })
    };

    match mname {
        "rekey" | "reindex" => {
            let mut out = Vec::with_capacity(args.len());
            let k_fn = if arg_arity(0) >= 2 {
                env.arena.func([shape.permission, shape.val], any)
            } else {
                env.arena.func([shape.permission], any)
            };
            out.push(k_fn);
            if args.len() >= 2 {
                let v_fn = if arg_arity(1) >= 2 {
                    env.arena.func([shape.permission, shape.val], any)
                } else {
                    env.arena.func([shape.val], any)
                };
                out.push(v_fn);
            }
            Some(out)
        }
        "group" | "map" => {
            let f = if arg_arity(0) >= 2 {
                env.arena.func([shape.permission, shape.val], any)
            } else {
                env.arena.func([shape.val], any)
            };
            Some(vec![f])
        }
        "where" | "discard" => {
            let p = if arg_arity(0) >= 2 {
                env.arena.func([shape.permission, shape.val], bool_ty)
            } else {
                env.arena.func([shape.val], bool_ty)
            };
            Some(vec![p])
        }
        "discardTopDown" => {
            let mut val_tys = vec![shape.val];
            let mut cur = shape.val;
            while let Some(inner) = extract_collection_shape(&mut env.arena, cur) {
                val_tys.push(inner.val);
                if inner.val == cur {
                    break;
                }
                cur = inner.val;
            }
            let td_val = env.arena.union(val_tys);
            let p = if arg_arity(0) >= 2 {
                env.arena.func([any, td_val], bool_ty)
            } else {
                env.arena.func([td_val], bool_ty)
            };
            Some(vec![p])
        }
        _ => None,
    }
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
    let (two_arg, fn_atoms, pred_ret) =
        extract_fn_ret(env, inputs.interner, op_name, rest[0].ty, rest[0].span);
    let (pred_atoms, pure_pred) = split_arg(env, pred_ret);
    if pure_pred != env.arena.never
        && !is_subtype(&env.arena, pure_pred, env.arena.bool_ty).unwrap_or(false)
    {
        let d = invalid_op_diag(
            &env.arena,
            inputs.interner,
            rest[0].span,
            op_name,
            &[pure_pred],
            "filter predicate must return `bool`",
        );
        env.push_diag(d);
    }

    let narrowed_opt = arg_exprs
        .first()
        .and_then(|&pe| try_narrow_where_is(env, inputs, pe, shape.val));
    let narrowed_val = narrowed_opt.unwrap_or(shape.val);

    let out_ty = if shape.is_set {
        env.arena.set(narrowed_val)
    } else if top_down {
        type_empty_level_filter(env, pure_r, EmptyLevelPolicy::PreserveEmpty, false)
    } else {
        env.arena.bounded_morphism(
            env.arena.never,
            shape.permission,
            narrowed_val,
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
            val_ty: narrowed_val,
        },
    );
    let with_pred = if pred_atoms.is_empty() || narrowed_opt.is_some() {
        out_ty
    } else {
        let mut items = pred_atoms;
        items.push(out_ty);
        env.arena.union(items)
    };
    wrap_atoms(env, with_pred, fn_atoms)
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
    let (two_arg, fn_atoms, out_val_ty) =
        extract_fn_ret(env, inputs.interner, "map", rest[0].ty, rest[0].span);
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
