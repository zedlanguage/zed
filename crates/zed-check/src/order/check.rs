//! Surface method & field checking for `sort`, `sortBy`, `sortByDesc`, `chunkBy`,
//! `reverse`, `filter`, `.orderedValues`, and bidirectional callback parameter
//! expectations (`R3-02b2`).

use zed_domains::{Congruence, IntDomain, Interval};
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::{TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};

use crate::calls::ResolvedCallArg;
use crate::coll_ops::check_key_type;
use crate::coll_seq::{expect_arity, require_finite, split_arg};
use crate::diag::invalid_op_diag;
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::order::SeqOrderPlan;
use crate::order::ast_walk::callback_body_has_atoms;
use crate::order::check_helpers::choose_sort_by_plan;
use crate::order::check_slice::{
    check_range_arg_slice, check_slice_by_key_method, check_take_drop_method,
    extract_order_coll_shape, resolve_receiver_order,
};
use crate::order::chunk::synthesize_chunk_by_cert;
use crate::order::discharge::{SortRequest, discharge_sort_pruning};
use crate::order::field_alg::{
    array_len_bounds, bytes_shape, parse_dir_arg, preserve_array_len_type, preserve_recv_key_type,
};
use crate::order::key_extract::extract_first_arg_key;
use crate::order::lattice::{OrderDir, OrderKeyId, OrderRelation, SeqOrderFact};
use crate::remap::{
    CallbackInput, CollShape, check_remap_callback, extract_call_arg_exprs, wrap_atoms,
};

#[derive(Clone, Copy)]
pub(crate) struct OrderCallCtx {
    pub(crate) call_id: ExprId,
    pub(crate) recv_expr: Option<ExprId>,
    pub(crate) recv_span: Span,
    pub(crate) pure_r: TypeId,
    pub(crate) shape: CollShape,
    pub(crate) is_bytes: bool,
    pub(crate) span: Span,
}

/// Checks zero-arg order-related properties (`.orderedValues` and `.reverse`).
pub(crate) fn try_check_order_field(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    field: SymId,
    recv_ty: TypeId,
    span: Span,
) -> Option<TypeId> {
    let fname = inputs.interner.resolve(field)?;
    if !matches!(fname, "orderedValues" | "reverse") {
        return crate::coll_part_win::try_check_coll_part_win_field(
            env, inputs, id, field, recv_ty, span,
        );
    }
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    let is_bytes = fname == "reverse" && matches!(env.arena.get(pure_r), Some(TypeNode::Bytes));
    let shape = if is_bytes {
        bytes_shape(&mut env.arena)
    } else {
        extract_order_coll_shape(&mut env.arena, pure_r)?
    };
    let recv_expr = match inputs.ast.expr(id) {
        Some(Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. }) => Some(*receiver),
        _ => None,
    };
    require_finite(env, inputs.interner, fname, pure_r, span);
    let input_order = resolve_receiver_order(env, recv_expr, pure_r, false);
    let out_ty = if is_bytes {
        env.arena.bytes_ty
    } else {
        preserve_array_len_type(&mut env.arena, pure_r, shape.val)
    };
    let output_order = if fname == "reverse" {
        let out = input_order.reverse();
        env.orders.record_plan(
            id,
            SeqOrderPlan::Reverse {
                input_order,
                output_order: out.clone(),
            },
        );
        out
    } else {
        let out = if shape.is_set || matches!(env.arena.get(pure_r), Some(TypeNode::Range { .. })) {
            input_order.meet(&SeqOrderFact::Ordered(OrderRelation::strict_asc(
                OrderKeyId::identity(),
            )))
        } else {
            input_order.clone()
        };
        env.orders.record_plan(
            id,
            SeqOrderPlan::OrderedValues {
                input_order,
                output_order: out.clone(),
            },
        );
        out
    };
    preserve_recv_key_type(env, recv_expr, id, &output_order);
    env.orders.set_expr_fact(id, output_order);
    env.resolved_builtin_spans.insert(span);
    Some(wrap_atoms(env, out_ty, atoms_r))
}

/// Checks built-in static-order sequence methods.
pub(crate) fn try_check_order_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    method: SymId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let mname = inputs.interner.resolve(method)?;
    if !matches!(
        mname,
        "sort"
            | "sortBy"
            | "sortByDesc"
            | "chunkBy"
            | "sliceByKey"
            | "slice"
            | "reverse"
            | "take"
            | "drop"
            | "filter"
    ) {
        return None;
    }
    let recv_arg = args.first()?;
    let rest = &args[1..];
    if mname == "slice" && rest.len() != 1 {
        return None;
    }
    let atoms_r = extract_atoms(&mut env.arena, recv_arg.ty);
    let pure_r = without_atoms(&mut env.arena, recv_arg.ty);
    let is_bytes = matches!(env.arena.get(pure_r), Some(TypeNode::Bytes));
    let shape = if is_bytes {
        bytes_shape(&mut env.arena)
    } else {
        extract_order_coll_shape(&mut env.arena, pure_r)?
    };
    let (recv_expr, arg_exprs) = extract_call_arg_exprs(inputs.ast, call_id);
    let ctx = OrderCallCtx {
        call_id,
        recv_expr,
        recv_span: recv_arg.span,
        pure_r,
        shape,
        is_bytes,
        span,
    };

    let core = match mname {
        "sort" => check_sort_method(env, inputs, ctx, rest),
        "sortBy" => check_sort_by_method(env, inputs, ctx, rest, &arg_exprs, None),
        "sortByDesc" => {
            check_sort_by_method(env, inputs, ctx, rest, &arg_exprs, Some(OrderDir::Desc))
        }
        "chunkBy" => check_chunk_by_method(env, inputs, ctx, rest, &arg_exprs),
        "sliceByKey" => check_slice_by_key_method(env, inputs, ctx, rest, &arg_exprs),
        "slice" => check_range_arg_slice(env, inputs, ctx, rest),
        "reverse" => check_reverse_method(env, inputs, ctx, rest),
        "take" | "drop" => check_take_drop_method(env, inputs, ctx, mname, rest),
        "filter" => check_filter_method(env, inputs, ctx, rest),
        _ => return None,
    };
    env.resolved_builtin_spans.insert(span);
    Some(wrap_atoms(env, core, atoms_r))
}

fn check_sort_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: OrderCallCtx,
    rest: &[ResolvedCallArg],
) -> TypeId {
    if rest.len() > 1 {
        let _ = expect_arity(env, "sort", 1, rest.len(), ctx.span);
        return env.arena.array(ctx.shape.val);
    }
    require_finite(env, inputs.interner, "sort", ctx.pure_r, ctx.span);
    check_key_type(env, inputs.interner, ctx.shape.val, ctx.span);
    let dir = rest
        .first()
        .map_or(OrderDir::Asc, |a| parse_dir_arg(env, inputs.interner, *a));
    let input_order = resolve_receiver_order(env, ctx.recv_expr, ctx.pure_r, false);
    let req = SortRequest::stable(OrderKeyId::identity(), dir);
    let plan = discharge_sort_pruning(&input_order, &req);
    env.orders.set_expr_key_type(ctx.call_id, ctx.shape.val);
    env.orders
        .set_expr_fact(ctx.call_id, plan.output_order.clone());
    env.orders
        .record_plan(ctx.call_id, SeqOrderPlan::Sort(plan));
    preserve_array_len_type(&mut env.arena, ctx.pure_r, ctx.shape.val)
}

fn check_sort_by_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: OrderCallCtx,
    rest: &[ResolvedCallArg],
    arg_exprs: &[ExprId],
    forced_dir: Option<OrderDir>,
) -> TypeId {
    let op_name = if forced_dir.is_some() {
        "sortByDesc"
    } else {
        "sortBy"
    };
    let max_args = if forced_dir.is_some() { 1 } else { 2 };
    if rest.is_empty() || rest.len() > max_args {
        let _ = expect_arity(env, op_name, 1, rest.len(), ctx.span);
        return env.arena.array(ctx.shape.val);
    }
    require_finite(env, inputs.interner, op_name, ctx.pure_r, ctx.span);
    let (two_arg, fn_atoms, key_ret_ty) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name,
            fn_ty: rest[0].ty,
            unary_in: ctx.shape.val,
            binary_in: (ctx.shape.permission, ctx.shape.val),
            span: rest[0].span,
        },
    );
    let pure_key_ty = without_atoms(&mut env.arena, key_ret_ty);
    let key_atoms = extract_atoms(&mut env.arena, key_ret_ty);
    if pure_key_ty != env.arena.never {
        check_key_type(env, inputs.interner, pure_key_ty, rest[0].span);
        env.orders.set_expr_key_type(ctx.call_id, pure_key_ty);
    }
    let dir = forced_dir.unwrap_or_else(|| {
        rest.get(1)
            .map_or(OrderDir::Asc, |a| parse_dir_arg(env, inputs.interner, *a))
    });
    let extracted = extract_first_arg_key(
        inputs,
        &mut env.arena,
        &env.binder_defs,
        arg_exprs,
        ctx.shape.val,
        two_arg,
    );
    let mut req = SortRequest::stable(extracted.key_id, dir);
    if let Some((base_key, mono)) = extracted.derived_from {
        req = req.with_derivation(base_key, mono);
    }
    let input_order = resolve_receiver_order(env, ctx.recv_expr, ctx.pure_r, false);
    let has_cb_atoms = fn_atoms != env.arena.never
        || key_atoms != env.arena.never
        || arg_exprs
            .first()
            .is_some_and(|&ke| callback_body_has_atoms(env, inputs.ast, ke));
    let plan = choose_sort_by_plan(
        &input_order,
        &req,
        extracted.position_dependent,
        has_cb_atoms,
    );
    env.orders
        .set_expr_fact(ctx.call_id, plan.output_order.clone());
    env.orders
        .record_plan(ctx.call_id, SeqOrderPlan::Sort(plan));
    let out_ty = preserve_array_len_type(&mut env.arena, ctx.pure_r, ctx.shape.val);
    let all_atoms = env.arena.union([fn_atoms, key_atoms]);
    wrap_atoms(env, out_ty, all_atoms)
}

fn check_chunk_by_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: OrderCallCtx,
    rest: &[ResolvedCallArg],
    arg_exprs: &[ExprId],
) -> TypeId {
    if !expect_arity(env, "chunkBy", 1, rest.len(), ctx.span) {
        let inner = env.arena.array(ctx.shape.val);
        return env.arena.array(inner);
    }
    require_finite(env, inputs.interner, "chunkBy", ctx.pure_r, ctx.span);
    let (two_arg, fn_atoms, key_ret_ty) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "chunkBy",
            fn_ty: rest[0].ty,
            unary_in: ctx.shape.val,
            binary_in: (ctx.shape.permission, ctx.shape.val),
            span: rest[0].span,
        },
    );
    let pure_key_ty = without_atoms(&mut env.arena, key_ret_ty);
    let key_atoms = extract_atoms(&mut env.arena, key_ret_ty);
    if pure_key_ty != env.arena.never {
        check_key_type(env, inputs.interner, pure_key_ty, rest[0].span);
        env.orders.set_expr_key_type(ctx.call_id, pure_key_ty);
    }
    let extracted = extract_first_arg_key(
        inputs,
        &mut env.arena,
        &env.binder_defs,
        arg_exprs,
        ctx.shape.val,
        two_arg,
    );
    let input_order = resolve_receiver_order(env, ctx.recv_expr, ctx.pure_r, false);
    let effective_in = if extracted.position_dependent {
        SeqOrderFact::Unknown
    } else {
        input_order
    };
    let derived_ref = extracted.derived_from.as_ref().map(|(k, m)| (k, *m));
    let cert = synthesize_chunk_by_cert(&effective_in, &extracted.key_id, derived_ref);
    env.orders
        .set_expr_fact(ctx.call_id, cert.output_order.clone());
    env.orders
        .record_plan(ctx.call_id, SeqOrderPlan::ChunkBy(cert));

    let at_least_one = IntDomain::reduce(Interval::at_least(Int::one()), Congruence::top(), None);
    let chunk_ty = match at_least_one.clone() {
        Some(dom) => env.arena.array_len(ctx.shape.val, dom),
        None => env.arena.array(ctx.shape.val),
    };
    let out_ty = match (array_len_bounds(&env.arena, ctx.pure_r), at_least_one) {
        (Some((_, hi)), _) if hi.is_zero() => env.arena.array_exact_len(chunk_ty, 0),
        (Some((lo, _)), Some(dom)) if lo >= Int::one() => env.arena.array_len(chunk_ty, dom),
        (_, Some(dom)) if ctx.shape.guarantee != env.arena.never => {
            env.arena.array_len(chunk_ty, dom)
        }
        _ => env.arena.array(chunk_ty),
    };
    let all_atoms = env.arena.union([fn_atoms, key_atoms]);
    wrap_atoms(env, out_ty, all_atoms)
}

fn check_reverse_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: OrderCallCtx,
    rest: &[ResolvedCallArg],
) -> TypeId {
    let _ = expect_arity(env, "reverse", 0, rest.len(), ctx.span);
    require_finite(env, inputs.interner, "reverse", ctx.pure_r, ctx.span);
    let input_order = resolve_receiver_order(env, ctx.recv_expr, ctx.pure_r, false);
    let output_order = input_order.reverse();
    preserve_recv_key_type(env, ctx.recv_expr, ctx.call_id, &output_order);
    env.orders.set_expr_fact(ctx.call_id, output_order.clone());
    env.orders.record_plan(
        ctx.call_id,
        SeqOrderPlan::Reverse {
            input_order,
            output_order,
        },
    );
    if ctx.is_bytes {
        env.arena.bytes_ty
    } else {
        preserve_array_len_type(&mut env.arena, ctx.pure_r, ctx.shape.val)
    }
}

fn deprecated_filter_method_span(
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    fallback: Span,
) -> Span {
    let Some(zed_syntax::ast::Expr::MethodCall { receiver, .. }) = inputs.ast.expr(call_id) else {
        return fallback;
    };
    let Some(recv_sp) = inputs.ast.expr_span(*receiver) else {
        return fallback;
    };
    if let Some(src) = inputs.source {
        let lo = recv_sp.end.as_usize();
        let hi = fallback.end.as_usize().min(src.len());
        if lo < hi
            && let Some(rel) = src[lo..hi].find("filter")
        {
            let start = u32::try_from(lo + rel).unwrap_or(fallback.start.0);
            let end = start.saturating_add(6);
            return Span::new(
                fallback.file,
                zed_span::BytePos(start),
                zed_span::BytePos(end),
            );
        }
    }
    let start = recv_sp.end.0.saturating_add(1);
    let end = start.saturating_add(6).min(fallback.end.0);
    Span::new(
        fallback.file,
        zed_span::BytePos(start),
        zed_span::BytePos(end),
    )
}

fn emit_deprecated_filter_warn(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    span: Span,
) {
    let mspan = deprecated_filter_method_span(inputs, call_id, span);
    env.diags.push(
        zed_diag::DiagDoc::warning(
            "W_DEPRECATED_FILTER",
            mspan,
            "`.filter` is deprecated; use canonical `.where` instead",
        )
        .with_repair(zed_diag::RepairOption::single(
            mspan,
            "where",
            "replace deprecated `.filter` with canonical `.where`",
        )),
    );
}

fn check_filter_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: OrderCallCtx,
    rest: &[ResolvedCallArg],
) -> TypeId {
    emit_deprecated_filter_warn(env, inputs, ctx.call_id, ctx.span);
    if !expect_arity(env, "filter", 1, rest.len(), ctx.span) {
        return env.arena.array(ctx.shape.val);
    }
    let (_, fn_atoms, pred_ret) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "filter",
            fn_ty: rest[0].ty,
            unary_in: ctx.shape.val,
            binary_in: (ctx.shape.permission, ctx.shape.val),
            span: rest[0].span,
        },
    );
    let (pred_atoms, pure_pred) = split_arg(env, pred_ret);
    if pure_pred != env.arena.never
        && !is_subtype(&env.arena, pure_pred, env.arena.bool_ty).unwrap_or(false)
    {
        let d = invalid_op_diag(
            &env.arena,
            inputs.interner,
            rest[0].span,
            "filter",
            &[pure_pred],
            "filter predicate must return `bool`",
        );
        push_constrained_diag(env, inputs.interner, d);
    }
    let input_order = resolve_receiver_order(env, ctx.recv_expr, ctx.pure_r, false);
    let output_order = input_order.preserve_subsequence();
    preserve_recv_key_type(env, ctx.recv_expr, ctx.call_id, &output_order);
    env.orders.set_expr_fact(ctx.call_id, output_order.clone());
    env.orders.record_plan(
        ctx.call_id,
        SeqOrderPlan::FilterOrder {
            input_order,
            output_order,
        },
    );
    let pred_atom_ty = env.arena.union(pred_atoms);
    let narrowed = extract_call_arg_exprs(inputs.ast, ctx.call_id)
        .1
        .first()
        .copied()
        .and_then(|pe| {
            crate::coll_part_win::try_narrow_partition_complement(env, inputs, pe, ctx.shape.val)
        })
        .map(|(yes, _)| yes)
        .unwrap_or(ctx.shape.val);
    let out_val = crate::remap_topdown::apply_boundary_atom_typing(
        env,
        narrowed,
        ctx.shape.permission,
        pred_atom_ty,
    );
    let out_ty = if ctx.shape.is_set {
        env.arena.set(out_val)
    } else {
        env.arena.array(out_val)
    };
    wrap_atoms(env, out_ty, fn_atoms)
}
