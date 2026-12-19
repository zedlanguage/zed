//! Surface method checking for `sliceByKey`, 1-argument range `slice(lo..hi)`,
//! `take(n)`, `drop(n)`, and shared receiver-order/length helpers (`R3-02b2`).

use zed_intern::Interner;
use zed_syntax::ast::ExprId;
use zed_types::{TypeArena, TypeId, TypeNode, extract_atoms, without_atoms};

use crate::calls::ResolvedCallArg;
use crate::coll_ops::check_key_type;
use crate::coll_seq::{expect_arity, require_int, split_arg};
use crate::diag::invalid_op_diag;
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::order::SeqOrderPlan;
use crate::order::ast_walk::callback_body_has_atoms;
use crate::order::check::OrderCallCtx;
use crate::order::check_helpers::check_key_slice_bounds;
use crate::order::field_alg::{
    is_callable_arg, is_int_at_most_one, is_int_type_len_le_one, preserve_recv_key_type,
    resolve_field_path_type, resolve_tuple_index_type, slice_span_text,
};
use crate::order::key_extract::{ExtractedOrderKey, extract_first_arg_key};
use crate::order::lattice::{OrderKeyId, OrderRelation, SeqOrderFact};
use crate::order::propagate::intrinsic_type_order;
use crate::order::slice_diag::{
    RangeSlicePlan, SliceByKeyCheck, SliceByKeyDiagCtx, check_slice_by_key_requirement,
};
use crate::remap::{
    CallbackInput, CollShape, check_remap_callback, extract_collection_shape, wrap_atoms,
};

/// Extracts a normalized [`CollShape`] from any single collection type OR a
/// union of collection types (such as `if flag { xs } else { [] }`).
pub(crate) fn extract_order_coll_shape(arena: &mut TypeArena, ty: TypeId) -> Option<CollShape> {
    if let Some(shape) = extract_collection_shape(arena, ty) {
        return Some(shape);
    }
    let TypeNode::Union(members) = arena.get(ty)?.clone() else {
        return None;
    };
    let mut gs = Vec::with_capacity(members.len());
    let mut ps = Vec::with_capacity(members.len());
    let mut vs = Vec::with_capacity(members.len());
    let (mut finite, mut is_array, mut is_set) = (true, true, true);
    for m in members {
        let s = extract_collection_shape(arena, m)?;
        gs.push(s.guarantee);
        ps.push(s.permission);
        vs.push(s.val);
        (finite, is_array, is_set) = (
            finite && s.finite,
            is_array && s.is_array,
            is_set && s.is_set,
        );
    }
    Some(CollShape {
        guarantee: arena.inter(gs),
        permission: arena.union(ps),
        val: arena.union(vs),
        finite,
        is_array,
        is_set,
    })
}

pub(crate) fn check_slice_by_key_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: OrderCallCtx,
    rest: &[ResolvedCallArg],
    arg_exprs: &[ExprId],
) -> TypeId {
    if rest.is_empty() || rest.len() > 3 {
        let _ = expect_arity(env, "sliceByKey", 1, rest.len(), ctx.span);
        return slice_result_type(&mut env.arena, ctx);
    }
    let has_key_fn = rest.len() >= 2 && is_callable_arg(&mut env.arena, rest[0].ty);
    let (key_atoms, key_fn_may_fail, explicit_key, explicit_key_ty, bound_args) = if has_key_fn {
        parse_slice_by_key_callback(env, inputs, ctx, rest, arg_exprs)
    } else {
        (env.arena.never, false, None, None, rest)
    };
    let is_genuine_map = matches!(env.arena.get(ctx.pure_r), Some(TypeNode::Morphism { .. }))
        && ctx
            .recv_expr
            .is_none_or(|re| !env.orders.is_array_derived(re));
    let key_proj_identity = is_identity_key_proj(
        ctx,
        is_genuine_map,
        has_key_fn,
        key_fn_may_fail,
        explicit_key.as_ref(),
    );
    let input_order = resolve_receiver_order(env, ctx.recv_expr, ctx.pure_r, true);
    let identity_key = OrderKeyId::identity();
    let req_key = resolve_req_key(
        ctx.shape.is_set,
        is_genuine_map,
        has_key_fn,
        key_proj_identity,
        explicit_key.as_ref(),
        &identity_key,
    );
    let expected_key_ty = resolve_slice_key_ty(
        env,
        inputs.interner,
        ctx,
        explicit_key_ty,
        &input_order,
        is_genuine_map,
    );
    let (bound_atoms, range_empty, range_singleton, int_bounds) =
        check_key_slice_bounds(env, inputs.interner, bound_args, expected_key_ty, ctx.span);
    let strict_match = input_order.is_trivial()
        || matches!(&input_order, SeqOrderFact::Ordered(r) if r.strict && req_key.is_none_or(|k| *k == r.key_id));
    let output_trivial = range_empty || (range_singleton && strict_match);
    let explicit_key_text = has_key_fn
        .then(|| inputs.source.and_then(|s| slice_span_text(s, rest[0].span)))
        .flatten();
    let diag_ctx = SliceByKeyDiagCtx {
        call_span: ctx.span,
        receiver_span: ctx.recv_span,
        source: inputs.source,
        explicit_key_text,
        offer_positional_slice_hint: ctx.shape.is_array && !has_key_fn && int_bounds,
    };
    let plan = run_slice_by_key_check(
        env,
        inputs.interner,
        &input_order,
        req_key,
        output_trivial,
        !has_key_fn && !is_genuine_map,
        diag_ctx,
    )
    .with_key_fn_flags(key_fn_may_fail, key_proj_identity);
    record_slice_by_key_plan(env, ctx, plan);
    let out_ty = slice_result_type(&mut env.arena, ctx);
    let all_atoms = env.arena.union([key_atoms, bound_atoms]);
    wrap_atoms(env, out_ty, all_atoms)
}

fn is_identity_key_proj(
    ctx: OrderCallCtx,
    is_genuine_map: bool,
    has_key_fn: bool,
    key_fn_may_fail: bool,
    explicit_key: Option<&ExtractedOrderKey>,
) -> bool {
    has_key_fn
        && !key_fn_may_fail
        && explicit_key.is_some_and(|e| {
            (is_genuine_map && e.is_first_param_proj)
                || (ctx.shape.is_set
                    && (e.is_first_param_proj || (!e.position_dependent && e.key_id.is_identity())))
        })
}

fn resolve_req_key<'a>(
    is_set: bool,
    is_genuine_map: bool,
    has_key_fn: bool,
    key_proj_identity: bool,
    explicit_key: Option<&'a ExtractedOrderKey>,
    identity_key: &'a OrderKeyId,
) -> Option<&'a OrderKeyId> {
    if is_set && key_proj_identity {
        Some(identity_key)
    } else if has_key_fn {
        explicit_key.map(|e| &e.key_id)
    } else if is_genuine_map {
        None
    } else {
        Some(identity_key)
    }
}

fn record_slice_by_key_plan(env: &mut TypeEnv, ctx: OrderCallCtx, plan: RangeSlicePlan) {
    preserve_recv_key_type(env, ctx.recv_expr, ctx.call_id, &plan.output_order);
    if ctx
        .recv_expr
        .is_some_and(|re| env.orders.is_array_derived(re))
    {
        env.orders.mark_array_derived(ctx.call_id);
    }
    env.orders
        .set_expr_fact(ctx.call_id, plan.output_order.clone());
    env.orders
        .record_plan(ctx.call_id, SeqOrderPlan::RangeSlice(plan));
}

fn run_slice_by_key_check(
    env: &mut TypeEnv,
    interner: &Interner,
    input_order: &SeqOrderFact,
    req_key: Option<&OrderKeyId>,
    output_trivial: bool,
    bare_non_map: bool,
    diag_ctx: SliceByKeyDiagCtx<'_>,
) -> RangeSlicePlan {
    match check_slice_by_key_requirement(input_order, req_key, output_trivial, diag_ctx) {
        SliceByKeyCheck::Proven(p) => p,
        SliceByKeyCheck::Rejected { plan, mut diag } => {
            if bare_non_map
                && let SeqOrderFact::Ordered(rel) = input_order
                && !rel.key_id.is_identity()
            {
                diag.notes.push(format!(
                    "receiver is ordered by non-identity key `{}`; pass the explicit key projector `.sliceByKey({}, ...)` so runtime comparison uses the same key",
                    rel.key_id.canonical,
                    rel.key_id.surface_lambda_hint(),
                ));
            }
            push_constrained_diag(env, interner, *diag);
            plan
        }
    }
}

type ParsedSliceKey<'a> = (
    TypeId,
    bool,
    Option<crate::order::key_extract::ExtractedOrderKey>,
    Option<TypeId>,
    &'a [ResolvedCallArg],
);

fn parse_slice_by_key_callback<'a>(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: OrderCallCtx,
    rest: &'a [ResolvedCallArg],
    arg_exprs: &[ExprId],
) -> ParsedSliceKey<'a> {
    let cb = CallbackInput {
        op_name: "sliceByKey",
        fn_ty: rest[0].ty,
        unary_in: ctx.shape.val,
        binary_in: (ctx.shape.permission, ctx.shape.val),
        span: rest[0].span,
    };
    let (two_arg, fa, kty) = check_remap_callback(env, inputs.interner, cb);
    let pure_k = without_atoms(&mut env.arena, kty);
    let ka = extract_atoms(&mut env.arena, kty);
    if pure_k != env.arena.never {
        check_key_type(env, inputs.interner, pure_k, rest[0].span);
    }
    let ext = extract_first_arg_key(
        inputs,
        &mut env.arena,
        &env.binder_defs,
        arg_exprs,
        ctx.shape.val,
        two_arg,
    );
    let key_fn_may_fail = fa != env.arena.never
        || ka != env.arena.never
        || arg_exprs
            .first()
            .is_some_and(|&ke| callback_body_has_atoms(env, inputs.ast, ke));
    (
        env.arena.union([fa, ka]),
        key_fn_may_fail,
        Some(ext),
        Some(pure_k),
        &rest[1..],
    )
}

fn record_positional_slice(
    env: &mut TypeEnv,
    ctx: OrderCallCtx,
    output_trivial: bool,
    reason: impl Into<String>,
) {
    let input_order = resolve_receiver_order(env, ctx.recv_expr, ctx.pure_r, false);
    let plan = RangeSlicePlan::positional(&input_order, output_trivial, reason);
    preserve_recv_key_type(env, ctx.recv_expr, ctx.call_id, &plan.output_order);
    env.orders
        .set_expr_fact(ctx.call_id, plan.output_order.clone());
    env.orders
        .record_plan(ctx.call_id, SeqOrderPlan::RangeSlice(plan));
}

pub(crate) fn check_range_arg_slice(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: OrderCallCtx,
    rest: &[ResolvedCallArg],
) -> TypeId {
    let (atoms, pure_arg) = split_arg(env, rest[0].ty);
    let mut output_trivial = false;
    match env.arena.get(pure_arg).cloned() {
        Some(TypeNode::Range { elem, .. }) => {
            require_int(env, inputs.interner, "slice", elem, rest[0].span);
            output_trivial = is_int_type_len_le_one(&env.arena, elem);
        }
        _ if pure_arg == env.arena.never => {}
        _ => {
            let d = invalid_op_diag(
                &env.arena,
                inputs.interner,
                rest[0].span,
                "slice",
                &[pure_arg],
                "1-argument `.slice(range)` expects an integer range such as `lo..<hi` or `lo..=hi`",
            );
            push_constrained_diag(env, inputs.interner, d);
        }
    }
    record_positional_slice(
        env,
        ctx,
        output_trivial,
        "positional range slice preserves source order relation",
    );
    let out_ty = if ctx.is_bytes {
        env.arena.bytes_ty
    } else if matches!(env.arena.get(ctx.pure_r), Some(TypeNode::Range { .. })) {
        env.arena.finite_range(ctx.shape.val)
    } else {
        env.arena.array(ctx.shape.val)
    };
    let atom_ty = env.arena.union(atoms);
    wrap_atoms(env, out_ty, atom_ty)
}

pub(crate) fn check_take_drop_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: OrderCallCtx,
    name: &str,
    rest: &[ResolvedCallArg],
) -> TypeId {
    if !expect_arity(env, name, 1, rest.len(), ctx.span) {
        return env.arena.array(ctx.shape.val);
    }
    let (atoms, pure_n) = split_arg(env, rest[0].ty);
    require_int(env, inputs.interner, name, pure_n, rest[0].span);
    let output_trivial = name == "take" && is_int_at_most_one(&env.arena, pure_n);
    record_positional_slice(
        env,
        ctx,
        output_trivial,
        format!("`.{name}(n)` preserves source order relation"),
    );
    let range_finite = match env.arena.get(ctx.pure_r) {
        Some(TypeNode::Range { finite, .. }) => Some(*finite),
        _ => None,
    };
    let out_ty = if ctx.is_bytes {
        env.arena.bytes_ty
    } else if let Some(finite) = range_finite {
        if name == "drop" && !finite {
            ctx.pure_r
        } else {
            env.arena.finite_range(ctx.shape.val)
        }
    } else {
        env.arena.array(ctx.shape.val)
    };
    let atom_ty = env.arena.union(atoms);
    wrap_atoms(env, out_ty, atom_ty)
}

pub(crate) fn resolve_receiver_order(
    env: &TypeEnv,
    recv_expr: Option<ExprId>,
    pure_r: TypeId,
    allow_map_key_order: bool,
) -> SeqOrderFact {
    if let Some(re) = recv_expr
        && let Some(fact) = env.orders.stored_expr_fact(re)
    {
        let is_map_key = matches!(
            fact,
            SeqOrderFact::Ordered(r) if r.key_id.canonical == "map_key"
        );
        if allow_map_key_order || !is_map_key {
            return fact.clone();
        }
        return SeqOrderFact::Unknown;
    }
    if allow_map_key_order
        && matches!(env.arena.get(pure_r), Some(TypeNode::Morphism { .. }))
        && recv_expr.is_none_or(|re| !env.orders.is_array_derived(re))
    {
        return SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::from_canonical(
            "map_key",
        )));
    }
    intrinsic_type_order(env, pure_r)
}

fn resolve_slice_key_ty(
    env: &mut TypeEnv,
    interner: &Interner,
    ctx: OrderCallCtx,
    explicit: Option<TypeId>,
    input_order: &SeqOrderFact,
    is_genuine_map: bool,
) -> TypeId {
    if let Some(kty) = explicit {
        return kty;
    }
    if is_genuine_map {
        return ctx.shape.permission;
    }
    let inferred = match input_order {
        SeqOrderFact::Ordered(rel) if rel.key_id.is_identity() => Some(ctx.shape.val),
        SeqOrderFact::Ordered(rel) => rel
            .key_id
            .as_field_path()
            .and_then(|s| resolve_field_path_type(&mut env.arena, interner, ctx.shape.val, &s))
            .or_else(|| {
                let idxs: Vec<usize> = rel
                    .key_id
                    .canonical
                    .strip_prefix("tuple_idx:")?
                    .split('.')
                    .map(|s| s.parse().ok())
                    .collect::<Option<_>>()?;
                resolve_tuple_index_type(&env.arena, ctx.shape.val, &idxs)
            })
            .or_else(|| ctx.recv_expr.and_then(|re| env.orders.expr_key_type(re))),
        SeqOrderFact::Trivial | SeqOrderFact::Unknown => Some(ctx.shape.val),
    };
    if let Some(kty) = inferred {
        return kty;
    }
    let d = invalid_op_diag(
        &env.arena,
        interner,
        ctx.span,
        "sliceByKey",
        &[ctx.pure_r],
        "bare `sliceByKey` cannot determine the ordered key type; pass an explicit key callback `sliceByKey(k, lo..hi)`",
    );
    push_constrained_diag(env, interner, d);
    env.arena.any
}

fn slice_result_type(arena: &mut TypeArena, ctx: OrderCallCtx) -> TypeId {
    if ctx.shape.is_set {
        arena.set(ctx.shape.val)
    } else if matches!(arena.get(ctx.pure_r), Some(TypeNode::Morphism { .. })) {
        arena.bounded_morphism(
            arena.never,
            ctx.shape.permission,
            ctx.shape.val,
            ctx.shape.finite,
        )
    } else {
        arena.array(ctx.shape.val)
    }
}
