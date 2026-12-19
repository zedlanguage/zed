//! Static typing, complement type narrowing, `for ... where match`,
//! `.whereMap`, `.partition`, `.partitionMap`, and bidirectional callback
//! expectations (`design/03-03 §3.4.1`, Wave Q3).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};
use zed_zir::coll_part_win_mode as m;

use crate::calls::ResolvedCallArg;
use crate::coll_part_win_dedup::extract_closed_atom_union;
pub(crate) use crate::coll_part_win_dedup::try_narrow_partition_complement;
use crate::coll_part_win_seq::{check_cpw_seq_field, check_cpw_seq_method, recv_expr_of};
use crate::coll_seq::{expect_arity, require_finite, split_arg};
use crate::diag::invalid_op_diag;
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::order::check_slice::{extract_order_coll_shape, resolve_receiver_order};
use crate::order::field_alg::{bytes_shape, preserve_recv_key_type};
use crate::remap::{
    CallbackInput, CollShape, check_remap_callback, extract_call_arg_exprs, wrap_atoms,
};

/// Checked lowering plan for a Wave Q3 collection operation (`design/03-03 §3.4.1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CollPartWinPlan {
    /// Mode constant from [`zed_zir::coll_part_win_mode`].
    pub mode: i64,
    /// Number of runtime operand expressions including the receiver.
    pub arg_count: usize,
    /// Compile-time constant boolean fold (e.g., `OrderTable`-proven `isSorted`).
    pub const_bool: Option<bool>,
    /// Optional sentinel atom to skip (`#none`) for `whereMap`.
    pub skip_atom: Option<SymId>,
    /// Deterministic sorted `(atom_tag_sym, record_field_sym)` pairs for `partitionMap`.
    pub partition_map_tags: Vec<(SymId, SymId)>,
}

/// Checks zero-arg Wave Q3 field-style properties (`.isSorted`, `.pairs`,
/// `.distinct`, `.dedup`, `.frequencies`).
pub(crate) fn try_check_coll_part_win_field(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    field: SymId,
    recv_ty: TypeId,
    span: Span,
) -> Option<TypeId> {
    let fname: &'static str = match inputs.interner.resolve(field)? {
        "isSorted" => "isSorted",
        "pairs" => "pairs",
        "distinct" => "distinct",
        "dedup" => "dedup",
        "frequencies" => "frequencies",
        _ => return None,
    };
    check_cpw_seq_field(env, inputs, id, fname, recv_ty, span)
}

/// Computes bidirectional expected lambda parameter types for Wave Q3 methods.
pub(crate) fn expected_coll_part_win_param_types(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    method: SymId,
    recv_ty: Option<TypeId>,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    let mname = inputs.interner.resolve(method)?;
    let rty = recv_ty?;
    let pure = without_atoms(&mut env.arena, rty);
    let shape = extract_cpw_shape(&mut env.arena, pure)?;
    let any = env.arena.any;
    let bool_ty = env.arena.bool_ty;
    let bin = (shape.permission, shape.val);
    let arity = args
        .first()
        .and_then(|a| a.value)
        .and_then(|e| lambda_arity(inputs.ast, e));
    let cb = match mname {
        "whereMap" | "partitionMap" | "isSortedBy" | "distinctBy" | "countsBy" => {
            expected_cb(&mut env.arena, arity, shape.val, bin, any)
        }
        "partition" | "takeWhile" | "dropWhile" | "span" | "splitWhen" => {
            expected_cb(&mut env.arena, arity, shape.val, bin, bool_ty)
        }
        "dedupBy" => env.arena.func([shape.val, shape.val], bool_ty),
        _ => return None,
    };
    Some(vec![cb])
}

/// Checks built-in Wave Q3 collection methods.
pub(crate) fn try_check_coll_part_win_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    method: SymId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let raw_name = inputs.interner.resolve(method)?;
    let seq_name = crate::coll_part_win_seq::cpw_seq_method_static(raw_name);
    if !matches!(raw_name, "whereMap" | "partition" | "partitionMap") && seq_name.is_none() {
        return None;
    }
    let first = args.first()?;
    let atoms_r = extract_atoms(&mut env.arena, first.ty);
    let pure_r = without_atoms(&mut env.arena, first.ty);
    let rest = &args[1..];
    if let Some(mname) = seq_name {
        let out = check_cpw_seq_method(env, inputs, call_id, mname, pure_r, rest, span)?;
        env.resolved_builtin_spans.insert(span);
        return Some(wrap_atoms(env, out, atoms_r));
    }
    let mname = raw_name;
    let shape = extract_cpw_shape(&mut env.arena, pure_r)?;
    let is_bytes = matches!(env.arena.get(pure_r), Some(TypeNode::Bytes));
    let recv_expr = recv_expr_of(inputs.ast, call_id);
    let (_, arg_exprs) = extract_call_arg_exprs(inputs.ast, call_id);
    let out = match mname {
        "whereMap" => {
            check_where_map_op(env, inputs, call_id, pure_r, shape, rest, recv_expr, span)
        }
        "partition" => check_partition_op(
            env, inputs, call_id, pure_r, shape, is_bytes, rest, &arg_exprs, recv_expr, span,
        ),
        "partitionMap" => check_partition_map_op(env, inputs, call_id, pure_r, shape, rest, span),
        _ => return None,
    };
    env.resolved_builtin_spans.insert(span);
    Some(wrap_atoms(env, out, atoms_r))
}

/// Strips the synthetic `#__where_match_skip` sentinel atom from a `for ... where match` body type.
pub(crate) fn strip_where_match_skip(
    arena: &mut TypeArena,
    interner: &zed_intern::Interner,
    ty: TypeId,
) -> TypeId {
    strip_sentinel_atom(arena, ty, interner.get(zed_syntax::WHERE_MATCH_SKIP_ATOM))
}

#[expect(
    clippy::too_many_arguments,
    reason = "whereMap checker needs receiver type, shape, callback arg, and span"
)]
fn check_where_map_op(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    pure_r: TypeId,
    shape: CollShape,
    rest: &[ResolvedCallArg],
    recv_expr: Option<ExprId>,
    span: Span,
) -> TypeId {
    require_finite(env, inputs.interner, "whereMap", pure_r, span);
    if !expect_arity(env, "whereMap", 1, rest.len(), span) {
        let any = env.arena.any;
        return rebuild_coll_type(&mut env.arena, shape, false, any);
    }
    let (two_arg, fn_atoms, ret_ty) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "whereMap",
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    let none_sym = inputs.interner.get("none");
    let elem_ty = strip_sentinel_atom(&mut env.arena, ret_ty, none_sym);
    let out_ty = rebuild_coll_type(&mut env.arena, shape, false, elem_ty);
    propagate_subseq_order(env, recv_expr, call_id, pure_r);
    env.orders.record_coll_part_win(
        call_id,
        CollPartWinPlan {
            mode: if two_arg {
                m::WHERE_MAP_2
            } else {
                m::WHERE_MAP_1
            },
            arg_count: 2,
            const_bool: None,
            skip_atom: none_sym,
            partition_map_tags: Vec::new(),
        },
    );
    wrap_atoms(env, out_ty, fn_atoms)
}

#[expect(
    clippy::too_many_arguments,
    reason = "partition checker performs complement type narrowing across collection kinds"
)]
fn check_partition_op(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    pure_r: TypeId,
    shape: CollShape,
    is_bytes: bool,
    rest: &[ResolvedCallArg],
    arg_exprs: &[ExprId],
    recv_expr: Option<ExprId>,
    span: Span,
) -> TypeId {
    require_finite(env, inputs.interner, "partition", pure_r, span);
    if !expect_arity(env, "partition", 1, rest.len(), span) {
        let c = rebuild_coll_type(&mut env.arena, shape, is_bytes, shape.val);
        return env.arena.tuple([c, c]);
    }
    let (two_arg, fn_atoms, pred_ret) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "partition",
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    let (pred_atoms, pure_pred) = split_arg(env, pred_ret);
    check_bool_pred(env, inputs, "partition", pure_pred, rest[0].span);
    let (yes_val, no_val) = arg_exprs
        .first()
        .copied()
        .and_then(|pe| try_narrow_partition_complement(env, inputs, pe, shape.val))
        .unwrap_or((shape.val, shape.val));
    let yes_coll = rebuild_coll_type(&mut env.arena, shape, is_bytes, yes_val);
    let no_coll = rebuild_coll_type(&mut env.arena, shape, is_bytes, no_val);
    let out_ty = env.arena.tuple([yes_coll, no_coll]);
    propagate_subseq_order(env, recv_expr, call_id, pure_r);
    env.orders.record_coll_part_win(
        call_id,
        CollPartWinPlan {
            mode: if two_arg {
                m::PARTITION_2
            } else {
                m::PARTITION_1
            },
            arg_count: 2,
            const_bool: None,
            skip_atom: None,
            partition_map_tags: Vec::new(),
        },
    );
    let pa = env.arena.union(pred_atoms);
    let all_atoms = env.arena.union([fn_atoms, pa]);
    wrap_atoms(env, out_ty, all_atoms)
}

fn check_partition_map_op(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    pure_r: TypeId,
    shape: CollShape,
    rest: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    require_finite(env, inputs.interner, "partitionMap", pure_r, span);
    if !expect_arity(env, "partitionMap", 1, rest.len(), span) {
        return env.arena.record([]);
    }
    let (two_arg, fn_atoms, ret_ty) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "partitionMap",
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    let Some(buckets) = extract_closed_atom_union(&mut env.arena, ret_ty) else {
        let d = invalid_op_diag(
            &env.arena,
            inputs.interner,
            rest[0].span,
            "partitionMap",
            &[ret_ty],
            "partitionMap callback must return a closed union of atoms or tagged payloads",
        );
        push_constrained_diag(env, inputs.interner, d);
        let empty = env.arena.record([]);
        return wrap_atoms(env, empty, fn_atoms);
    };
    let mut sorted = buckets;
    sorted.sort_by_key(|(sym, _)| inputs.interner.resolve(*sym).unwrap_or(""));
    let mut fields = Vec::with_capacity(sorted.len());
    let mut tag_pairs = Vec::with_capacity(sorted.len());
    for (tag_sym, elem_ty) in sorted {
        let coll_ty = rebuild_coll_type(&mut env.arena, shape, false, elem_ty);
        fields.push((tag_sym, coll_ty));
        tag_pairs.push((tag_sym, tag_sym));
    }
    let out_ty = env.arena.record(fields);
    env.orders.record_coll_part_win(
        call_id,
        CollPartWinPlan {
            mode: if two_arg {
                m::PARTITION_MAP_2
            } else {
                m::PARTITION_MAP_1
            },
            arg_count: 2,
            const_bool: None,
            skip_atom: None,
            partition_map_tags: tag_pairs,
        },
    );
    wrap_atoms(env, out_ty, fn_atoms)
}

fn strip_sentinel_atom(arena: &mut TypeArena, ty: TypeId, sentinel: Option<SymId>) -> TypeId {
    let Some(sym) = sentinel else {
        return ty;
    };
    let sent_ty = arena.atom(sym);
    arena.diff(ty, sent_ty)
}

pub(crate) fn extract_cpw_shape(arena: &mut TypeArena, pure_r: TypeId) -> Option<CollShape> {
    if matches!(arena.get(pure_r), Some(TypeNode::Bytes)) {
        Some(bytes_shape(arena))
    } else {
        let mut shape = extract_order_coll_shape(arena, pure_r)?;
        if matches!(arena.get(pure_r), Some(TypeNode::Range { .. })) {
            shape.is_array = true;
        }
        Some(shape)
    }
}

pub(crate) fn rebuild_coll_type(
    arena: &mut TypeArena,
    shape: CollShape,
    is_bytes: bool,
    elem_ty: TypeId,
) -> TypeId {
    if is_bytes {
        arena.bytes_ty
    } else if shape.is_set {
        arena.set(elem_ty)
    } else if shape.is_array {
        arena.array(elem_ty)
    } else {
        arena.bounded_morphism(arena.never, shape.permission, elem_ty, shape.finite)
    }
}

pub(crate) fn propagate_subseq_order(
    env: &mut TypeEnv,
    recv_expr: Option<ExprId>,
    call_id: ExprId,
    pure_r: TypeId,
) {
    let input_order = resolve_receiver_order(env, recv_expr, pure_r, false);
    let output_order = input_order.preserve_subsequence();
    preserve_recv_key_type(env, recv_expr, call_id, &output_order);
    env.orders.set_expr_fact(call_id, output_order);
}

pub(crate) fn check_bool_pred(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    op_name: &str,
    pure_pred: TypeId,
    span: Span,
) {
    if pure_pred != env.arena.never
        && !is_subtype(&env.arena, pure_pred, env.arena.bool_ty).unwrap_or(false)
    {
        let d = invalid_op_diag(
            &env.arena,
            inputs.interner,
            span,
            op_name,
            &[pure_pred],
            "predicate must return `bool`",
        );
        push_constrained_diag(env, inputs.interner, d);
    }
}

fn lambda_arity(ast: &AstArena, expr: ExprId) -> Option<usize> {
    match ast.expr(expr) {
        Some(Expr::Lambda { params, .. }) => Some(params.len()),
        _ => None,
    }
}

fn expected_cb(
    arena: &mut TypeArena,
    arity: Option<usize>,
    unary: TypeId,
    binary: (TypeId, TypeId),
    ret: TypeId,
) -> TypeId {
    if arity == Some(2) {
        arena.func([binary.0, binary.1], ret)
    } else {
        arena.func([unary], ret)
    }
}
