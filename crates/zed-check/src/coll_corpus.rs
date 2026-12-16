//! Corpus-driven collection surface checking: `.sum`, `.first`, `.last`,
//! `.concat(sep)`, `.foldl`, `.flatMap`, `Utf8String.sliceCodePoints(range)`,
//! bidirectional callback parameter inference, and `::len` / `::card` /
//! `::domain` read facets (`design/03-03`).

#![forbid(unsafe_code)]

mod facets_peek;

pub(crate) use self::facets_peek::{
    expected_corpus_method_param_types, peek_init_arg_type, try_check_corpus_read_facet,
};

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{TypeArena, TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};

use crate::atom_bubble::merge_operand_atoms;
use crate::calls::ResolvedCallArg;
use crate::coll_ops::CollectionOp;
use crate::coll_seq::{expect_arity, require_finite, require_int, split_arg};
use crate::diag::invalid_op_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::order::extract_order_coll_shape;
use crate::rec::peel_mu_head;

/// Checks corpus-driven zero-argument collection fields (`.sum`, `.first`, `.last`).
pub(crate) fn try_check_corpus_coll_field(
    env: &mut TypeEnv,
    interner: &Interner,
    id: ExprId,
    field: SymId,
    recv_ty: TypeId,
    span: Span,
) -> Option<TypeId> {
    if let Some(ty) =
        crate::coll_search::try_check_search_coll_field(env, interner, id, field, recv_ty, span)
    {
        return Some(ty);
    }
    let fname = interner.resolve(field)?;
    if !matches!(fname, "sum" | "first" | "last") {
        return None;
    }
    let atoms = extract_atoms(&mut env.arena, recv_ty);
    let pure = without_atoms(&mut env.arena, recv_ty);
    let shape = extract_order_coll_shape(&mut env.arena, pure)?;
    require_finite(env, interner, fname, pure, span);
    let (non_empty, _) = crate::coll_search::coll_non_empty_and_singleton(&env.arena, pure, shape);
    let elem_or_none = if non_empty {
        shape.val
    } else {
        env.arena.union([shape.val, env.remaps.none_ty])
    };
    let (cop, res) = match fname {
        "sum" => check_sum_shape(env, interner, shape.val, span),
        "first" => (CollectionOp::CollFirst, elem_or_none),
        _ => (CollectionOp::CollLast, elem_or_none),
    };
    env.coll_ops.insert(id, cop);
    env.resolved_builtin_spans.insert(span);
    Some(wrap_atoms(&mut env.arena, res, atoms))
}

fn check_sum_shape(
    env: &mut TypeEnv,
    interner: &Interner,
    val_ty: TypeId,
    span: Span,
) -> (CollectionOp, TypeId) {
    let val_atoms = extract_atoms(&mut env.arena, val_ty);
    let val_pure = without_atoms(&mut env.arena, val_ty);
    let (is_float, base) = if val_pure == env.arena.never
        || is_subtype(&env.arena, val_pure, env.arena.int_ty).unwrap_or(false)
    {
        (false, env.arena.int_ty)
    } else if is_subtype(&env.arena, val_pure, env.arena.f64_ty).unwrap_or(false)
        || is_subtype(&env.arena, val_pure, env.arena.f32_ty).unwrap_or(false)
    {
        (true, env.arena.f64_ty)
    } else if is_subtype(&env.arena, val_pure, env.arena.rat_ty).unwrap_or(false) {
        (false, env.arena.rat_ty)
    } else {
        push_bad_op(
            env,
            interner,
            span,
            "sum",
            &[val_ty],
            "`.sum` requires a numeric (`int`, `f64`, `f32`, or `rat`) collection",
        );
        (false, env.arena.int_ty)
    };
    (
        CollectionOp::CollSum { is_float },
        wrap_atoms(&mut env.arena, base, val_atoms),
    )
}

/// Checks corpus-driven collection and string methods (`.concat(sep)`, `.foldl`,
/// `.flatMap`, `Utf8String.sliceCodePoints(range)`, and 0-arg `.sum`/`.first`/`.last`).
pub(crate) fn try_check_corpus_coll_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    method: SymId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let mname = inputs.interner.resolve(method)?;
    let recv = args.first()?;
    let rest = &args[1..];
    match mname {
        "sum" | "first" | "last" if rest.is_empty() => {
            try_check_corpus_coll_field(env, inputs.interner, call_id, method, recv.ty, span)
        }
        "concat" => check_str_join_method(env, inputs.interner, call_id, recv.ty, rest, span),
        "foldl" => check_foldl_method(env, inputs.interner, call_id, recv.ty, rest, span),
        "flatMap" => check_flat_map_method(env, inputs.interner, call_id, recv.ty, rest, span),
        "sliceCodePoints" => {
            check_slice_codepoints_method(env, inputs.interner, call_id, recv.ty, rest, span)
        }
        _ => crate::coll_search::try_check_search_coll_method(
            env, inputs, call_id, method, args, span,
        ),
    }
}

fn check_str_join_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    if rest.len() != 1 {
        return None;
    }
    let sep_pure = without_atoms(&mut env.arena, rest[0].ty);
    if sep_pure == env.arena.never
        || !is_subtype(&env.arena, sep_pure, env.arena.str_ty).unwrap_or(false)
    {
        return None;
    }
    let (atoms_r, shape) = extract_finite_recv(env, interner, "concat", recv_ty, span)?;
    let (mut atoms, _) = split_arg(env, rest[0].ty);
    let val_atoms = extract_atoms(&mut env.arena, shape.val);
    let val_pure = without_atoms(&mut env.arena, shape.val);
    if val_pure != env.arena.never
        && !is_subtype(&env.arena, val_pure, env.arena.str_ty).unwrap_or(false)
    {
        push_bad_op(
            env,
            interner,
            span,
            "concat",
            &[recv_ty, rest[0].ty],
            "`.concat(sep)` requires a collection of `Utf8String` elements",
        );
    }
    push_non_never(&mut atoms, atoms_r, env.arena.never);
    push_non_never(&mut atoms, val_atoms, env.arena.never);
    Some(record_corpus_op(
        env,
        call_id,
        CollectionOp::StrJoin,
        env.arena.str_ty,
        &atoms,
        span,
    ))
}

fn check_foldl_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    check_foldl_like_method(env, interner, call_id, "foldl", recv_ty, rest, span)
}

pub(crate) fn check_foldl_like_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    op_name: &str,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let (atoms_r, shape) = extract_finite_recv(env, interner, op_name, recv_ty, span)?;
    if !expect_arity(env, op_name, 2, rest.len(), span) {
        return Some(env.arena.any);
    }
    let init_ty = rest[0].ty;
    let (mut atoms, fn_pure) = split_arg(env, rest[1].ty);
    let ret_ty = match extract_fn_signature(&env.arena, fn_pure) {
        Some((params, ret)) if params.len() == 2 => {
            if !is_subtype(&env.arena, init_ty, params[0]).unwrap_or(false) {
                push_bad_op(
                    env,
                    interner,
                    rest[0].span,
                    "foldl",
                    &[init_ty, params[0]],
                    "`foldl` initial value does not match accumulator parameter type",
                );
            }
            check_cb_elem_param(
                env,
                interner,
                "foldl",
                shape.val,
                params[1],
                rest[1].span,
                &mut atoms,
            );
            if ret != env.arena.never && !is_subtype(&env.arena, ret, params[0]).unwrap_or(false) {
                push_bad_op(
                    env,
                    interner,
                    rest[1].span,
                    "foldl",
                    &[ret, params[0]],
                    "`foldl` step return type does not match accumulator parameter type",
                );
            }
            env.arena.union([init_ty, ret])
        }
        _ => {
            push_bad_op(
                env,
                interner,
                rest[1].span,
                "foldl",
                &[rest[1].ty],
                "`foldl` expects a 2-argument `(acc, elem) -> next` step function",
            );
            init_ty
        }
    };
    push_non_never(&mut atoms, atoms_r, env.arena.never);
    Some(record_corpus_op(
        env,
        call_id,
        CollectionOp::CollFoldl,
        ret_ty,
        &atoms,
        span,
    ))
}

fn check_flat_map_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let (atoms_r, shape) = extract_finite_recv(env, interner, "flatMap", recv_ty, span)?;
    if !expect_arity(env, "flatMap", 1, rest.len(), span) {
        return Some(env.arena.array(env.arena.any));
    }
    let (mut atoms, fn_pure) = split_arg(env, rest[0].ty);
    let elem_out = match extract_fn_signature(&env.arena, fn_pure) {
        Some((params, ret)) if params.len() == 1 => {
            check_cb_elem_param(
                env,
                interner,
                "flatMap",
                shape.val,
                params[0],
                rest[0].span,
                &mut atoms,
            );
            let ret_atoms = extract_atoms(&mut env.arena, ret);
            push_non_never(&mut atoms, ret_atoms, env.arena.never);
            let ret_pure = without_atoms(&mut env.arena, ret);
            if ret_pure == env.arena.never {
                env.arena.never
            } else if let Some(inner) = extract_order_coll_shape(&mut env.arena, ret_pure) {
                inner.val
            } else {
                push_bad_op(
                    env,
                    interner,
                    rest[0].span,
                    "flatMap",
                    &[ret],
                    "`flatMap` callback must return a collection",
                );
                env.arena.any
            }
        }
        _ => {
            push_bad_op(
                env,
                interner,
                rest[0].span,
                "flatMap",
                &[rest[0].ty],
                "`flatMap` expects a 1-argument callback returning a collection",
            );
            env.arena.any
        }
    };
    push_non_never(&mut atoms, atoms_r, env.arena.never);
    let arr_ty = env.arena.array(elem_out);
    Some(record_corpus_op(
        env,
        call_id,
        CollectionOp::CollFlatMap,
        arr_ty,
        &atoms,
        span,
    ))
}

fn check_slice_codepoints_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    if pure_r == env.arena.never
        || !is_subtype(&env.arena, pure_r, env.arena.str_ty).unwrap_or(false)
    {
        return None;
    }
    let mut atoms = Vec::new();
    let cop = if rest.len() == 2 {
        let (a0, p0) = split_arg(env, rest[0].ty);
        let (a1, p1) = split_arg(env, rest[1].ty);
        require_int(env, interner, "sliceCodePoints", p0, rest[0].span);
        require_int(env, interner, "sliceCodePoints", p1, rest[1].span);
        atoms.extend(a0);
        atoms.extend(a1);
        CollectionOp::StrSlice
    } else if expect_arity(env, "sliceCodePoints", 1, rest.len(), span) {
        let (a0, p0) = split_arg(env, rest[0].ty);
        atoms.extend(a0);
        match env.arena.get(p0).cloned() {
            Some(TypeNode::Range { elem, .. })
                if is_subtype(&env.arena, elem, env.arena.int_ty).unwrap_or(false) =>
            {
                require_finite(env, interner, "sliceCodePoints", p0, rest[0].span);
            }
            _ => push_bad_op(
                env,
                interner,
                rest[0].span,
                "sliceCodePoints",
                &[p0],
                "`Utf8String.sliceCodePoints` expects a finite integer range `lo..<hi` or `lo..=hi`",
            ),
        }
        CollectionOp::StrSliceRange
    } else {
        CollectionOp::StrSliceRange
    };
    push_non_never(&mut atoms, atoms_r, env.arena.never);
    Some(record_corpus_op(
        env,
        call_id,
        cop,
        env.arena.str_ty,
        &atoms,
        span,
    ))
}

fn extract_finite_recv(
    env: &mut TypeEnv,
    interner: &Interner,
    op_name: &str,
    recv_ty: TypeId,
    span: Span,
) -> Option<(TypeId, crate::remap::CollShape)> {
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    let shape = extract_order_coll_shape(&mut env.arena, pure_r)?;
    require_finite(env, interner, op_name, pure_r, span);
    Some((atoms_r, shape))
}

fn check_cb_elem_param(
    env: &mut TypeEnv,
    interner: &Interner,
    op_name: &str,
    elem_ty: TypeId,
    param_ty: TypeId,
    span: Span,
    atoms: &mut Vec<TypeId>,
) {
    if is_subtype(&env.arena, elem_ty, param_ty).unwrap_or(false) {
        return;
    }
    let pure = without_atoms(&mut env.arena, elem_ty);
    if pure != env.arena.never && is_subtype(&env.arena, pure, param_ty).unwrap_or(false) {
        let va = extract_atoms(&mut env.arena, elem_ty);
        push_non_never(atoms, va, env.arena.never);
    } else {
        push_bad_op(
            env,
            interner,
            span,
            op_name,
            &[elem_ty, param_ty],
            "callback element parameter does not match collection elements",
        );
    }
}

fn push_bad_op(
    env: &mut TypeEnv,
    interner: &Interner,
    span: Span,
    op: &str,
    tys: &[TypeId],
    msg: &str,
) {
    let d = invalid_op_diag(&env.arena, interner, span, op, tys, msg);
    env.push_diag(d);
}

fn record_corpus_op(
    env: &mut TypeEnv,
    call_id: ExprId,
    cop: CollectionOp,
    core: TypeId,
    atoms: &[TypeId],
    span: Span,
) -> TypeId {
    env.coll_ops.insert(call_id, cop);
    env.resolved_builtin_spans.insert(span);
    let bubbled = merge_operand_atoms(&mut env.arena, env.errs_sym, atoms);
    wrap_atoms(&mut env.arena, core, bubbled)
}

fn push_non_never(out: &mut Vec<TypeId>, val: TypeId, never: TypeId) {
    if val != never {
        out.push(val);
    }
}

fn extract_fn_signature(arena: &TypeArena, ty: TypeId) -> Option<(Vec<TypeId>, TypeId)> {
    match arena.get(peel_mu_head(arena, ty))? {
        TypeNode::Fn { params, ret } => Some((params.to_vec(), *ret)),
        _ => None,
    }
}

pub(super) fn wrap_atoms(arena: &mut TypeArena, core: TypeId, atoms: TypeId) -> TypeId {
    if atoms == arena.never {
        core
    } else {
        arena.union([core, atoms])
    }
}
