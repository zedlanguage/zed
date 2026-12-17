//! Method type-checkers for Wave Q2 witness searches, extrema, `topK`/`bottomK`,
//! `.foldr`, and `.reduce` (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{TypeArena, TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};

use crate::atom_bubble::merge_operand_atoms;
use crate::calls::ResolvedCallArg;
use crate::coll_ops::{CollectionOp, check_key_type};
use crate::coll_seq::{expect_arity, require_finite, require_int, split_arg};
use crate::diag::invalid_op_diag;
use crate::env::TypeEnv;
use crate::rec::peel_mu_head;
use crate::remap::{CallbackInput, check_remap_callback};

use super::{
    CollSearchOp, SearchKind, coll_non_empty_and_singleton, extract_search_coll_shape, wrap_atoms,
};

pub(super) fn check_pred_search(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    mname: &'static str,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    let (shape, key_kind) = extract_search_coll_shape(&mut env.arena, pure_r)?;
    require_finite(env, interner, mname, pure_r, span);
    if !expect_arity(env, mname, 1, rest.len(), span) {
        return Some(env.arena.union([shape.val, env.remaps.none_ty]));
    }
    let (two_arg, fn_atoms, ret_ty) = check_remap_callback(
        env,
        interner,
        CallbackInput {
            op_name: mname,
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    let ret_atoms = extract_atoms(&mut env.arena, ret_ty);
    let ret_pure = without_atoms(&mut env.arena, ret_ty);
    if ret_pure != env.arena.never
        && !is_subtype(&env.arena, ret_pure, env.arena.bool_ty).unwrap_or(false)
    {
        env.push_diag(invalid_op_diag(
            &env.arena,
            interner,
            rest[0].span,
            mname,
            &[ret_ty],
            "search predicate must return `bool`",
        ));
    }
    let (kind, core) = match mname {
        "find" => (
            SearchKind::Find,
            env.arena.union([shape.val, env.remaps.none_ty]),
        ),
        "findLast" => (
            SearchKind::FindLast,
            env.arena.union([shape.val, env.remaps.none_ty]),
        ),
        "findAny" => (
            SearchKind::FindAny,
            env.arena.union([shape.val, env.remaps.none_ty]),
        ),
        "findKey" => (
            SearchKind::FindKey,
            env.arena.union([shape.permission, env.remaps.none_ty]),
        ),
        "findEntry" => {
            let pair = env.arena.tuple([shape.permission, shape.val]);
            (
                SearchKind::FindEntry,
                env.arena.union([pair, env.remaps.none_ty]),
            )
        }
        _ => (
            SearchKind::OnlyPred,
            env.arena
                .union([shape.val, env.remaps.none_ty, env.remaps.multiple_ty]),
        ),
    };
    let cop = CollectionOp::CollSearch(CollSearchOp::new(kind, two_arg, key_kind, false));
    Some(finish_search_op(
        env,
        call_id,
        cop,
        core,
        &[atoms_r, fn_atoms, ret_atoms],
        span,
    ))
}

pub(super) fn check_find_map(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    let (shape, key_kind) = extract_search_coll_shape(&mut env.arena, pure_r)?;
    require_finite(env, interner, "findMap", pure_r, span);
    if !expect_arity(env, "findMap", 1, rest.len(), span) {
        return Some(env.arena.union([env.arena.any, env.remaps.none_ty]));
    }
    let (two_arg, fn_atoms, ret_ty) = check_remap_callback(
        env,
        interner,
        CallbackInput {
            op_name: "findMap",
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    let core = env.arena.union([ret_ty, env.remaps.none_ty]);
    let cop = CollectionOp::CollSearch(CollSearchOp::new(
        SearchKind::FindMap,
        two_arg,
        key_kind,
        false,
    ));
    Some(finish_search_op(
        env,
        call_id,
        cop,
        core,
        &[atoms_r, fn_atoms],
        span,
    ))
}

pub(super) fn check_extrema_by(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    mname: &'static str,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    let (shape, key_kind) = extract_search_coll_shape(&mut env.arena, pure_r)?;
    require_finite(env, interner, mname, pure_r, span);
    let (non_empty, _) = coll_non_empty_and_singleton(&env.arena, pure_r, shape);
    if !expect_arity(env, mname, 1, rest.len(), span) {
        return Some(env.arena.union([shape.val, env.empty_ty]));
    }
    let (two_arg, fn_atoms, ret_ty) = check_remap_callback(
        env,
        interner,
        CallbackInput {
            op_name: mname,
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    let ret_atoms = extract_atoms(&mut env.arena, ret_ty);
    let ret_pure = without_atoms(&mut env.arena, ret_ty);
    check_key_type(env, interner, ret_pure, rest[0].span);
    let (kind, base) = match mname {
        "minBy" => (SearchKind::MinBy, shape.val),
        "maxBy" => (SearchKind::MaxBy, shape.val),
        "argMin" => (SearchKind::ArgMin, shape.permission),
        _ => (SearchKind::ArgMax, shape.permission),
    };
    let core = if non_empty {
        base
    } else {
        env.arena.union([base, env.empty_ty])
    };
    let cop = CollectionOp::CollSearch(CollSearchOp::new(kind, two_arg, key_kind, false));
    Some(finish_search_op(
        env,
        call_id,
        cop,
        core,
        &[atoms_r, fn_atoms, ret_atoms],
        span,
    ))
}

pub(super) fn check_top_bottom_k(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    mname: &'static str,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    let (shape, key_kind) = extract_search_coll_shape(&mut env.arena, pure_r)?;
    require_finite(env, interner, mname, pure_r, span);
    if rest.is_empty() || rest.len() > 2 {
        let _ = expect_arity(env, mname, 2, rest.len(), span);
        return Some(env.arena.array(shape.val));
    }
    let (mut atoms, k_pure) = split_arg(env, rest[0].ty);
    require_int(env, interner, mname, k_pure, rest[0].span);
    let (two_arg, has_by) = if rest.len() == 2 {
        let (two, fn_atoms, ret_ty) = check_remap_callback(
            env,
            interner,
            CallbackInput {
                op_name: mname,
                fn_ty: rest[1].ty,
                unary_in: shape.val,
                binary_in: (shape.permission, shape.val),
                span: rest[1].span,
            },
        );
        let ret_atoms = extract_atoms(&mut env.arena, ret_ty);
        let ret_pure = without_atoms(&mut env.arena, ret_ty);
        check_key_type(env, interner, ret_pure, rest[1].span);
        if fn_atoms != env.arena.never {
            atoms.push(fn_atoms);
        }
        if ret_atoms != env.arena.never {
            atoms.push(ret_atoms);
        }
        (two, true)
    } else {
        let val_pure = without_atoms(&mut env.arena, shape.val);
        check_key_type(env, interner, val_pure, span);
        (false, false)
    };
    if atoms_r != env.arena.never {
        atoms.push(atoms_r);
    }
    let kind = if mname == "topK" {
        SearchKind::TopK
    } else {
        SearchKind::BottomK
    };
    let cop = CollectionOp::CollSearch(CollSearchOp::new(kind, two_arg, key_kind, has_by));
    let core = env.arena.array(shape.val);
    Some(finish_search_op(env, call_id, cop, core, &atoms, span))
}

pub(super) fn check_foldr_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    let (shape, key_kind) = extract_search_coll_shape(&mut env.arena, pure_r)?;
    require_finite(env, interner, "foldr", pure_r, span);
    if !expect_arity(env, "foldr", 2, rest.len(), span) {
        return Some(env.arena.any);
    }
    let init_ty = rest[0].ty;
    let (mut atoms, fn_pure) = split_arg(env, rest[1].ty);
    let ret_ty = match extract_fn_sig(&env.arena, fn_pure) {
        Some((params, ret)) if params.len() == 2 => {
            if !is_subtype(&env.arena, shape.val, params[0]).unwrap_or(false) {
                env.push_diag(invalid_op_diag(
                    &env.arena,
                    interner,
                    rest[1].span,
                    "foldr",
                    &[shape.val, params[0]],
                    "`foldr` element parameter does not match collection elements",
                ));
            }
            if !is_subtype(&env.arena, init_ty, params[1]).unwrap_or(false) {
                env.push_diag(invalid_op_diag(
                    &env.arena,
                    interner,
                    rest[0].span,
                    "foldr",
                    &[init_ty, params[1]],
                    "`foldr` initial value does not match accumulator parameter type",
                ));
            }
            check_acc_ret_subtype(env, interner, "foldr", rest[1].span, ret, params[1]);
            env.arena.union([init_ty, ret])
        }
        _ => {
            env.push_diag(invalid_op_diag(
                &env.arena,
                interner,
                rest[1].span,
                "foldr",
                &[rest[1].ty],
                "`foldr` expects a 2-argument `(elem, acc) -> next` step function",
            ));
            init_ty
        }
    };
    if atoms_r != env.arena.never {
        atoms.push(atoms_r);
    }
    let cop =
        CollectionOp::CollSearch(CollSearchOp::new(SearchKind::Foldr, false, key_kind, false));
    Some(finish_search_op(env, call_id, cop, ret_ty, &atoms, span))
}

pub(super) fn check_reduce_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    let (shape, key_kind) = extract_search_coll_shape(&mut env.arena, pure_r)?;
    require_finite(env, interner, "reduce", pure_r, span);
    let (non_empty, _) = coll_non_empty_and_singleton(&env.arena, pure_r, shape);
    if rest.is_empty() || rest.len() > 2 {
        let _ = expect_arity(env, "reduce", 2, rest.len(), span);
        return Some(env.arena.any);
    }
    let (mut atoms, fn_pure) = split_arg(env, rest[0].ty);
    let (kind, core) = if rest.len() == 2 {
        (
            SearchKind::Reduce2,
            check_reduce2_sig(env, interner, shape.val, fn_pure, &rest[0], &rest[1]),
        )
    } else {
        (
            SearchKind::Reduce1,
            check_reduce1_sig(env, interner, shape.val, non_empty, fn_pure, &rest[0]),
        )
    };
    if atoms_r != env.arena.never {
        atoms.push(atoms_r);
    }
    let cop = CollectionOp::CollSearch(CollSearchOp::new(kind, false, key_kind, false));
    Some(finish_search_op(env, call_id, cop, core, &atoms, span))
}

fn check_reduce2_sig(
    env: &mut TypeEnv,
    interner: &Interner,
    val_ty: TypeId,
    fn_pure: TypeId,
    op_arg: &ResolvedCallArg,
    init_arg: &ResolvedCallArg,
) -> TypeId {
    let init_ty = init_arg.ty;
    match extract_fn_sig(&env.arena, fn_pure) {
        Some((params, ret)) if params.len() == 2 => {
            if !is_subtype(&env.arena, init_ty, params[0]).unwrap_or(false) {
                env.push_diag(invalid_op_diag(
                    &env.arena,
                    interner,
                    init_arg.span,
                    "reduce",
                    &[init_ty, params[0]],
                    "`reduce` initial value does not match accumulator parameter type",
                ));
            }
            if !is_subtype(&env.arena, val_ty, params[1]).unwrap_or(false) {
                env.push_diag(invalid_op_diag(
                    &env.arena,
                    interner,
                    op_arg.span,
                    "reduce",
                    &[val_ty, params[1]],
                    "`reduce` element parameter does not match collection elements",
                ));
            }
            check_acc_ret_subtype(env, interner, "reduce", op_arg.span, ret, params[0]);
            env.arena.union([init_ty, ret])
        }
        _ => {
            env.push_diag(invalid_op_diag(
                &env.arena,
                interner,
                op_arg.span,
                "reduce",
                &[op_arg.ty],
                "`reduce` expects a 2-argument `(acc, elem) -> next` combiner",
            ));
            init_ty
        }
    }
}

fn check_reduce1_sig(
    env: &mut TypeEnv,
    interner: &Interner,
    val_ty: TypeId,
    non_empty: bool,
    fn_pure: TypeId,
    op_arg: &ResolvedCallArg,
) -> TypeId {
    let base = match extract_fn_sig(&env.arena, fn_pure) {
        Some((params, ret)) if params.len() == 2 => {
            if !is_subtype(&env.arena, val_ty, params[0]).unwrap_or(false)
                || !is_subtype(&env.arena, val_ty, params[1]).unwrap_or(false)
            {
                env.push_diag(invalid_op_diag(
                    &env.arena,
                    interner,
                    op_arg.span,
                    "reduce",
                    &[val_ty, params[0]],
                    "`reduce` combiner parameters must accept collection elements",
                ));
            }
            check_acc_ret_subtype(env, interner, "reduce", op_arg.span, ret, params[0]);
            env.arena.union([val_ty, ret])
        }
        _ => {
            env.push_diag(invalid_op_diag(
                &env.arena,
                interner,
                op_arg.span,
                "reduce",
                &[op_arg.ty],
                "`reduce` expects a 2-argument `(acc, elem) -> next` combiner",
            ));
            val_ty
        }
    };
    if non_empty {
        base
    } else {
        env.arena.union([base, env.empty_ty])
    }
}

fn finish_search_op(
    env: &mut TypeEnv,
    call_id: ExprId,
    cop: CollectionOp,
    core: TypeId,
    raw_atoms: &[TypeId],
    span: Span,
) -> TypeId {
    env.coll_ops.insert(call_id, cop);
    env.resolved_builtin_spans.insert(span);
    let atoms: Vec<TypeId> = raw_atoms
        .iter()
        .copied()
        .filter(|&a| a != env.arena.never)
        .collect();
    let bubbled = merge_operand_atoms(&mut env.arena, env.errs_sym, &atoms);
    wrap_atoms(&mut env.arena, core, bubbled)
}

fn extract_fn_sig(arena: &TypeArena, ty: TypeId) -> Option<(Vec<TypeId>, TypeId)> {
    match arena.get(peel_mu_head(arena, ty))? {
        TypeNode::Fn { params, ret } => Some((params.to_vec(), *ret)),
        _ => None,
    }
}

fn check_acc_ret_subtype(
    env: &mut TypeEnv,
    interner: &Interner,
    op: &'static str,
    span: Span,
    ret: TypeId,
    acc_param: TypeId,
) {
    if ret != env.arena.never && !is_subtype(&env.arena, ret, acc_param).unwrap_or(false) {
        env.push_diag(invalid_op_diag(
            &env.arena,
            interner,
            span,
            op,
            &[ret, acc_param],
            "step function return type does not match accumulator parameter type",
        ));
    }
}
