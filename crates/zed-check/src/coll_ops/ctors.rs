//! Collection constructor type-checking (`Map`, `Set`, `Bytes`, `Seq`) factored
//! from [`super`] to keep every module well under 500 LOC.

use zed_domains::Interval;
use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{TypeId, extract_atoms, is_subtype, project_tuple_elem, without_atoms};

use super::{CollectionOp, check_key_type, emit_invalid_op, with_atoms};
use crate::atom_bubble::merge_operand_atoms;
use crate::calls::ResolvedCallArg;
use crate::diag::{E_TYPE_MISMATCH, MismatchDiag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;

/// Checks a built-in collection constructor call `Map(...)`, `Set(...)`, `Bytes(...)`, or `Seq(...)`.
#[expect(
    clippy::too_many_arguments,
    reason = "collection constructor check threads env, AST, interner, call metadata, and args"
)]
pub(crate) fn check_coll_ctor(
    env: &mut TypeEnv,
    ast: &zed_syntax::ast::AstArena,
    interner: &Interner,
    call_id: ExprId,
    callee_span: Span,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    env.resolved_builtin_spans.insert(callee_span);
    env.resolved_builtin_spans.insert(span);
    match name {
        "Map" => check_map_ctor(env, ast, interner, call_id, args),
        "Set" => check_set_ctor(env, interner, call_id, args),
        "Bytes" => check_bytes_ctor(env, interner, call_id, args),
        "Seq" => check_seq_ctor(env, call_id, args),
        "IntervalSet" => crate::interval_set::check_interval_set_ctor(env, interner, call_id, args),
        _ => env.arena.never,
    }
}

fn check_seq_ctor(env: &mut TypeEnv, call_id: ExprId, args: &[ResolvedCallArg]) -> TypeId {
    let elem_ty = env.arena.union(args.iter().map(|a| a.ty));
    env.coll_ops.insert(call_id, CollectionOp::SeqMake);
    if args.len() <= 1 {
        env.orders
            .set_expr_fact(call_id, crate::order::SeqOrderFact::Trivial);
    }
    env.arena.array_exact_len(elem_ty, args.len())
}

fn check_map_ctor(
    env: &mut TypeEnv,
    ast: &zed_syntax::ast::AstArena,
    interner: &Interner,
    call_id: ExprId,
    args: &[ResolvedCallArg],
) -> TypeId {
    let pair_any = env.arena.tuple([env.arena.any, env.arena.any]);
    let mut keys = Vec::with_capacity(args.len());
    let mut vals = Vec::with_capacity(args.len());
    let mut atoms = Vec::new();
    for arg in args {
        let a = extract_atoms(&mut env.arena, arg.ty);
        if a != env.arena.never {
            atoms.push(a);
        }
        let pure = without_atoms(&mut env.arena, arg.ty);
        if pure == env.arena.never {
            continue;
        }
        if is_subtype(&env.arena, pure, pair_any).unwrap_or(false) {
            let k = project_tuple_elem(&mut env.arena, pure, 2, 0);
            let v = project_tuple_elem(&mut env.arena, pure, 2, 1);
            check_key_type(env, interner, k, arg.span);
            keys.push(k);
            vals.push(v);
        } else {
            emit_invalid_op(
                env,
                interner,
                arg.span,
                "Map",
                &[pure],
                "`Map(...)` entries must be `(key, value)` 2-tuples",
            );
        }
    }
    env.coll_ops.insert(call_id, CollectionOp::MapMake);
    let map_ty = super::map_guarantee::synthesize_map_ctor(
        env,
        ast,
        interner,
        call_id,
        &keys,
        &vals,
        !atoms.is_empty(),
    );
    let bubbled = merge_operand_atoms(&mut env.arena, env.errs_sym, &atoms);
    with_atoms(&mut env.arena, map_ty, bubbled)
}

fn check_set_ctor(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    args: &[ResolvedCallArg],
) -> TypeId {
    let elems: Vec<TypeId> = args
        .iter()
        .map(|arg| {
            check_key_type(env, interner, arg.ty, arg.span);
            arg.ty
        })
        .collect();
    env.coll_ops.insert(call_id, CollectionOp::SetMake);
    let elem_ty = env.arena.union(elems);
    env.arena.set(elem_ty)
}

fn check_bytes_ctor(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    args: &[ResolvedCallArg],
) -> TypeId {
    let byte_ty = env.arena.int_interval(Interval::from_i64(0, 255));
    let mut atoms = Vec::new();
    for arg in args {
        let a = extract_atoms(&mut env.arena, arg.ty);
        if a != env.arena.never {
            atoms.push(a);
        }
        let pure = without_atoms(&mut env.arena, arg.ty);
        if pure != env.arena.never && !is_subtype(&env.arena, pure, byte_ty).unwrap_or(false) {
            let d = type_mismatch_diag(
                &env.arena,
                interner,
                MismatchDiag {
                    code: E_TYPE_MISMATCH,
                    span: arg.span,
                    expected: byte_ty,
                    found: pure,
                    context: "`Bytes(...)` element must be in `0..=255`",
                    expected_span: None,
                    repairs: Vec::new(),
                },
            );
            push_constrained_diag(env, interner, d);
        }
    }
    env.coll_ops.insert(call_id, CollectionOp::BytesMake);
    let bubbled = merge_operand_atoms(&mut env.arena, env.errs_sym, &atoms);
    let bytes_ty = env.arena.bytes_ty;
    with_atoms(&mut env.arena, bytes_ty, bubbled)
}
