//! Built-in collection methods for `Array`, `Map`/`Morphism`, and `Set`
//! (delegating `Bytes`, `Range`, and zero-arg properties to [`crate::coll_seq`]).

use zed_domains::{IntDomain, Interval};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{
    LookupOutcome, TypeId, TypeNode, classify_lookup, extract_atoms, is_subtype, without_atoms,
};

use crate::atom_bubble::merge_operand_atoms;
use crate::calls::ResolvedCallArg;
use crate::coll_ops::patch_splice::{
    check_array_patch, check_array_splice, check_fn_patch, check_map_patch,
};
use crate::coll_ops::{CollectionOp, check_key_type, map_guarantee as mg, miss_atom_ty};
use crate::coll_seq::{
    check_bytes_method, check_range_method, check_slice_args, classify_homogeneous_coll_union,
    expect_arity, require_finite, require_int, split_arg,
};
pub(crate) use crate::coll_seq::{try_check_coll_field, try_check_prelude_len};
use crate::coll_str::check_str_method;
use crate::diag::{E_TYPE_MISMATCH, MismatchDiag, invalid_op_diag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;

/// Checks built-in collection methods when no user UFCS overload matched.
///
/// `args[0]` is the receiver; remaining entries are explicit call arguments.
pub(crate) fn try_check_coll_method(
    env: &mut TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    call_id: ExprId,
    method: SymId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let (ast, interner) = (inputs.ast, inputs.interner);
    let mname = interner.resolve(method)?;
    let recv_arg = args.first()?;
    let rest = &args[1..];
    let atoms_r = extract_atoms(&mut env.arena, recv_arg.ty);
    let raw_pure = without_atoms(&mut env.arena, recv_arg.ty);
    let pure_r = crate::remap::join_morphism_union(&mut env.arena, raw_pure).unwrap_or(raw_pure);
    let (mut atoms, core) = if pure_r == env.interval_set_ty {
        crate::interval_set::check_interval_set_method(env, interner, call_id, mname, rest, span)?
    } else {
        let node = env.arena.get(pure_r)?.clone();
        match node {
            TypeNode::Array { elem, len } => {
                check_array_method(env, interner, call_id, mname, elem, len, rest, span)?
            }
            TypeNode::Morphism { .. } | TypeNode::BiMap { .. } => {
                let shape = match node {
                    TypeNode::Morphism {
                        guarantee,
                        permission,
                        val,
                        finite,
                    } => (guarantee, permission, val, finite),
                    TypeNode::BiMap { key, val, total } => {
                        (if total { key } else { env.arena.never }, key, val, true)
                    }
                    _ => unreachable!(),
                };
                check_map_method(env, inputs, call_id, mname, pure_r, shape, rest, span)?
            }
            TypeNode::Fn { params, ret } if mname == "patch" && params.len() == 1 => {
                check_fn_patch(env, interner, call_id, params[0], ret, rest, span)
            }
            TypeNode::Set(elem) => {
                check_set_method(env, interner, call_id, mname, elem, rest, span)?
            }
            TypeNode::Bytes => check_bytes_method(env, interner, call_id, mname, rest, span)?,
            TypeNode::Utf8String => {
                check_str_method(env, ast, interner, call_id, mname, rest, span)
                    .or_else(|| check_utf8_string_method(env, interner, mname, rest, span))?
            }
            TypeNode::Range { elem, .. } => {
                check_range_method(env, interner, call_id, mname, pure_r, elem, rest, span)?
            }
            TypeNode::Union(members) if matches!(mname, "len" | "count") => {
                let _ = expect_arity(env, mname, 0, rest.len(), span);
                let (cop, ty) =
                    classify_homogeneous_coll_union(env, interner, &members, mname, span)?;
                env.coll_ops.insert(call_id, cop);
                (Vec::new(), ty)
            }
            _ => return None,
        }
    };

    env.resolved_builtin_spans.insert(span);
    if atoms_r != env.arena.never {
        atoms.push(atoms_r);
    }
    let bubbled = merge_operand_atoms(&mut env.arena, env.errs_sym, &atoms);
    if bubbled == env.arena.never {
        Some(core)
    } else {
        Some(env.arena.union([core, bubbled]))
    }
}

fn check_utf8_string_method(
    env: &mut TypeEnv,
    interner: &Interner,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<(Vec<TypeId>, TypeId)> {
    match name {
        "contains" | "startsWith" | "endsWith" => {
            if !expect_arity(env, name, 1, args.len(), span) {
                return Some((Vec::new(), env.arena.bool_ty));
            }
            let (atoms, pure_arg) = split_arg(env, args[0].ty);
            if !is_subtype(&env.arena, pure_arg, env.arena.str_ty).unwrap_or(false) {
                let d = type_mismatch_diag(
                    &env.arena,
                    interner,
                    MismatchDiag {
                        code: E_TYPE_MISMATCH,
                        span: args[0].span,
                        expected: env.arena.str_ty,
                        found: pure_arg,
                        context: "string method argument type mismatch",
                        expected_span: None,
                        repairs: Vec::new(),
                    },
                );
                push_constrained_diag(env, interner, d);
            }
            Some((atoms, env.arena.bool_ty))
        }
        "isEmpty" => {
            let _ = expect_arity(env, name, 0, args.len(), span);
            Some((Vec::new(), env.arena.bool_ty))
        }
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "array method checker needs env, interner, call_id, method name, elem/len parts, args, and span"
)]
fn check_array_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    elem: TypeId,
    len: Option<IntDomain>,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<(Vec<TypeId>, TypeId)> {
    match name {
        "push" => {
            if !expect_arity(env, name, 1, args.len(), span) {
                return Some((Vec::new(), env.arena.array(elem)));
            }
            let next_elem = env.arena.union([elem, args[0].ty]);
            let one = IntDomain::singleton(Int::one());
            let res = match len {
                Some(d) => env.arena.array_len(next_elem, d.add(&one)),
                None => env.arena.array(next_elem),
            };
            env.coll_ops.insert(call_id, CollectionOp::ArrayPush);
            Some((Vec::new(), res))
        }
        "pop" => {
            let _ = expect_arity(env, name, 0, args.len(), span);
            env.coll_ops.insert(call_id, CollectionOp::ArrayPop);
            let rest_ty = env.arena.array(elem);
            let pair = env.arena.tuple([rest_ty, elem]);
            Some((Vec::new(), env.arena.union([pair, env.empty_ty])))
        }
        "set" => {
            if !expect_arity(env, name, 2, args.len(), span) {
                return Some((Vec::new(), env.arena.array(elem)));
            }
            let (atoms, idx_p) = split_arg(env, args[0].ty);
            require_int(env, interner, "set", idx_p, args[0].span);
            let next_elem = env.arena.union([elem, args[1].ty]);
            let arr_ty = match len.clone() {
                Some(d) => env.arena.array_len(next_elem, d),
                None => env.arena.array(next_elem),
            };
            let orig = match len {
                Some(d) => env.arena.array_len(elem, d),
                None => env.arena.array(elem),
            };
            let res = match classify_lookup(&mut env.arena, orig, idx_p) {
                LookupOutcome::Total(_) => arr_ty,
                _ => env.arena.union([arr_ty, env.out_of_bounds_ty]),
            };
            env.coll_ops.insert(call_id, CollectionOp::ArraySet);
            Some((atoms, res))
        }
        "slice" => {
            let atoms = check_slice_args(env, interner, args, span);
            env.coll_ops.insert(call_id, CollectionOp::ArraySlice);
            Some((atoms, env.arena.array(elem)))
        }
        "patch" => Some(check_array_patch(
            env, interner, call_id, elem, len, args, span,
        )),
        "splice" => Some(check_array_splice(
            env, interner, call_id, elem, len, args, span,
        )),
        "concat" | "rangeSummary" => Some(check_array_seq_method(
            env, interner, call_id, name, elem, args, span,
        )),
        "len" | "count" => {
            let _ = expect_arity(env, name, 0, args.len(), span);
            env.coll_ops.insert(call_id, CollectionOp::ArrayLen);
            let ty = match len {
                Some(d) => env.arena.int_domain(d),
                None => env.arena.int_interval(Interval::at_least(Int::zero())),
            };
            Some((Vec::new(), ty))
        }
        _ => None,
    }
}

fn check_array_seq_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    elem: TypeId,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Vec<TypeId>, TypeId) {
    if name == "concat" {
        if !expect_arity(env, name, 1, args.len(), span) {
            return (Vec::new(), env.arena.array(elem));
        }
        let (atoms, rhs_p) = split_arg(env, args[0].ty);
        let rhs_elem = match env.arena.get(rhs_p) {
            Some(TypeNode::Array { elem: e, .. }) => *e,
            _ => {
                let d = invalid_op_diag(
                    &env.arena,
                    interner,
                    args[0].span,
                    "concat",
                    &[rhs_p],
                    "`concat` expects a sequence/array argument",
                );
                env.push_diag(d);
                env.arena.never
            }
        };
        env.coll_ops.insert(call_id, CollectionOp::SeqConcat);
        let elem_u = env.arena.union([elem, rhs_elem]);
        return (atoms, env.arena.array(elem_u));
    }
    check_range_summary_method(env, interner, call_id, name, elem, args, span)
}

fn check_range_summary_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    elem: TypeId,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Vec<TypeId>, TypeId) {
    let (mut atoms, pure_elem) = split_arg(env, elem);
    // Each summarized element is an independent runtime fold operand, so `>= 2`
    // elements may fail simultaneously and flatten `#errs` sets (`design/03-02 §2.6`).
    if let Some(&elem_atoms) = atoms.first() {
        atoms.push(elem_atoms);
    }
    if args.len() == 1 {
        let (a0, p0) = split_arg(env, args[0].ty);
        atoms.extend(a0);
        if let Some(TypeNode::Range { elem: re, .. }) = env.arena.get(p0).cloned() {
            require_int(env, interner, "rangeSummary", re, args[0].span);
        } else if p0 != env.arena.never {
            let d = invalid_op_diag(
                &env.arena,
                interner,
                args[0].span,
                "rangeSummary",
                &[p0],
                "1-arg `rangeSummary` expects an integer range",
            );
            env.push_diag(d);
        }
    } else if args.len() == 2 {
        let (a0, p0) = split_arg(env, args[0].ty);
        let (a1, p1) = split_arg(env, args[1].ty);
        atoms.extend(a0);
        atoms.extend(a1);
        require_int(env, interner, "rangeSummary", p0, args[0].span);
        require_int(env, interner, "rangeSummary", p1, args[1].span);
    } else {
        let _ = expect_arity(env, name, 2, args.len(), span);
    }
    env.coll_ops.insert(call_id, CollectionOp::SeqRangeSummary);
    let res_ty = if is_subtype(&env.arena, pure_elem, env.arena.int_ty).unwrap_or(false) {
        env.arena.int_ty
    } else if is_subtype(&env.arena, pure_elem, env.arena.f64_ty).unwrap_or(false) {
        env.arena.f64_ty
    } else if is_subtype(&env.arena, pure_elem, env.arena.rat_ty).unwrap_or(false) {
        env.arena.rat_ty
    } else {
        let expected = env
            .arena
            .union([env.arena.int_ty, env.arena.f64_ty, env.arena.rat_ty]);
        let d = type_mismatch_diag(
            &env.arena,
            interner,
            MismatchDiag {
                code: E_TYPE_MISMATCH,
                span,
                expected,
                found: pure_elem,
                context: "`rangeSummary` requires numeric sequence elements (`int`, `f64`, or `rat`)",
                expected_span: None,
                repairs: Vec::new(),
            },
        );
        push_constrained_diag(env, interner, d);
        env.arena.never
    };
    (atoms, res_ty)
}

#[expect(
    clippy::too_many_arguments,
    reason = "map method checker inspects morphism bounds, receiver type, args, and span"
)]
fn check_map_method(
    env: &mut TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    call_id: ExprId,
    name: &str,
    recv_ty: TypeId,
    parts: (TypeId, TypeId, TypeId, bool),
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<(Vec<TypeId>, TypeId)> {
    let (g, p, v, _f) = parts;
    let interner = inputs.interner;
    match name {
        "patch" => Some(check_map_patch(
            env,
            interner,
            call_id,
            recv_ty,
            (g, p, v),
            args,
            span,
        )),
        "get" => Some(check_map_get(env, inputs, call_id, recv_ty, v, args, span)),
        "set" => {
            if !expect_arity(env, name, 2, args.len(), span) {
                return Some((Vec::new(), recv_ty));
            }
            check_key_type(env, interner, args[0].ty, args[0].span);
            env.coll_ops.insert(call_id, CollectionOp::MapSet);
            let res =
                mg::apply_map_set_guarantee(env, inputs, call_id, parts, args[0].ty, args[1].ty);
            Some((Vec::new(), res))
        }
        "remove" => {
            if !expect_arity(env, name, 1, args.len(), span) {
                return Some((Vec::new(), recv_ty));
            }
            env.coll_ops.insert(call_id, CollectionOp::MapRemove);
            let res = mg::apply_map_remove_guarantee(env, inputs, call_id, parts, args[0].ty);
            Some((Vec::new(), res))
        }
        "contains" => {
            let _ = expect_arity(env, name, 1, args.len(), span);
            env.coll_ops.insert(call_id, CollectionOp::MapContains);
            Some((Vec::new(), env.arena.bool_ty))
        }
        "len" | "count" | "keys" | "values" => {
            let _ = expect_arity(env, name, 0, args.len(), span);
            require_finite(env, interner, name, recv_ty, span);
            let (cop, ty) = match name {
                "keys" => (CollectionOp::MapKeys, env.arena.array(p)),
                "values" => (CollectionOp::MapValues, env.arena.array(v)),
                _ => (
                    CollectionOp::MapLen,
                    env.arena.int_interval(Interval::at_least(Int::zero())),
                ),
            };
            env.coll_ops.insert(call_id, cop);
            Some((Vec::new(), ty))
        }
        _ => None,
    }
}

fn check_map_get(
    env: &mut TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    call_id: ExprId,
    recv_ty: TypeId,
    val: TypeId,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Vec<TypeId>, TypeId) {
    if !expect_arity(env, "get", 1, args.len(), span) {
        return (Vec::new(), env.arena.union([val, env.not_found_ty]));
    }
    let outcome = mg::lookup_map_get(env, inputs, call_id, recv_ty, args[0].ty);
    let res = match outcome {
        LookupOutcome::Total(val_ty) => val_ty,
        LookupOutcome::Fallible { val, miss } => {
            let m = miss_atom_ty(env, miss);
            env.arena.union([val, m])
        }
        LookupOutcome::AlwaysMiss => env.not_found_ty,
        LookupOutcome::InvalidReceiver => env.arena.never,
    };
    env.coll_ops.insert(call_id, CollectionOp::MapGet);
    (Vec::new(), res)
}

fn check_set_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    elem: TypeId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<(Vec<TypeId>, TypeId)> {
    match name {
        "insert" => {
            if !expect_arity(env, name, 1, args.len(), span) {
                return Some((Vec::new(), env.arena.set(elem)));
            }
            check_key_type(env, interner, args[0].ty, args[0].span);
            let next = env.arena.union([elem, args[0].ty]);
            env.coll_ops.insert(call_id, CollectionOp::SetInsert);
            Some((Vec::new(), env.arena.set(next)))
        }
        "remove" => {
            let _ = expect_arity(env, name, 1, args.len(), span);
            env.coll_ops.insert(call_id, CollectionOp::SetRemove);
            Some((Vec::new(), env.arena.set(elem)))
        }
        "contains" => {
            let _ = expect_arity(env, name, 1, args.len(), span);
            env.coll_ops.insert(call_id, CollectionOp::SetContains);
            Some((Vec::new(), env.arena.bool_ty))
        }
        "union" | "inter" | "diff" => {
            if !expect_arity(env, name, 1, args.len(), span) {
                return Some((Vec::new(), env.arena.set(elem)));
            }
            let (atoms, other_p) = split_arg(env, args[0].ty);
            let other_elem = match env.arena.get(other_p) {
                Some(TypeNode::Set(e)) => *e,
                _ => {
                    let d = invalid_op_diag(
                        &env.arena,
                        interner,
                        args[0].span,
                        name,
                        &[other_p],
                        "set algebra methods require a `Set(...)` argument",
                    );
                    env.push_diag(d);
                    env.arena.never
                }
            };
            let (cop, res_elem) = match name {
                "union" => (CollectionOp::SetUnion, env.arena.union([elem, other_elem])),
                "inter" => (CollectionOp::SetInter, env.arena.inter([elem, other_elem])),
                _ => (CollectionOp::SetDiff, elem),
            };
            env.coll_ops.insert(call_id, cop);
            Some((atoms, env.arena.set(res_elem)))
        }
        "len" | "count" => {
            let _ = expect_arity(env, name, 0, args.len(), span);
            env.coll_ops.insert(call_id, CollectionOp::SetLen);
            Some((
                Vec::new(),
                env.arena.int_interval(Interval::at_least(Int::zero())),
            ))
        }
        _ => None,
    }
}
