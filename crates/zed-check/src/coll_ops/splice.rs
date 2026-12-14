//! Surface `xs.splice(delta)` checking and rank-level `[0..<n]` / `[0..=n]`
//! `#outOfBounds` domain pruning (`design/03-04 §4.5`, `R5-03/ddg-static-gen-b`, `F-12`).

use zed_domains::{Bound, IntDomain};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::{TypeArena, TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};

use super::CollectionOp;
use super::patch_splice::{EditSummary, analyze_edit_type, unpack_delta_map};
use crate::calls::ResolvedCallArg;
use crate::coll_seq::{expect_arity, split_arg};
use crate::diag::{E_TYPE_MISMATCH, MismatchDiag, invalid_op_diag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;

/// Checks `xs.splice(delta)` on rank-level arrays `[V]` (`design/03-04 §4.5`).
pub(crate) fn check_array_splice(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    elem: TypeId,
    len: Option<IntDomain>,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Vec<TypeId>, TypeId) {
    let fallback = env.arena.array(elem);
    if !expect_arity(env, "splice", 1, args.len(), span) {
        return (Vec::new(), fallback);
    }
    let (atoms, delta_ty) = split_arg(env, args[0].ty);
    let Some(shape) = unpack_delta_map(env, interner, "splice", delta_ty, true, args[0].span)
    else {
        return (atoms, fallback);
    };
    check_rank_int_keys(env, interner, "splice", shape.key_ty, args[0].span);
    let summary = analyze_edit_type(env, interner, shape.edit_ty, elem, args[0].span, "splice");

    let out_elems = collect_edit_out_vals(
        env,
        interner,
        elem,
        &summary,
        shape.ranked || shape.array_edits,
        args[0].span,
    );
    let next_elem = env.arena.union(out_elems);
    let arr_ty = env.arena.array(next_elem);
    let allow_tail_gap = summary.has_insert;
    let tail_gap_always_ok =
        summary.has_insert && !summary.has_set && !summary.has_delete && !summary.has_update;

    let (check_oob, res_ty) = prune_rank_oob(
        env,
        interner,
        "splice",
        shape.key_ty,
        len.as_ref(),
        (allow_tail_gap, tail_gap_always_ok),
        arr_ty,
        args[0].span,
    );
    env.coll_ops.insert(
        call_id,
        CollectionOp::ArraySplice {
            ranked: shape.ranked,
            array_edits: shape.array_edits,
            check_oob,
        },
    );
    (atoms, res_ty)
}

pub(super) fn check_rank_int_keys(
    env: &mut TypeEnv,
    interner: &Interner,
    op_name: &str,
    key_ty: TypeId,
    span: Span,
) {
    if key_ty == env.arena.never {
        return;
    }
    if !is_subtype(&env.arena, key_ty, env.arena.int_ty).unwrap_or(false) {
        let d = type_mismatch_diag(
            &env.arena,
            interner,
            MismatchDiag {
                code: E_TYPE_MISMATCH,
                span,
                expected: env.arena.int_ty,
                found: key_ty,
                context: if op_name == "splice" {
                    "array `splice` delta keys must be `int` positions"
                } else {
                    "array `patch` delta keys must be `int` positions"
                },
                expected_span: None,
                repairs: Vec::new(),
            },
        );
        push_constrained_diag(env, interner, d);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "rank OOB pruner inspects key domain, array len, insert-only mode, result type, and span"
)]
pub(super) fn prune_rank_oob(
    env: &mut TypeEnv,
    interner: &Interner,
    op_name: &str,
    key_ty: TypeId,
    len: Option<&IntDomain>,
    tail_gap: (bool, bool),
    arr_ty: TypeId,
    span: Span,
) -> (bool, TypeId) {
    let (allow_tail_gap, tail_gap_always_ok) = tail_gap;
    if key_ty == env.arena.never {
        return (false, arr_ty);
    }
    let Some((k_lo, k_hi)) = extract_int_bounds(&env.arena, key_ty) else {
        return (true, env.arena.union([arr_ty, env.out_of_bounds_ty]));
    };
    let zero = Int::zero();
    let guaranteed_oob = match (&k_lo, &k_hi, len.map(IntDomain::interval)) {
        (_, Some(kh), _) if *kh < zero => true,
        (Some(kl), _, Some(len_iv)) => match len_iv.hi() {
            Some(Bound::Finite(n_hi)) => {
                if allow_tail_gap {
                    *kl > *n_hi
                } else {
                    *kl >= *n_hi
                }
            }
            _ => false,
        },
        _ => false,
    };
    if guaranteed_oob {
        let d = invalid_op_diag(
            &env.arena,
            interner,
            span,
            op_name,
            &[arr_ty, key_ty],
            "delta index is statically proved out of bounds for this array",
        );
        push_constrained_diag(env, interner, d);
        return (true, env.out_of_bounds_ty);
    }
    let proved_in_bounds = match (k_lo, k_hi, len.map(IntDomain::interval)) {
        (Some(kl), Some(kh), Some(len_iv)) if kl >= zero => match len_iv.lo() {
            Some(Bound::Finite(n_lo)) => {
                if tail_gap_always_ok {
                    kh <= *n_lo
                } else {
                    kh < *n_lo
                }
            }
            _ => false,
        },
        _ => false,
    };
    if proved_in_bounds {
        (false, arr_ty)
    } else {
        (true, env.arena.union([arr_ty, env.out_of_bounds_ty]))
    }
}

fn extract_int_bounds(arena: &TypeArena, ty: TypeId) -> Option<(Option<Int>, Option<Int>)> {
    match arena.get(ty)? {
        TypeNode::Int(dom) => {
            let iv = dom.interval();
            let lo = match iv.lo()? {
                Bound::Finite(v) => Some(v.clone()),
                Bound::NegInf | Bound::PosInf => None,
            };
            let hi = match iv.hi()? {
                Bound::Finite(v) => Some(v.clone()),
                Bound::NegInf | Bound::PosInf => None,
            };
            Some((lo, hi))
        }
        _ => None,
    }
}

pub(super) fn collect_edit_out_vals(
    env: &mut TypeEnv,
    interner: &Interner,
    base_val: TypeId,
    summary: &EditSummary,
    sequential: bool,
    span: Span,
) -> Vec<TypeId> {
    let mut out_vals = vec![base_val];
    out_vals.extend(summary.inserted_vals.iter().copied());
    let update_in = if sequential || summary.update_fns.len() > 1 {
        let mut pool = out_vals.clone();
        for &fn_ty in &summary.update_fns {
            if let Some(TypeNode::Fn { params, ret }) = env.arena.get(fn_ty)
                && params.len() == 1
            {
                pool.push(*ret);
            }
        }
        env.arena.union(pool)
    } else {
        base_val
    };
    for &fn_ty in &summary.update_fns {
        out_vals.push(check_update_fn(env, interner, fn_ty, update_in, span));
    }
    out_vals
}

pub(super) fn check_update_fn(
    env: &mut TypeEnv,
    interner: &Interner,
    fn_ty: TypeId,
    val_ty: TypeId,
    span: Span,
) -> TypeId {
    let pure_val = without_atoms(&mut env.arena, val_ty);
    let pure_fn = without_atoms(&mut env.arena, fn_ty);
    let fn_atoms = extract_atoms(&mut env.arena, fn_ty);
    let ret = match env.arena.get(pure_fn).cloned() {
        Some(TypeNode::Fn { params, ret }) if params.len() == 1 => {
            if pure_val != env.arena.never
                && !is_subtype(&env.arena, pure_val, params[0]).unwrap_or(false)
            {
                let d = type_mismatch_diag(
                    &env.arena,
                    interner,
                    MismatchDiag {
                        code: E_TYPE_MISMATCH,
                        span,
                        expected: params[0],
                        found: pure_val,
                        context: "`#update(f)` callback parameter does not accept collection element type",
                        expected_span: None,
                        repairs: Vec::new(),
                    },
                );
                push_constrained_diag(env, interner, d);
            }
            ret
        }
        _ => {
            let expected = env.arena.func([pure_val], env.arena.any);
            let d = type_mismatch_diag(
                &env.arena,
                interner,
                MismatchDiag {
                    code: E_TYPE_MISMATCH,
                    span,
                    expected,
                    found: pure_fn,
                    context: "`#update(f)` payload must be a unary function `V -> V'`",
                    expected_span: None,
                    repairs: Vec::new(),
                },
            );
            push_constrained_diag(env, interner, d);
            env.arena.never
        }
    };
    if fn_atoms == env.arena.never {
        ret
    } else {
        env.arena.union([ret, fn_atoms])
    }
}
