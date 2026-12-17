//! Static typing for Wave Q3 order-sensitive prefix/suffix (`takeWhile`,
//! `dropWhile`, `span`, `splitWhen`, `splitBy`), `O(n+m)` subsequence search
//! (`startsWith`, `endsWith`, `containsSubseq`, `indexOfSubseq`), `OrderTable`-
//! folded `isSorted`/`isSortedBy`, `windows`/`chunks`/`chunksExact`/`pairs`,
//! `distinct`/`distinctBy`, `dedup`/`dedupBy`, and `frequencies`/`countsBy`
//! (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_types::{TypeId, TypeNode, without_atoms};
use zed_zir::coll_part_win_mode as m;

use crate::calls::ResolvedCallArg;
use crate::coll_part_win::{
    CollPartWinPlan, check_bool_pred, extract_cpw_shape, propagate_subseq_order, rebuild_coll_type,
};
use crate::coll_part_win_dedup::{
    check_counts, check_dedup, check_distinct, check_pairs, check_windows_chunks,
};
use crate::coll_seq::{expect_arity, require_finite, split_arg};
use crate::diag::invalid_op_diag;
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::order::check_slice::resolve_receiver_order;
use crate::order::field_alg::array_len_bounds;
use crate::order::key_extract::extract_first_arg_key;
use crate::order::lattice::{OrderDir, OrderKeyId, SeqOrderFact};
use crate::remap::{CallbackInput, check_remap_callback, extract_call_arg_exprs, wrap_atoms};

pub(crate) fn cpw_seq_method_static(mname: &str) -> Option<&'static str> {
    Some(match mname {
        "takeWhile" => "takeWhile",
        "dropWhile" => "dropWhile",
        "span" => "span",
        "splitWhen" => "splitWhen",
        "splitBy" => "splitBy",
        "startsWith" => "startsWith",
        "endsWith" => "endsWith",
        "containsSubseq" => "containsSubseq",
        "indexOfSubseq" => "indexOfSubseq",
        "isSorted" => "isSorted",
        "isSortedBy" => "isSortedBy",
        "windows" => "windows",
        "chunks" => "chunks",
        "chunksExact" => "chunksExact",
        "pairs" => "pairs",
        "distinct" => "distinct",
        "distinctBy" => "distinctBy",
        "dedup" => "dedup",
        "dedupBy" => "dedupBy",
        "frequencies" => "frequencies",
        "countsBy" => "countsBy",
        _ => return None,
    })
}

pub(crate) fn recv_expr_of(ast: &AstArena, id: ExprId) -> Option<ExprId> {
    match ast.expr(id) {
        Some(
            Expr::MethodCall { receiver, .. }
            | Expr::MutMethodCall { receiver, .. }
            | Expr::Field { receiver, .. }
            | Expr::SafeField { receiver, .. },
        ) => Some(*receiver),
        _ => None,
    }
}

pub(crate) fn check_cpw_seq_field(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    fname: &'static str,
    recv_ty: TypeId,
    span: Span,
) -> Option<TypeId> {
    let atoms_r = zed_types::extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    let out = check_cpw_seq_method(env, inputs, id, fname, pure_r, &[], span)?;
    env.resolved_builtin_spans.insert(span);
    Some(wrap_atoms(env, out, atoms_r))
}

pub(crate) fn check_cpw_seq_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    mname: &'static str,
    pure_r: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    if matches!(
        mname,
        "startsWith" | "endsWith" | "containsSubseq" | "indexOfSubseq"
    ) {
        return check_subseq_method(env, inputs, call_id, mname, pure_r, rest, span);
    }
    let shape = extract_cpw_shape(&mut env.arena, pure_r)?;
    let is_bytes = matches!(env.arena.get(pure_r), Some(TypeNode::Bytes));
    let recv_expr = recv_expr_of(inputs.ast, call_id);
    let out = match mname {
        "takeWhile" | "dropWhile" | "span" => check_while_span(
            env, inputs, call_id, mname, pure_r, shape, is_bytes, rest, recv_expr, span,
        ),
        "splitWhen" => check_split_when(env, inputs, call_id, pure_r, shape, is_bytes, rest, span),
        "splitBy" => check_split_by(env, inputs, call_id, pure_r, shape, is_bytes, rest, span),
        "isSorted" | "isSortedBy" => check_is_sorted(
            env, inputs, call_id, mname, pure_r, shape, rest, recv_expr, span,
        ),
        "windows" | "chunks" | "chunksExact" => check_windows_chunks(
            env, inputs, call_id, mname, pure_r, shape, is_bytes, rest, span,
        ),
        "pairs" => check_pairs(env, inputs, call_id, pure_r, shape, rest, span),
        "distinct" | "distinctBy" => check_distinct(
            env, inputs, call_id, mname, pure_r, shape, is_bytes, rest, recv_expr, span,
        ),
        "dedup" | "dedupBy" => check_dedup(
            env, inputs, call_id, mname, pure_r, shape, is_bytes, rest, recv_expr, span,
        ),
        "frequencies" | "countsBy" => {
            check_counts(env, inputs, call_id, mname, pure_r, shape, rest, span)
        }
        _ => return None,
    };
    Some(out)
}

#[expect(
    clippy::too_many_arguments,
    reason = "while/span supports finite collections and lazy open ranges"
)]
fn check_while_span(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    mname: &'static str,
    pure_r: TypeId,
    shape: crate::remap::CollShape,
    is_bytes: bool,
    rest: &[ResolvedCallArg],
    recv_expr: Option<ExprId>,
    span: Span,
) -> TypeId {
    if !expect_arity(env, mname, 1, rest.len(), span) {
        return env.arena.array(shape.val);
    }
    let (two_arg, fn_atoms, pred_ret) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: mname,
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    let (pred_atoms, pure_pred) = split_arg(env, pred_ret);
    check_bool_pred(env, inputs, mname, pure_pred, rest[0].span);
    let is_open_range = matches!(
        env.arena.get(pure_r),
        Some(TypeNode::Range { finite: false, .. })
    );
    let part_ty = if is_bytes {
        env.arena.bytes_ty
    } else if is_open_range {
        env.arena.array(shape.val)
    } else {
        rebuild_coll_type(&mut env.arena, shape, false, shape.val)
    };
    let out_ty = if mname == "span" {
        let rest_ty = if is_open_range { pure_r } else { part_ty };
        env.arena.tuple([part_ty, rest_ty])
    } else if mname == "dropWhile" && is_open_range {
        pure_r
    } else {
        part_ty
    };
    let mode = match (mname, two_arg) {
        ("takeWhile", false) => m::TAKE_WHILE_1,
        ("takeWhile", true) => m::TAKE_WHILE_2,
        ("dropWhile", false) => m::DROP_WHILE_1,
        ("dropWhile", true) => m::DROP_WHILE_2,
        (_, false) => m::SPAN_1,
        (_, true) => m::SPAN_2,
    };
    propagate_subseq_order(env, recv_expr, call_id, pure_r);
    env.orders.record_coll_part_win(
        call_id,
        CollPartWinPlan {
            mode,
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

#[expect(
    clippy::too_many_arguments,
    reason = "splitWhen needs receiver shape, bytes flag, and callback"
)]
fn check_split_when(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    pure_r: TypeId,
    shape: crate::remap::CollShape,
    is_bytes: bool,
    rest: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    require_finite(env, inputs.interner, "splitWhen", pure_r, span);
    let elem_chunk = if is_bytes {
        env.arena.bytes_ty
    } else {
        env.arena.array(shape.val)
    };
    if !expect_arity(env, "splitWhen", 1, rest.len(), span) {
        return env.arena.array(elem_chunk);
    }
    let (two_arg, fn_atoms, pred_ret) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "splitWhen",
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    let (pred_atoms, pure_pred) = split_arg(env, pred_ret);
    check_bool_pred(env, inputs, "splitWhen", pure_pred, rest[0].span);
    env.orders.record_coll_part_win(
        call_id,
        CollPartWinPlan {
            mode: if two_arg {
                m::SPLIT_WHEN_2
            } else {
                m::SPLIT_WHEN_1
            },
            arg_count: 2,
            const_bool: None,
            skip_atom: None,
            partition_map_tags: Vec::new(),
        },
    );
    let pa = env.arena.union(pred_atoms);
    let all_atoms = env.arena.union([fn_atoms, pa]);
    let arr_ty = env.arena.array(elem_chunk);
    wrap_atoms(env, arr_ty, all_atoms)
}

#[expect(
    clippy::too_many_arguments,
    reason = "splitBy dispatches element vs subsequence separator"
)]
fn check_split_by(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    pure_r: TypeId,
    shape: crate::remap::CollShape,
    is_bytes: bool,
    rest: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    require_finite(env, inputs.interner, "splitBy", pure_r, span);
    let elem_chunk = if is_bytes {
        env.arena.bytes_ty
    } else {
        env.arena.array(shape.val)
    };
    if !expect_arity(env, "splitBy", 1, rest.len(), span) {
        return env.arena.array(elem_chunk);
    }
    let (sep_atoms, pure_sep) = split_arg(env, rest[0].ty);
    let is_subseq_sep = extract_cpw_shape(&mut env.arena, pure_sep).is_some()
        && extract_cpw_shape(&mut env.arena, shape.val).is_none();
    let mode = if is_subseq_sep {
        m::SPLIT_BY_SUBSEQ
    } else {
        m::SPLIT_BY_ELEM
    };
    env.orders.record_coll_part_win(
        call_id,
        CollPartWinPlan {
            mode,
            arg_count: 2,
            const_bool: None,
            skip_atom: None,
            partition_map_tags: Vec::new(),
        },
    );
    let arr_ty = env.arena.array(elem_chunk);
    let sa = env.arena.union(sep_atoms);
    wrap_atoms(env, arr_ty, sa)
}

fn check_subseq_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    mname: &'static str,
    pure_r: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let is_str = matches!(env.arena.get(pure_r), Some(TypeNode::Utf8String));
    let is_bytes = matches!(env.arena.get(pure_r), Some(TypeNode::Bytes));
    if !is_str && !is_bytes && extract_cpw_shape(&mut env.arena, pure_r).is_none() {
        return None;
    }
    require_finite(env, inputs.interner, mname, pure_r, span);
    if !expect_arity(env, mname, 1, rest.len(), span) {
        return Some(env.arena.bool_ty);
    }
    let (sub_atoms, pure_sub) = split_arg(env, rest[0].ty);
    let sub_ok = pure_sub == env.arena.never
        || if is_str {
            zed_types::is_subtype(&env.arena, pure_sub, env.arena.str_ty).unwrap_or(false)
        } else if is_bytes {
            zed_types::is_subtype(&env.arena, pure_sub, env.arena.bytes_ty).unwrap_or(false)
        } else {
            matches!(env.arena.get(pure_sub), Some(TypeNode::Array { .. }))
        };
    if !sub_ok {
        let d = invalid_op_diag(
            &env.arena,
            inputs.interner,
            rest[0].span,
            mname,
            &[pure_sub],
            "subsequence needle must match the receiver sequence carrier",
        );
        push_constrained_diag(env, inputs.interner, d);
    }
    let mode = match mname {
        "startsWith" => m::STARTS_WITH,
        "endsWith" => m::ENDS_WITH,
        "containsSubseq" => m::CONTAINS_SUBSEQ,
        _ => m::INDEX_OF_SUBSEQ,
    };
    env.orders.record_coll_part_win(
        call_id,
        CollPartWinPlan {
            mode,
            arg_count: 2,
            const_bool: None,
            skip_atom: None,
            partition_map_tags: Vec::new(),
        },
    );
    let out_ty = if mname == "indexOfSubseq" {
        let idx_dom = match array_len_bounds(&env.arena, pure_r) {
            Some((_, hi)) if hi > Int::zero() => IntDomain::reduce(
                Interval::closed(
                    Bound::Finite(Int::zero()),
                    Bound::Finite(hi.sub(&Int::one())),
                ),
                Congruence::top(),
                None,
            )
            .unwrap_or_else(IntDomain::top),
            _ => IntDomain::reduce(Interval::at_least(Int::zero()), Congruence::top(), None)
                .unwrap_or_else(IntDomain::top),
        };
        let idx_ty = env.arena.int_domain(idx_dom);
        let none_ty = env
            .arena
            .atom(inputs.interner.get("none").unwrap_or(zed_intern::SymId(0)));
        env.arena.union([idx_ty, none_ty])
    } else {
        env.arena.bool_ty
    };
    let sa = env.arena.union(sub_atoms);
    Some(wrap_atoms(env, out_ty, sa))
}

#[expect(
    clippy::too_many_arguments,
    reason = "isSorted checks OrderTable for O(1) compile-time folding"
)]
fn check_is_sorted(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    mname: &'static str,
    pure_r: TypeId,
    shape: crate::remap::CollShape,
    rest: &[ResolvedCallArg],
    recv_expr: Option<ExprId>,
    span: Span,
) -> TypeId {
    require_finite(env, inputs.interner, mname, pure_r, span);
    let input_order = resolve_receiver_order(env, recv_expr, pure_r, false);
    if mname == "isSorted" {
        let _ = expect_arity(env, "isSorted", 0, rest.len(), span);
        let proved_asc = matches!(env.arena.get(pure_r), Some(TypeNode::Range { .. }))
            || matches!(
                input_order,
                SeqOrderFact::Ordered(ref rel)
                    if rel.dir == OrderDir::Asc && rel.key_id == OrderKeyId::identity()
            );
        env.orders.record_coll_part_win(
            call_id,
            CollPartWinPlan {
                mode: m::IS_SORTED,
                arg_count: 1,
                const_bool: proved_asc.then_some(true),
                skip_atom: None,
                partition_map_tags: Vec::new(),
            },
        );
        return env.arena.bool_ty;
    }
    if !expect_arity(env, "isSortedBy", 1, rest.len(), span) {
        return env.arena.bool_ty;
    }
    let (two_arg, fn_atoms, key_ret) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "isSortedBy",
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    let (key_atoms, _) = split_arg(env, key_ret);
    let (_, arg_exprs) = extract_call_arg_exprs(inputs.ast, call_id);
    let extracted = extract_first_arg_key(
        inputs,
        &mut env.arena,
        &env.binder_defs,
        &arg_exprs,
        shape.val,
        two_arg,
    );
    let proved_asc = matches!(
        (&input_order, extracted.key_id),
        (SeqOrderFact::Ordered(rel), key) if rel.dir == OrderDir::Asc && rel.key_id == key
    );
    env.orders.record_coll_part_win(
        call_id,
        CollPartWinPlan {
            mode: if two_arg {
                m::IS_SORTED_BY_2
            } else {
                m::IS_SORTED_BY_1
            },
            arg_count: 2,
            const_bool: (proved_asc && key_atoms.is_empty() && fn_atoms == env.arena.never)
                .then_some(true),
            skip_atom: None,
            partition_map_tags: Vec::new(),
        },
    );
    let ka = env.arena.union(key_atoms);
    let all_atoms = env.arena.union([fn_atoms, ka]);
    wrap_atoms(env, env.arena.bool_ty, all_atoms)
}
