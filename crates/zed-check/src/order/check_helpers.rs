//! Bidirectional callback-parameter expectations, slice bound checking,
//! record field-path preservation, and constant integer array order helpers.

use std::cmp::Ordering;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId, FieldUpdate, UnaryOp};
use zed_types::{TypeId, TypeNode, is_subtype, without_atoms};

use crate::calls::ResolvedCallArg;
use crate::coll_seq::{expect_arity, split_arg};
use crate::diag::{E_TYPE_MISMATCH, MismatchDiag, invalid_op_diag, type_mismatch_diag};
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::lit::parse_int_lexeme;
use crate::order::check_slice::extract_order_coll_shape;
use crate::order::discharge::{
    SortPruningPlan, SortRequest, discharge_sort_pruning, force_stable_sort_plan,
    force_stable_sort_unknown_order,
};
use crate::order::field_alg::is_int_type_len_le_one;
use crate::order::key_extract::{ParamRef, matches_param, peel_field_path, unwrap_trivial_blocks};
use crate::order::lattice::{OrderDir, OrderKeyId, OrderRelation, SeqOrderFact};
use crate::order::slice_diag::widen_to_order_carrier;
use crate::remap::CollShape;

/// Computes bidirectional expected lambda parameter types for all built-in
/// order and remap collection methods.
pub(crate) fn expected_builtin_method_param_types(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    method: SymId,
    recv_ty: Option<TypeId>,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    if let Some(cpw_exp) =
        crate::coll_part_win::expected_coll_part_win_param_types(env, inputs, method, recv_ty, args)
    {
        return Some(cpw_exp);
    }
    if let Some(order_exp) = expected_order_method_param_types(env, inputs, method, recv_ty, args) {
        return Some(order_exp);
    }
    if let Some(scan_exp) =
        crate::scan::expected_scan_method_param_types(env, inputs, method, recv_ty, args)
    {
        return Some(scan_exp);
    }
    if let Some(join_exp) =
        crate::join::expected_join_method_param_types(env, inputs, method, recv_ty, args)
    {
        return Some(join_exp);
    }
    if let Some(corpus_exp) =
        crate::coll_corpus::expected_corpus_method_param_types(env, inputs, method, recv_ty, args)
    {
        return Some(corpus_exp);
    }
    if let Some(quant_exp) =
        crate::coll_quant::expected_quant_method_param_types(env, inputs, method, recv_ty, args)
    {
        return Some(quant_exp);
    }
    crate::remap::expected_remap_method_param_types(env, inputs, method, recv_ty, args)
}

fn expected_cb_fn_ty(
    env: &mut TypeEnv,
    ast: &AstArena,
    args: &[CallArg],
    shape: CollShape,
    ret_ty: TypeId,
) -> TypeId {
    let two_arg = args.first().and_then(|a| a.value).is_some_and(
        |e| matches!(ast.expr(e), Some(Expr::Lambda { params, .. }) if params.len() == 2),
    );
    if two_arg {
        env.arena.func([shape.permission, shape.val], ret_ty)
    } else {
        env.arena.func([shape.val], ret_ty)
    }
}

fn expected_order_method_param_types(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    method: SymId,
    recv_ty: Option<TypeId>,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    let mname = inputs.interner.resolve(method)?;
    let ret_ty = match mname {
        "sortBy" | "sortByDesc" | "chunkBy" => env.arena.any,
        "filter" => env.arena.bool_ty,
        "sliceByKey"
            if args
                .first()
                .and_then(|a| a.value)
                .is_some_and(|e| matches!(inputs.ast.expr(e), Some(Expr::Lambda { .. }))) =>
        {
            env.arena.any
        }
        _ => return None,
    };
    let pure = without_atoms(&mut env.arena, recv_ty?);
    let shape = extract_order_coll_shape(&mut env.arena, pure)?;
    Some(vec![expected_cb_fn_ty(
        env, inputs.ast, args, shape, ret_ty,
    )])
}

pub(crate) fn check_key_slice_bounds(
    env: &mut TypeEnv,
    interner: &Interner,
    bound_args: &[ResolvedCallArg],
    expected_key_ty: TypeId,
    call_span: Span,
) -> (TypeId, bool, bool, bool) {
    match bound_args {
        [only] => {
            let (atoms, pure) = split_arg(env, only.ty);
            let (mut empty, mut single, mut is_int) = (false, false, false);
            match env.arena.get(pure).cloned() {
                Some(TypeNode::Range { elem, .. }) => {
                    empty = elem == env.arena.never;
                    single = !empty && is_int_type_len_le_one(&env.arena, elem);
                    is_int = is_subtype(&env.arena, elem, env.arena.int_ty).unwrap_or(false);
                    check_bound_subtype(env, interner, elem, expected_key_ty, only.span);
                }
                _ if pure == env.arena.never => {}
                _ => {
                    let d = invalid_op_diag(
                        &env.arena,
                        interner,
                        only.span,
                        "sliceByKey",
                        &[pure],
                        "1-bound `sliceByKey(lo..hi)` expects a range expression (or pass two bounds `(lo, hi)`)",
                    );
                    push_constrained_diag(env, interner, d);
                }
            }
            (env.arena.union(atoms), empty, single, is_int)
        }
        [lo, hi] => {
            let (mut atoms, lo_p) = split_arg(env, lo.ty);
            let (a1, hi_p) = split_arg(env, hi.ty);
            atoms.extend(a1);
            check_bound_subtype(env, interner, lo_p, expected_key_ty, lo.span);
            check_bound_subtype(env, interner, hi_p, expected_key_ty, hi.span);
            let is_int = is_subtype(&env.arena, lo_p, env.arena.int_ty).unwrap_or(false)
                && is_subtype(&env.arena, hi_p, env.arena.int_ty).unwrap_or(false);
            (env.arena.union(atoms), false, false, is_int)
        }
        _ => {
            let _ = expect_arity(env, "sliceByKey", 1, bound_args.len(), call_span);
            (env.arena.never, false, false, false)
        }
    }
}

fn check_bound_subtype(
    env: &mut TypeEnv,
    interner: &Interner,
    found: TypeId,
    expected: TypeId,
    span: Span,
) {
    if found == env.arena.never || expected == env.arena.any {
        return;
    }
    let carrier = widen_to_order_carrier(&mut env.arena, expected);
    if !is_subtype(&env.arena, found, carrier).unwrap_or(false) {
        let d = type_mismatch_diag(
            &env.arena,
            interner,
            MismatchDiag {
                code: E_TYPE_MISMATCH,
                span,
                expected: carrier,
                found,
                context: "`sliceByKey` bound type mismatch with ordered key",
                expected_span: None,
                repairs: Vec::new(),
            },
        );
        push_constrained_diag(env, interner, d);
    }
}

pub(crate) fn preserves_field_path(
    inputs: &CheckInputs<'_>,
    param: ParamRef,
    body: ExprId,
    key_path: &[&str],
) -> bool {
    match inputs.ast.expr(body) {
        Some(Expr::With { base, updates }) => {
            matches_param(inputs, unwrap_trivial_blocks(inputs.ast, *base), param)
                && updates
                    .iter()
                    .all(|u| !update_touches_path(inputs.interner, u, key_path))
        }
        Some(Expr::Record(fields)) => {
            let Some(&first_seg) = key_path.first() else {
                return false;
            };
            fields.iter().any(|f| {
                inputs.interner.resolve(f.name) == Some(first_seg)
                    && f.value.is_some_and(|ve| {
                        peel_field_path(inputs, ve, param)
                            .is_some_and(|p| p.len() == 1 && p[0] == first_seg)
                    })
            })
        }
        _ => false,
    }
}

fn update_touches_path(interner: &Interner, update: &FieldUpdate, key_path: &[&str]) -> bool {
    let min_len = update.path.len().min(key_path.len());
    if min_len == 0 {
        return true;
    }
    for i in 0..min_len {
        if interner.resolve(update.path[i]) != Some(key_path[i]) {
            return false;
        }
    }
    true
}

/// Classifies the static order of a constant integer array literal (`[1, 2, 3]`,
/// `[10, 5, 1]`, or trivial `len <= 1`).
pub(crate) fn propagate_array_lit_order(
    inputs: &CheckInputs<'_>,
    elems: &[ExprId],
) -> SeqOrderFact {
    if elems.len() <= 1 {
        return SeqOrderFact::Trivial;
    }
    let mut vals = Vec::with_capacity(elems.len());
    for &eid in elems {
        let Some(n) = extract_const_int(inputs, eid) else {
            return SeqOrderFact::Unknown;
        };
        vals.push(n);
    }
    classify_int_slice_order(&vals)
}

fn extract_const_int(inputs: &CheckInputs<'_>, eid: ExprId) -> Option<Int> {
    match inputs.ast.expr(eid)? {
        Expr::Int(sym) => inputs
            .interner
            .resolve(*sym)
            .and_then(|s| parse_int_lexeme(s, false)),
        Expr::Unary {
            op: UnaryOp::Neg,
            operand,
        } => {
            let Expr::Int(sym) = inputs.ast.expr(*operand)? else {
                return None;
            };
            inputs
                .interner
                .resolve(*sym)
                .and_then(|s| parse_int_lexeme(s, true))
        }
        _ => None,
    }
}

fn classify_int_slice_order(vals: &[Int]) -> SeqOrderFact {
    let mut asc_ok = true;
    let mut strict_asc = true;
    let mut desc_ok = true;
    let mut strict_desc = true;
    for win in vals.windows(2) {
        match win[0].cmp(&win[1]) {
            Ordering::Less => {
                desc_ok = false;
                strict_desc = false;
            }
            Ordering::Greater => {
                asc_ok = false;
                strict_asc = false;
            }
            Ordering::Equal => {
                strict_asc = false;
                strict_desc = false;
            }
        }
    }
    if asc_ok {
        SeqOrderFact::Ordered(OrderRelation::new(
            OrderKeyId::identity(),
            OrderDir::Asc,
            strict_asc,
            true,
        ))
    } else if desc_ok {
        SeqOrderFact::Ordered(OrderRelation::new(
            OrderKeyId::identity(),
            OrderDir::Desc,
            strict_desc,
            true,
        ))
    } else {
        SeqOrderFact::Unknown
    }
}

pub(crate) fn choose_sort_by_plan(
    input_order: &SeqOrderFact,
    req: &SortRequest,
    position_dependent: bool,
    has_cb_atoms: bool,
) -> SortPruningPlan {
    if position_dependent {
        force_stable_sort_unknown_order(
            input_order,
            req,
            "2-arg sortBy callback may depend on pre-sort index/key; executing stable sort with unknown output order",
        )
    } else if has_cb_atoms {
        force_stable_sort_plan(
            input_order,
            req,
            "sortBy callback carries failure atoms; executing stable sort to preserve atom evaluation",
        )
    } else {
        discharge_sort_pruning(input_order, req)
    }
}
