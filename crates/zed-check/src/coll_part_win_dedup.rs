//! Static typing for Wave Q3 `windows`/`chunks`/`chunksExact`/`pairs`,
//! `distinct`/`distinctBy`, `dedup`/`dedupBy`, and `frequencies`/`countsBy`
//! (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_domains::{Congruence, IntDomain, Interval};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, UnaryOp};
use zed_types::{TypeArena, TypeId, TypeNode, is_subtype};
use zed_zir::coll_part_win_mode as m;

use crate::calls::ResolvedCallArg;
use crate::coll_part_win::{CollPartWinPlan, check_bool_pred, propagate_subseq_order};
use crate::coll_seq::{expect_arity, require_finite, split_arg};
use crate::diag::invalid_op_diag;
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::lit::parse_int_lexeme;
use crate::remap::{CallbackInput, check_remap_callback, extract_call_arg_exprs, wrap_atoms};
use crate::ty_lower::lower_type;

#[expect(
    clippy::too_many_arguments,
    reason = "windows/chunks/chunksExact refine inner slice lengths"
)]
pub(crate) fn check_windows_chunks(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    mname: &'static str,
    pure_r: TypeId,
    shape: crate::remap::CollShape,
    is_bytes: bool,
    rest: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    require_finite(env, inputs.interner, mname, pure_r, span);
    let fallback_inner = if is_bytes {
        env.arena.bytes_ty
    } else {
        env.arena.array(shape.val)
    };
    if !expect_arity(env, mname, 1, rest.len(), span) {
        return env.arena.array(fallback_inner);
    }
    let (sz_atoms, pure_sz) = split_arg(env, rest[0].ty);
    if pure_sz != env.arena.never
        && !is_subtype(&env.arena, pure_sz, env.arena.int_ty).unwrap_or(false)
    {
        let d = invalid_op_diag(
            &env.arena,
            inputs.interner,
            rest[0].span,
            mname,
            &[pure_sz],
            "window/chunk size must be a positive `int`",
        );
        push_constrained_diag(env, inputs.interner, d);
    }
    let (_, arg_exprs) = extract_call_arg_exprs(inputs.ast, call_id);
    let lit_k = arg_exprs
        .first()
        .copied()
        .and_then(|e| parse_positive_int_lit(inputs.ast, inputs.interner, e));
    let inner_ty = if is_bytes {
        env.arena.bytes_ty
    } else {
        match (mname, lit_k) {
            ("windows" | "chunksExact", Some(k)) => env.arena.array_exact_len(shape.val, k),
            ("chunks", Some(k)) => {
                let dom =
                    IntDomain::reduce(Interval::from_i64(1, k as i64), Congruence::top(), None)
                        .unwrap_or_else(IntDomain::top);
                env.arena.array_len(shape.val, dom)
            }
            _ => env.arena.array(shape.val),
        }
    };
    let mode = match mname {
        "windows" => m::WINDOWS,
        "chunks" => m::CHUNKS,
        _ => m::CHUNKS_EXACT,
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
    let arr_ty = env.arena.array(inner_ty);
    let out_ty = if mname == "chunksExact" {
        env.arena.tuple([arr_ty, fallback_inner])
    } else {
        arr_ty
    };
    let sa = env.arena.union(sz_atoms);
    wrap_atoms(env, out_ty, sa)
}

pub(crate) fn check_pairs(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    pure_r: TypeId,
    shape: crate::remap::CollShape,
    rest: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    require_finite(env, inputs.interner, "pairs", pure_r, span);
    let _ = expect_arity(env, "pairs", 0, rest.len(), span);
    env.orders.record_coll_part_win(
        call_id,
        CollPartWinPlan {
            mode: m::PAIRS,
            arg_count: 1,
            const_bool: None,
            skip_atom: None,
            partition_map_tags: Vec::new(),
        },
    );
    let pair_ty = env.arena.tuple([shape.val, shape.val]);
    env.arena.array(pair_ty)
}

#[expect(
    clippy::too_many_arguments,
    reason = "distinct/distinctBy preserve subsequence order"
)]
pub(crate) fn check_distinct(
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
    require_finite(env, inputs.interner, mname, pure_r, span);
    let out_ty = if is_bytes {
        env.arena.bytes_ty
    } else {
        env.arena.array(shape.val)
    };
    propagate_subseq_order(env, recv_expr, call_id, pure_r);
    if mname == "distinct" {
        let _ = expect_arity(env, "distinct", 0, rest.len(), span);
        env.orders.record_coll_part_win(
            call_id,
            CollPartWinPlan {
                mode: m::DISTINCT,
                arg_count: 1,
                const_bool: None,
                skip_atom: None,
                partition_map_tags: Vec::new(),
            },
        );
        return out_ty;
    }
    if !expect_arity(env, "distinctBy", 1, rest.len(), span) {
        return out_ty;
    }
    let (two_arg, fn_atoms, key_ret) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "distinctBy",
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    let (key_atoms, _) = split_arg(env, key_ret);
    env.orders.record_coll_part_win(
        call_id,
        CollPartWinPlan {
            mode: if two_arg {
                m::DISTINCT_BY_2
            } else {
                m::DISTINCT_BY_1
            },
            arg_count: 2,
            const_bool: None,
            skip_atom: None,
            partition_map_tags: Vec::new(),
        },
    );
    let ka = env.arena.union(key_atoms);
    let all_atoms = env.arena.union([fn_atoms, ka]);
    wrap_atoms(env, out_ty, all_atoms)
}

#[expect(
    clippy::too_many_arguments,
    reason = "dedup/dedupBy preserve subsequence order"
)]
pub(crate) fn check_dedup(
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
    require_finite(env, inputs.interner, mname, pure_r, span);
    let out_ty = if is_bytes {
        env.arena.bytes_ty
    } else {
        env.arena.array(shape.val)
    };
    propagate_subseq_order(env, recv_expr, call_id, pure_r);
    if mname == "dedup" {
        let _ = expect_arity(env, "dedup", 0, rest.len(), span);
        env.orders.record_coll_part_win(
            call_id,
            CollPartWinPlan {
                mode: m::DEDUP,
                arg_count: 1,
                const_bool: None,
                skip_atom: None,
                partition_map_tags: Vec::new(),
            },
        );
        return out_ty;
    }
    if !expect_arity(env, "dedupBy", 1, rest.len(), span) {
        return out_ty;
    }
    let (_, fn_atoms, pred_ret) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "dedupBy",
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.val, shape.val),
            span: rest[0].span,
        },
    );
    let (pred_atoms, pure_pred) = split_arg(env, pred_ret);
    check_bool_pred(env, inputs, "dedupBy", pure_pred, rest[0].span);
    env.orders.record_coll_part_win(
        call_id,
        CollPartWinPlan {
            mode: m::DEDUP_BY,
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
    reason = "frequencies/countsBy return K ->? int[1..]"
)]
pub(crate) fn check_counts(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    mname: &'static str,
    pure_r: TypeId,
    shape: crate::remap::CollShape,
    rest: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    require_finite(env, inputs.interner, mname, pure_r, span);
    let pos_int = pos_int_type(&mut env.arena);
    if mname == "frequencies" {
        let _ = expect_arity(env, "frequencies", 0, rest.len(), span);
        env.orders.record_coll_part_win(
            call_id,
            CollPartWinPlan {
                mode: m::FREQUENCIES,
                arg_count: 1,
                const_bool: None,
                skip_atom: None,
                partition_map_tags: Vec::new(),
            },
        );
        return env.arena.map(shape.val, pos_int);
    }
    if !expect_arity(env, "countsBy", 1, rest.len(), span) {
        return env.arena.map(env.arena.any, pos_int);
    }
    let (two_arg, fn_atoms, key_ret) = check_remap_callback(
        env,
        inputs.interner,
        CallbackInput {
            op_name: "countsBy",
            fn_ty: rest[0].ty,
            unary_in: shape.val,
            binary_in: (shape.permission, shape.val),
            span: rest[0].span,
        },
    );
    let (key_atoms, pure_key) = split_arg(env, key_ret);
    env.orders.record_coll_part_win(
        call_id,
        CollPartWinPlan {
            mode: if two_arg {
                m::COUNTS_BY_2
            } else {
                m::COUNTS_BY_1
            },
            arg_count: 2,
            const_bool: None,
            skip_atom: None,
            partition_map_tags: Vec::new(),
        },
    );
    let ka = env.arena.union(key_atoms);
    let all_atoms = env.arena.union([fn_atoms, ka]);
    let map_ty = env.arena.map(pure_key, pos_int);
    wrap_atoms(env, map_ty, all_atoms)
}

fn pos_int_type(arena: &mut TypeArena) -> TypeId {
    arena.int_domain(
        IntDomain::reduce(Interval::at_least(Int::one()), Congruence::top(), None)
            .unwrap_or_else(IntDomain::top),
    )
}

fn parse_positive_int_lit(
    ast: &AstArena,
    interner: &zed_intern::Interner,
    expr: ExprId,
) -> Option<usize> {
    let Expr::Int(sym) = ast.expr(expr)? else {
        return None;
    };
    let text = interner.resolve(*sym)?;
    let n = parse_int_lexeme(text, false)?;
    let v = usize::try_from(n.to_i64()?).ok()?;
    (v > 0).then_some(v)
}

/// Extracts `(yes_ty, no_ty)` complement narrowing for `v -> v is T`,
/// `v -> !(v is T)`, `v -> v is not T`, `v -> v == #atom`, or `v -> v != #atom`.
pub(crate) fn try_narrow_partition_complement(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pred_expr: ExprId,
    val_ty: TypeId,
) -> Option<(TypeId, TypeId)> {
    let Expr::Lambda { params, body } = inputs.ast.expr(pred_expr)? else {
        return None;
    };
    let val_param = match params.as_slice() {
        [p] => p.name,
        [_, p] => p.name,
        _ => return None,
    };
    let (test_ty, negated) = extract_predicate_type_test(env, inputs, *body, val_param)?;
    let inter = env.arena.inter([val_ty, test_ty]);
    let diff = env.arena.diff(val_ty, test_ty);
    Some(if negated {
        (diff, inter)
    } else {
        (inter, diff)
    })
}

fn extract_predicate_type_test(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    mut cur: ExprId,
    val_param: SymId,
) -> Option<(TypeId, bool)> {
    let mut flip = false;
    loop {
        match inputs.ast.expr(cur)? {
            Expr::Unary {
                op: UnaryOp::Not,
                operand,
            } => {
                flip = !flip;
                cur = *operand;
            }
            Expr::Is { expr, negated, ty } => {
                let Expr::Name(sym) = inputs.ast.expr(*expr)? else {
                    return None;
                };
                if *sym != val_param {
                    return None;
                }
                let test_ty = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, *ty);
                return Some((test_ty, *negated ^ flip));
            }
            Expr::Binary {
                op: op @ (BinOp::Eq | BinOp::Ne),
                lhs,
                rhs,
            } => {
                let negated = (*op == BinOp::Ne) ^ flip;
                let atom_sym = match (inputs.ast.expr(*lhs)?, inputs.ast.expr(*rhs)?) {
                    (Expr::Name(s), Expr::Atom(a)) | (Expr::Atom(a), Expr::Name(s))
                        if *s == val_param =>
                    {
                        *a
                    }
                    _ => return None,
                };
                return Some((env.arena.atom(atom_sym), negated));
            }
            _ => return None,
        }
    }
}

pub(crate) fn extract_closed_atom_union(
    arena: &mut TypeArena,
    ty: TypeId,
) -> Option<Vec<(SymId, TypeId)>> {
    let members: Vec<TypeId> = match arena.get(ty)? {
        TypeNode::Union(ms) => ms.to_vec(),
        _ => vec![ty],
    };
    if members.is_empty() {
        return None;
    }
    let mut by_tag: Vec<(SymId, Vec<TypeId>)> = Vec::with_capacity(members.len());
    let mut tag_idx: FastHashMap<SymId, usize> = FastHashMap::default();
    for mty in members {
        let (tag, payload) = match arena.get(mty)? {
            TypeNode::Atom(s) => (*s, arena.unit),
            TypeNode::AtomPayload { tag, payload } => (*tag, *payload),
            _ => return None,
        };
        if let Some(&idx) = tag_idx.get(&tag) {
            by_tag[idx].1.push(payload);
        } else {
            tag_idx.insert(tag, by_tag.len());
            by_tag.push((tag, vec![payload]));
        }
    }
    Some(
        by_tag
            .into_iter()
            .map(|(s, list)| {
                let t = if list.len() == 1 {
                    list[0]
                } else {
                    arena.union(list)
                };
                (s, t)
            })
            .collect(),
    )
}
