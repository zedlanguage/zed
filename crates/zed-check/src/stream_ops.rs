//! Typechecking & fail-closed validation for `Stream`, `ZSet`, windows, and waves (`R5-02a`/`03`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};

use crate::atom_bubble::merge_operand_atoms;
use crate::calls::{CallSite, ResolvedCallArg};
use crate::coll_seq::{expect_arity, require_int, split_arg};
use crate::diag::invalid_op_diag;
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
pub(crate) use crate::stream_ops_types::{
    STREAM_PRELUDE_FUNCS, StreamOpKind, StreamOpPlan, StreamTable, is_stream_array_receiver,
};
use crate::stream_ops_types::{is_zset_entry_tuple, window_out_ty, zset_int_ty, zset_pair_ty};

#[inline]
#[must_use]
pub(crate) fn is_builtin_stream_fn_name(name: &str) -> bool {
    STREAM_PRELUDE_FUNCS.contains(&name)
}

/// Attempts built-in UFCS method dispatch for DBSP / `Stream(T)` / `ZSet(K, V)` methods.
pub(crate) fn try_check_stream_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    let mname = inputs.interner.resolve(site.callee_name)?;
    let kind = classify_method_name(mname)?;
    let recv = args.first()?;
    let pure_r = without_atoms(&mut env.arena, recv.ty);
    if !is_stream_array_receiver(&env.arena, pure_r) {
        return None;
    }
    env.resolved_builtin_spans.insert(site.span);
    Some(check_stream_op_call(
        env,
        inputs.interner,
        site.call_id,
        kind,
        mname,
        true,
        args,
        site.span,
    ))
}

/// Attempts direct built-in call dispatch for DBSP / `Stream(T)` / `ZSet(K, V)` functions.
pub(crate) fn try_check_stream_callee(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    cname: &str,
    cspan: Span,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    let kind = classify_free_name(cname)?;
    if matches!(inputs.ast.expr(site.call_id), Some(Expr::MethodCall { .. })) {
        return None;
    }
    env.resolved_builtin_spans.insert(cspan);
    env.resolved_builtin_spans.insert(site.span);
    Some(check_stream_op_call(
        env,
        inputs.interner,
        site.call_id,
        kind,
        cname,
        false,
        args,
        site.span,
    ))
}

fn classify_free_name(name: &str) -> Option<StreamOpKind> {
    match name {
        "zset" => Some(StreamOpKind::ZSetNew),
        "nested_fix" => Some(StreamOpKind::StreamNestedFix),
        "wave_validate_graph" => Some(StreamOpKind::WaveValidateGraph),
        other => classify_method_name(other),
    }
}

fn classify_method_name(name: &str) -> Option<StreamOpKind> {
    match name {
        "zset_insert" => Some(StreamOpKind::ZSetInsert),
        "zset_add" => Some(StreamOpKind::ZSetAdd),
        "zset_negate" => Some(StreamOpKind::ZSetNegate),
        "zset_filter" => Some(StreamOpKind::ZSetFilter),
        "zset_map" => Some(StreamOpKind::ZSetMap),
        "zset_join" => Some(StreamOpKind::ZSetJoin),
        "zset_distinct" => Some(StreamOpKind::ZSetDistinct),
        "zset_count" => Some(StreamOpKind::ZSetCount),
        "delay" => Some(StreamOpKind::StreamDelay),
        "integrate" => Some(StreamOpKind::StreamIntegrate),
        "differentiate" => Some(StreamOpKind::StreamDifferentiate),
        "window" => Some(StreamOpKind::StreamWindow),
        "sliding_window" => Some(StreamOpKind::StreamSlidingWindow),
        "stream_join" => Some(StreamOpKind::StreamJoin),
        "stream_distinct" => Some(StreamOpKind::StreamDistinct),
        "wave_advance" => Some(StreamOpKind::WaveAdvance),
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "stream call checker threads env, interner, call site, kind, name, method flag, args, and span"
)]
fn check_stream_op_call(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    kind: StreamOpKind,
    name: &str,
    is_method: bool,
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    let mut atoms = Vec::new();
    for a in args {
        let at = extract_atoms(&mut env.arena, a.ty);
        if at != env.arena.never {
            atoms.push(at);
        }
    }
    let (s1, s2, core) = dispatch_stream_kind(env, interner, kind, name, args, span);
    env.streams.plans.insert(
        call_id,
        StreamOpPlan {
            kind,
            is_method,
            static_arg1: s1,
            static_arg2: s2,
        },
    );
    let bub = merge_operand_atoms(&mut env.arena, env.errs_sym, &atoms);
    if bub == env.arena.never {
        core
    } else {
        env.arena.union([core, bub])
    }
}

fn dispatch_stream_kind(
    env: &mut TypeEnv,
    interner: &Interner,
    kind: StreamOpKind,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Option<i64>, Option<i64>, TypeId) {
    match kind {
        StreamOpKind::ZSetNew
        | StreamOpKind::ZSetNegate
        | StreamOpKind::ZSetDistinct
        | StreamOpKind::ZSetCount => {
            if expect_arity(env, name, 1, args.len(), span) {
                req_arr(
                    env,
                    interner,
                    name,
                    &args[0],
                    "expected ZSet or array argument",
                );
            }
            let ret = if kind == StreamOpKind::ZSetCount {
                env.arena.int_ty
            } else {
                zset_int_ty(&mut env.arena)
            };
            (None, None, ret)
        }
        StreamOpKind::ZSetInsert | StreamOpKind::ZSetAdd | StreamOpKind::ZSetJoin => {
            if expect_arity(env, name, 2, args.len(), span) {
                req_arr(env, interner, name, &args[0], "expected ZSet argument");
                if kind == StreamOpKind::ZSetInsert {
                    req_zset_entry(env, interner, name, &args[1]);
                } else {
                    req_arr(env, interner, name, &args[1], "expected ZSet argument");
                }
            }
            let ret = if kind == StreamOpKind::ZSetJoin {
                zset_pair_ty(&mut env.arena)
            } else {
                zset_int_ty(&mut env.arena)
            };
            (None, None, ret)
        }
        StreamOpKind::ZSetFilter | StreamOpKind::ZSetMap => {
            check_filter_or_map(env, interner, name, args, span)
        }
        StreamOpKind::StreamDelay => check_delay_op(env, interner, name, args, span),
        StreamOpKind::StreamIntegrate
        | StreamOpKind::StreamDifferentiate
        | StreamOpKind::StreamDistinct => {
            if expect_arity(env, name, 1, args.len(), span) {
                req_arr(env, interner, name, &args[0], "expected Stream argument");
            }
            let z = zset_int_ty(&mut env.arena);
            (None, None, env.arena.array(z))
        }
        StreamOpKind::StreamWindow => check_tumbling_window_op(env, interner, name, args, span),
        StreamOpKind::StreamSlidingWindow => {
            check_sliding_window_op(env, interner, name, args, span)
        }
        StreamOpKind::StreamJoin => {
            if expect_arity(env, name, 2, args.len(), span) {
                req_arr(env, interner, name, &args[0], "expected Stream argument");
                req_arr(env, interner, name, &args[1], "expected Stream argument");
            }
            let zp = zset_pair_ty(&mut env.arena);
            (None, None, env.arena.array(zp))
        }
        StreamOpKind::StreamNestedFix => check_nested_fix_op(env, interner, name, args, span),
        StreamOpKind::WaveAdvance => check_wave_advance_op(env, interner, name, args, span),
        StreamOpKind::WaveValidateGraph => {
            if expect_arity(env, name, 2, args.len(), span) {
                req_arr(env, interner, name, &args[0], "expected node scope array");
                req_arr(
                    env,
                    interner,
                    name,
                    &args[1],
                    "expected edge descriptor array",
                );
            }
            let ret = env.arena.union([env.arena.bool_ty, env.streams.invalid_ty]);
            (None, None, ret)
        }
    }
}

fn check_filter_or_map(
    env: &mut TypeEnv,
    interner: &Interner,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Option<i64>, Option<i64>, TypeId) {
    let (mut s1, mut s2) = (None, None);
    if expect_arity(env, name, 3, args.len(), span) {
        let (_, p1) = split_arg(env, args[1].ty);
        let (_, p2) = split_arg(env, args[2].ty);
        require_int(env, interner, name, p1, args[1].span);
        require_int(env, interner, name, p2, args[2].span);
        s1 = const_i64_of(&env.arena, p1);
        s2 = const_i64_of(&env.arena, p2);
        if s1 == Some(5) && s2.is_some_and(|m| m <= 0) {
            emit_stream_err(
                env,
                interner,
                args[2].span,
                name,
                p2,
                "modulo parameter must be strictly positive (> 0)",
            );
        }
    }
    (s1, s2, zset_int_ty(&mut env.arena))
}

fn check_delay_op(
    env: &mut TypeEnv,
    interner: &Interner,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Option<i64>, Option<i64>, TypeId) {
    let mut depth = None;
    if expect_arity(env, name, 2, args.len(), span) {
        let (_, p1) = split_arg(env, args[1].ty);
        require_int(env, interner, name, p1, args[1].span);
        depth = const_i64_of(&env.arena, p1);
        if depth.is_some_and(|d| d <= 0) {
            emit_stream_err(
                env,
                interner,
                args[1].span,
                name,
                p1,
                "DBSP delay depth must be >= 1 (zero-delay cycle forbidden)",
            );
        }
    }
    let z = zset_int_ty(&mut env.arena);
    let ret = env.arena.array(z);
    let out = if depth.is_some_and(|d| d >= 1) {
        ret
    } else {
        env.arena.union([ret, env.streams.invalid_ty])
    };
    (depth, None, out)
}

fn check_tumbling_window_op(
    env: &mut TypeEnv,
    interner: &Interner,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Option<i64>, Option<i64>, TypeId) {
    let (mut width, mut lateness) = (None, Some(0i64));
    if args.len() == 2 || args.len() == 3 {
        let (_, pw) = split_arg(env, args[1].ty);
        require_int(env, interner, name, pw, args[1].span);
        width = const_i64_of(&env.arena, pw);
        if width.is_some_and(|w| w <= 0) {
            emit_stream_err(
                env,
                interner,
                args[1].span,
                name,
                pw,
                "tumbling window width must be strictly positive (> 0)",
            );
        }
        if args.len() == 3 {
            let (_, pl) = split_arg(env, args[2].ty);
            require_int(env, interner, name, pl, args[2].span);
            lateness = const_i64_of(&env.arena, pl);
            if lateness.is_some_and(|l| l < 0) {
                emit_stream_err(
                    env,
                    interner,
                    args[2].span,
                    name,
                    pl,
                    "tumbling window allowed_lateness must be non-negative (>= 0)",
                );
            }
        }
    } else {
        let _ = expect_arity(env, name, 2, args.len(), span);
    }
    let base = window_out_ty(&mut env.arena);
    let out = if width.is_some_and(|w| w > 0) && lateness.is_some_and(|l| l >= 0) {
        base
    } else {
        env.arena.union([base, env.streams.invalid_ty])
    };
    (width, lateness, out)
}

fn check_sliding_window_op(
    env: &mut TypeEnv,
    interner: &Interner,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Option<i64>, Option<i64>, TypeId) {
    let (mut width, mut slide) = (None, None);
    if expect_arity(env, name, 3, args.len(), span) {
        let (_, pw) = split_arg(env, args[1].ty);
        let (_, ps) = split_arg(env, args[2].ty);
        require_int(env, interner, name, pw, args[1].span);
        require_int(env, interner, name, ps, args[2].span);
        width = const_i64_of(&env.arena, pw);
        slide = const_i64_of(&env.arena, ps);
        if width.is_some_and(|w| w <= 0) {
            emit_stream_err(
                env,
                interner,
                args[1].span,
                name,
                pw,
                "sliding window width must be strictly positive (> 0)",
            );
        }
        if slide.is_some_and(|s| s <= 0) {
            emit_stream_err(
                env,
                interner,
                args[2].span,
                name,
                ps,
                "sliding window slide must be strictly positive (> 0)",
            );
        }
    }
    let base = window_out_ty(&mut env.arena);
    let out = if width.is_some_and(|w| w > 0) && slide.is_some_and(|s| s > 0) {
        base
    } else {
        env.arena.union([base, env.streams.invalid_ty])
    };
    (width, slide, out)
}

fn check_nested_fix_op(
    env: &mut TypeEnv,
    interner: &Interner,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Option<i64>, Option<i64>, TypeId) {
    let mut steps = None;
    if expect_arity(env, name, 3, args.len(), span) {
        let (_, ps) = split_arg(env, args[2].ty);
        require_int(env, interner, name, ps, args[2].span);
        steps = const_i64_of(&env.arena, ps);
        if steps.is_some_and(|n| n <= 0) {
            emit_stream_err(
                env,
                interner,
                args[2].span,
                name,
                ps,
                "nested_fix max_steps must be >= 1",
            );
        }
    }
    let z = zset_int_ty(&mut env.arena);
    let ret = env.arena.array(z);
    let out = env.arena.union([ret, env.streams.boundary_ty]);
    (steps, None, out)
}

fn check_wave_advance_op(
    env: &mut TypeEnv,
    interner: &Interner,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Option<i64>, Option<i64>, TypeId) {
    let (mut op_tag, mut arg_val) = (None, None);
    if expect_arity(env, name, 3, args.len(), span) {
        let (_, p1) = split_arg(env, args[1].ty);
        let (_, p2) = split_arg(env, args[2].ty);
        require_int(env, interner, name, p1, args[1].span);
        require_int(env, interner, name, p2, args[2].span);
        op_tag = const_i64_of(&env.arena, p1);
        arg_val = const_i64_of(&env.arena, p2);
    }
    let arr = env.arena.array(env.arena.int_ty);
    let out = env.arena.union([arr, env.streams.invalid_ty]);
    (op_tag, arg_val, out)
}

fn const_i64_of(arena: &TypeArena, ty: TypeId) -> Option<i64> {
    if !is_subtype(arena, ty, arena.int_ty).unwrap_or(false) {
        return None;
    }
    match arena.get(ty) {
        Some(TypeNode::Int(dom)) => dom.interval().as_singleton().and_then(|n| n.to_i64()),
        _ => None,
    }
}

/// Lowers `Map(K, V)` or `ZSet(K, V)` type application into `env.arena`.
pub(crate) fn lower_zset_or_map(
    env: &mut TypeEnv,
    interner: &Interner,
    key: TypeId,
    val: TypeId,
    is_zset: bool,
    span: Span,
) -> TypeId {
    if is_zset {
        let t = env.arena.tuple([key, val, env.arena.int_ty]);
        env.arena.array(t)
    } else {
        crate::coll_ops::check_annotation_key_type(env, interner, key, span);
        env.arena.map(key, val)
    }
}

fn emit_stream_err(env: &mut TypeEnv, it: &Interner, sp: Span, op: &str, ty: TypeId, msg: &str) {
    let d = invalid_op_diag(&env.arena, it, sp, op, &[ty], msg);
    push_constrained_diag(env, it, d);
}

fn req_arr(env: &mut TypeEnv, it: &Interner, op: &str, arg: &ResolvedCallArg, msg: &str) {
    let (_, pure) = split_arg(env, arg.ty);
    if !is_stream_array_receiver(&env.arena, pure) {
        emit_stream_err(env, it, arg.span, op, pure, msg);
    }
}

fn req_zset_entry(env: &mut TypeEnv, it: &Interner, op: &str, arg: &ResolvedCallArg) {
    let (_, p) = split_arg(env, arg.ty);
    if !is_zset_entry_tuple(&env.arena, p) {
        emit_stream_err(
            env,
            it,
            arg.span,
            op,
            p,
            "expected `(key, value, weight)` 3-tuple entry",
        );
    }
}
