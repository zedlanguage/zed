//! Built-in `Utf8String` methods (`char_at`, `slice`, `byte_at`, `bytes`,
//! `len`/`count`, `byte_len`) with static totality proofs on constant string
//! literals (`R9-04/string-char-primitives`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_types::{TypeArena, TypeId};

use crate::calls::ResolvedCallArg;
use crate::coll_ops::CollectionOp;
use crate::coll_seq::{check_slice_args, expect_arity, require_int, split_arg};
use crate::env::TypeEnv;
use crate::lit::unescape_string_lit;
use crate::ops::extract_int_domain;

/// Checks built-in `Utf8String` methods (`char_at`, `slice`, `byte_at`,
/// `bytes`, `len`/`count`, `byte_len`), proving static totality on constant
/// string literals when the index interval is proved in `0..<len`.
pub(crate) fn check_str_method(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<(Vec<TypeId>, TypeId)> {
    match name {
        "char_at" => {
            let (atoms, total) =
                check_str_indexed(env, ast, interner, call_id, name, args, span, true);
            env.coll_ops.insert(call_id, CollectionOp::StrCharAt);
            let res = if total {
                env.arena.str_ty
            } else {
                env.arena.union([env.arena.str_ty, env.out_of_bounds_ty])
            };
            Some((atoms, res))
        }
        "byte_at" => {
            let (atoms, total) =
                check_str_indexed(env, ast, interner, call_id, name, args, span, false);
            let byte_ty = env.arena.int_interval(Interval::from_i64(0, 255));
            env.coll_ops.insert(call_id, CollectionOp::StrByteAt);
            let res = if total {
                byte_ty
            } else {
                env.arena.union([byte_ty, env.out_of_bounds_ty])
            };
            Some((atoms, res))
        }
        "slice" => {
            let atoms = check_slice_args(env, interner, args, span);
            env.coll_ops.insert(call_id, CollectionOp::StrSlice);
            Some((atoms, env.arena.str_ty))
        }
        "bytes" => {
            let _ = expect_arity(env, name, 0, args.len(), span);
            env.coll_ops.insert(call_id, CollectionOp::StrBytes);
            Some((Vec::new(), env.arena.bytes_ty))
        }
        "split" => Some(check_str_split(env, interner, call_id, name, args, span)),
        "lower" | "upper" | "trim" => {
            let _ = expect_arity(env, name, 0, args.len(), span);
            let cop = match name {
                "lower" => CollectionOp::StrLower,
                "upper" => CollectionOp::StrUpper,
                _ => CollectionOp::StrTrim,
            };
            env.coll_ops.insert(call_id, cop);
            Some((Vec::new(), env.arena.str_ty))
        }
        "len" | "count" | "byte_len" => {
            let _ = expect_arity(env, name, 0, args.len(), span);
            let cop = if name == "byte_len" {
                CollectionOp::StrByteLen
            } else {
                CollectionOp::StrLen
            };
            env.coll_ops.insert(call_id, cop);
            Some((
                Vec::new(),
                env.arena.int_interval(Interval::at_least(Int::zero())),
            ))
        }
        _ => None,
    }
}

fn check_str_split(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> (Vec<TypeId>, TypeId) {
    if !expect_arity(env, name, 1, args.len(), span) {
        return (Vec::new(), env.arena.array(env.arena.str_ty));
    }
    let (atoms, sep_p) = split_arg(env, args[0].ty);
    if sep_p != env.arena.never
        && !zed_types::is_subtype(&env.arena, sep_p, env.arena.str_ty).unwrap_or(false)
    {
        let diag = crate::diag::type_mismatch_diag(
            &env.arena,
            interner,
            crate::diag::MismatchDiag {
                code: crate::diag::E_TYPE_MISMATCH,
                expected: env.arena.str_ty,
                found: sep_p,
                span: args[0].span,
                context: "separator argument to `.split` must be `Utf8String`",
                expected_span: None,
                repairs: Vec::new(),
            },
        );
        env.diags.push(diag);
    }
    env.coll_ops.insert(call_id, CollectionOp::StrSplit);
    (atoms, env.arena.array(env.arena.str_ty))
}

#[expect(
    clippy::too_many_arguments,
    reason = "indexed string method check threads env, ast, interner, call_id, name, args, span, and char/byte mode"
)]
fn check_str_indexed(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
    by_char: bool,
) -> (Vec<TypeId>, bool) {
    if !expect_arity(env, name, 1, args.len(), span) {
        return (Vec::new(), false);
    }
    let (atoms, idx_p) = split_arg(env, args[0].ty);
    require_int(env, interner, name, idx_p, args[0].span);
    let total = const_str_literal_lens(ast, interner, call_id).is_some_and(|(chars, bytes)| {
        let bound = if by_char { chars } else { bytes };
        idx_proved_in_bounds(&env.arena, idx_p, bound)
    });
    (atoms, total)
}

fn const_str_literal_lens(
    ast: &AstArena,
    interner: &Interner,
    call_id: ExprId,
) -> Option<(usize, usize)> {
    let Expr::MethodCall { receiver, .. } = ast.expr(call_id)? else {
        return None;
    };
    let mut cur = *receiver;
    while let Some(Expr::Annotated { expr, .. }) = ast.expr(cur) {
        cur = *expr;
    }
    let Expr::String(sym) = ast.expr(cur)? else {
        return None;
    };
    let text = unescape_string_lit(interner.resolve(*sym)?)?;
    Some((text.chars().count(), text.len()))
}

fn idx_proved_in_bounds(arena: &TypeArena, idx_ty: TypeId, len: usize) -> bool {
    if len == 0 {
        return false;
    }
    let Some(dom) = extract_int_domain(arena, idx_ty) else {
        return false;
    };
    let Interval::Range {
        lo: Bound::Finite(lo),
        hi: Bound::Finite(hi),
    } = dom.interval()
    else {
        return false;
    };
    let max_idx = Int::from(i64::try_from(len - 1).unwrap_or(i64::MAX));
    lo.signum() >= 0 && *hi <= max_idx
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn idx_proved_in_bounds_handles_empty_finite_and_unbounded() {
        let mut arena = TypeArena::new();
        let i0_15 = arena.int_interval(Interval::from_i64(0, 15));
        let i0_16 = arena.int_interval(Interval::from_i64(0, 16));
        let neg = arena.int_interval(Interval::from_i64(-1, 5));
        assert!(idx_proved_in_bounds(&arena, i0_15, 16));
        assert!(!idx_proved_in_bounds(&arena, i0_16, 16));
        assert!(!idx_proved_in_bounds(&arena, neg, 16));
        assert!(!idx_proved_in_bounds(&arena, i0_15, 0));
        assert!(!idx_proved_in_bounds(&arena, arena.int_ty, 16));
        assert!(!idx_proved_in_bounds(&arena, arena.str_ty, 16));
    }

    #[test]
    fn str_method_calls_cover_annotated_totality_zero_arg_ufcs_and_errors() {
        let mut interner = Interner::new();
        let ok_src = r#"
ok_methods(s: Utf8String, i: int[0..=2]) -> (int, int, int, Utf8String, Utf8String, int, int, Utf8String, Bytes, [Utf8String], Utf8String, Utf8String, Utf8String) = (
    s.len(),
    s.count(),
    s.byte_len(),
    "abc".char_at(i),
    (@checked "abc").char_at(i),
    "abc".byte_at(i),
    (@checked "abc").byte_at(i),
    s.slice(0, 1),
    s.bytes(),
    s.split(","),
    s.lower(),
    s.upper(),
    s.trim(),
);
fallible_methods(s: Utf8String) -> (Utf8String | #outOfBounds, int[0..=255] | #outOfBounds, Utf8String | #outOfBounds) =
    (s.char_at(0), s.byte_at(0), "".char_at(0));
"#;
        let (_p, _r, typed_ok) =
            crate::check_module_source(zed_span::FileId(0), ok_src, &mut interner);
        assert!(!typed_ok.has_errors(), "diags: {:?}", typed_ok.diags);

        let bad_src = r#"
bad_arity(s: Utf8String) -> Utf8String | #outOfBounds = s.char_at();
bad_split_arity(s: Utf8String) -> [Utf8String] = s.split();
bad_split_sep(s: Utf8String) -> [Utf8String] = s.split(42);
bad_unknown(s: Utf8String) -> int = s.no_such_method();
"#;
        let (_p2, _r2, typed_bad) =
            crate::check_module_source(zed_span::FileId(1), bad_src, &mut interner);
        assert!(typed_bad.has_errors());
        assert!(typed_bad.diags.len() >= 4);
    }
}
