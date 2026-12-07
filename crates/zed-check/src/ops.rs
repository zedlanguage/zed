//! Forward operator typing (`synth_unary`, `synth_binary`, `synth_range`)
//! backed by exact `zed-domains` interval/congruence transfer functions,
//! division-by-zero proofs, strict same-carrier ordering, and failure-atom
//! bubbling.

use zed_domains::{Bound, Congruence, IntDomain, Interval};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{BinOp, ExprId, RangeKind, UnaryOp};
use zed_types::{
    FloatDomain, TypeArena, TypeId, TypeNode, extract_atoms, is_disjoint, is_subtype, without_atoms,
};

use crate::atom_bubble::merge_operand_atoms;
use crate::coll_ops::{CollectionOp, check_eq_finiteness, check_in_op};
use crate::diag::invalid_op_diag;
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::ops_num::{synth_float_arith, synth_int_pow};
use crate::repairs::DivZeroOrigin;

pub use crate::ops_num::{extract_float_domain, extract_int_domain};

/// Synthesizes the result type of a unary prefix expression (`-x`, `!x`).
pub fn synth_unary(
    env: &mut TypeEnv,
    interner: &Interner,
    op: UnaryOp,
    operand_ty: TypeId,
    span: Span,
) -> TypeId {
    let atoms = extract_atoms(&mut env.arena, operand_ty);
    let pure = without_atoms(&mut env.arena, operand_ty);
    if pure == env.arena.never {
        return atoms;
    }
    let result = match op {
        UnaryOp::Not => {
            if is_subtype(&env.arena, pure, env.arena.bool_ty).unwrap_or(false) {
                if pure == env.arena.bool_true {
                    env.arena.bool_false
                } else if pure == env.arena.bool_false {
                    env.arena.bool_true
                } else {
                    env.arena.bool_ty
                }
            } else {
                let d = invalid_op_diag(
                    &env.arena,
                    interner,
                    span,
                    "!",
                    &[pure],
                    "logical `!` requires `bool`",
                );
                push_constrained_diag(env, interner, d);
                env.arena.bool_ty
            }
        }
        UnaryOp::Neg => synth_neg(env, interner, pure, span),
    };
    if atoms == env.arena.never {
        result
    } else {
        env.arena.union([result, atoms])
    }
}

fn synth_neg(env: &mut TypeEnv, interner: &Interner, pure: TypeId, span: Span) -> TypeId {
    if let Some(dom) = extract_int_domain(&env.arena, pure) {
        let neg_iv = dom.interval().neg();
        let neg_cong = dom.congruence().neg();
        return match IntDomain::reduce(neg_iv, neg_cong, None) {
            Some(d) => env.arena.int_domain(d),
            None => env.arena.int_ty,
        };
    }
    if let Some(fd) = extract_float_domain(&env.arena, pure) {
        let neg_fd = match fd {
            FloatDomain::F64(iv) => FloatDomain::F64(iv.neg()),
            FloatDomain::F32(iv) => FloatDomain::F32(iv.neg()),
            FloatDomain::F16(iv) => FloatDomain::F16(iv.neg()),
            FloatDomain::Bf16(iv) => FloatDomain::Bf16(iv.neg()),
        };
        return env.arena.float(neg_fd);
    }
    if is_subtype(&env.arena, pure, env.arena.rat_ty).unwrap_or(false) {
        return env.arena.rat_ty;
    }
    let d = invalid_op_diag(
        &env.arena,
        interner,
        span,
        "-",
        &[pure],
        "unary `-` requires a numeric operand (`int`, `rat`, or float)",
    );
    push_constrained_diag(env, interner, d);
    env.arena.never
}

/// Binary operator inputs packed to keep operator transfer signatures compact.
#[derive(Clone, Copy, Debug)]
pub struct BinOpInput {
    /// Expression handle of the binary operation.
    pub expr_id: ExprId,
    /// Binary operator kind.
    pub op: BinOp,
    /// Synthesized left operand type.
    pub lhs_ty: TypeId,
    /// Synthesized right operand type.
    pub rhs_ty: TypeId,
    /// Source span of the right operand (for `#divByZero` guard repairs).
    pub rhs_span: Span,
    /// Full binary expression span.
    pub span: Span,
}

/// Synthesizes the result type of a binary operator `lhs op rhs`, proving
/// division-by-zero safety statically whenever `rhs` is disjoint from `0`.
pub fn synth_binary(env: &mut TypeEnv, interner: &Interner, input: BinOpInput) -> TypeId {
    if matches!(input.op, BinOp::In | BinOp::NotIn) {
        return check_in_op(
            env,
            interner,
            input.expr_id,
            input.op == BinOp::NotIn,
            input.lhs_ty,
            input.rhs_ty,
            input.span,
        );
    }
    if matches!(input.op, BinOp::Eq | BinOp::Ne) {
        check_eq_finiteness(
            env,
            interner,
            input.op,
            input.lhs_ty,
            input.rhs_ty,
            input.span,
        );
        return env.arena.bool_ty;
    }
    let atoms_l = extract_atoms(&mut env.arena, input.lhs_ty);
    let atoms_r = extract_atoms(&mut env.arena, input.rhs_ty);
    let bubbled = if matches!(input.op, BinOp::And | BinOp::Or) {
        env.arena.union([atoms_l, atoms_r])
    } else {
        merge_operand_atoms(&mut env.arena, env.errs_sym, &[atoms_l, atoms_r])
    };
    let pure_l = without_atoms(&mut env.arena, input.lhs_ty);
    let pure_r = without_atoms(&mut env.arena, input.rhs_ty);
    if pure_l == env.arena.never || pure_r == env.arena.never {
        return bubbled;
    }
    let core = match input.op {
        BinOp::And | BinOp::Or => {
            synth_logical(env, interner, input.op, pure_l, pure_r, input.span)
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            synth_ordering(env, interner, input.op, pure_l, pure_r, input.span)
        }
        BinOp::Concat => synth_concat(env, interner, input.expr_id, pure_l, pure_r, input.span),
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Div
        | BinOp::IntDiv
        | BinOp::Mod
        | BinOp::Pow => synth_arith(env, interner, input, pure_l, pure_r),
        BinOp::In | BinOp::NotIn | BinOp::Eq | BinOp::Ne | BinOp::Reduce => env.arena.any,
    };
    if bubbled == env.arena.never {
        core
    } else {
        env.arena.union([core, bubbled])
    }
}

/// Validates a logical `&&` / `||` operand pair (shared by direct and short-circuit paths).
pub(crate) fn synth_logical(
    env: &mut TypeEnv,
    interner: &Interner,
    op: BinOp,
    lhs: TypeId,
    rhs: TypeId,
    span: Span,
) -> TypeId {
    let ok_l = is_subtype(&env.arena, lhs, env.arena.bool_ty).unwrap_or(false);
    let ok_r = is_subtype(&env.arena, rhs, env.arena.bool_ty).unwrap_or(false);
    if !ok_l || !ok_r {
        let d = invalid_op_diag(
            &env.arena,
            interner,
            span,
            op.as_str(),
            &[lhs, rhs],
            "logical operators require `bool` operands",
        );
        push_constrained_diag(env, interner, d);
    }
    env.arena.bool_ty
}

/// Synthesizes the type of a range expression `start..<end`, `start..=end`, or `start..`.
pub fn synth_range(
    env: &mut TypeEnv,
    interner: &Interner,
    start_ty: TypeId,
    kind: RangeKind,
    end_ty: Option<TypeId>,
    span: Span,
) -> TypeId {
    let pure_s = without_atoms(&mut env.arena, start_ty);
    let atoms_s = extract_atoms(&mut env.arena, start_ty);
    let (pure_e, atoms_e) = match end_ty {
        Some(et) => (
            without_atoms(&mut env.arena, et),
            extract_atoms(&mut env.arena, et),
        ),
        None => (env.arena.int_ty, env.arena.never),
    };
    let bubbled = merge_operand_atoms(&mut env.arena, env.errs_sym, &[atoms_s, atoms_e]);
    let elem = match (
        extract_int_domain(&env.arena, pure_s),
        end_ty.and_then(|_| extract_int_domain(&env.arena, pure_e)),
    ) {
        (Some(lo_dom), Some(hi_dom)) => {
            let lo = lo_dom.interval().lo().cloned().unwrap_or(Bound::NegInf);
            let raw_hi = hi_dom.interval().hi().cloned().unwrap_or(Bound::PosInf);
            let hi = match (kind, raw_hi) {
                (RangeKind::Below, Bound::Finite(v)) => Bound::Finite(v.sub(&Int::one())),
                (_, b) => b,
            };
            let iv = Interval::closed(lo, hi);
            if iv.is_empty() {
                env.arena.never
            } else {
                env.arena.int_interval(iv)
            }
        }
        (Some(lo_dom), None) if end_ty.is_none() => {
            let lo = lo_dom.interval().lo().cloned().unwrap_or(Bound::NegInf);
            env.arena.int_interval(Interval::closed(lo, Bound::PosInf))
        }
        _ => {
            let d = invalid_op_diag(
                &env.arena,
                interner,
                span,
                kind.as_str(),
                &[pure_s, pure_e],
                "range endpoints must be integers",
            );
            push_constrained_diag(env, interner, d);
            env.arena.int_ty
        }
    };
    let rng = if end_ty.is_some() {
        env.arena.finite_range(elem)
    } else {
        env.arena.range(elem)
    };
    if bubbled == env.arena.never {
        rng
    } else {
        env.arena.union([rng, bubbled])
    }
}

fn synth_ordering(
    env: &mut TypeEnv,
    interner: &Interner,
    op: BinOp,
    lhs: TypeId,
    rhs: TypeId,
    span: Span,
) -> TypeId {
    if !same_ordered_carrier(&env.arena, lhs, rhs) {
        let d = invalid_op_diag(
            &env.arena,
            interner,
            span,
            op.as_str(),
            &[lhs, rhs],
            "comparison operands must share a compatible ordered carrier",
        );
        push_constrained_diag(env, interner, d);
    }
    env.arena.bool_ty
}

fn same_ordered_carrier(arena: &TypeArena, lhs: TypeId, rhs: TypeId) -> bool {
    let both_sub = |target| {
        is_subtype(arena, lhs, target).unwrap_or(false)
            && is_subtype(arena, rhs, target).unwrap_or(false)
    };
    if both_sub(arena.int_ty)
        || both_sub(arena.rat_ty)
        || both_sub(arena.str_ty)
        || both_sub(arena.bytes_ty)
    {
        return true;
    }
    matches!(
        (extract_float_domain(arena, lhs), extract_float_domain(arena, rhs)),
        (Some(fa), Some(fb)) if fa.kind() == fb.kind()
    )
}

fn synth_concat(
    env: &mut TypeEnv,
    interner: &Interner,
    expr_id: ExprId,
    lhs: TypeId,
    rhs: TypeId,
    span: Span,
) -> TypeId {
    if is_subtype(&env.arena, lhs, env.arena.str_ty).unwrap_or(false)
        && is_subtype(&env.arena, rhs, env.arena.str_ty).unwrap_or(false)
    {
        return env.arena.str_ty;
    }
    if is_subtype(&env.arena, lhs, env.arena.bytes_ty).unwrap_or(false)
        && is_subtype(&env.arena, rhs, env.arena.bytes_ty).unwrap_or(false)
    {
        env.coll_ops.insert(expr_id, CollectionOp::BytesConcat);
        return env.arena.bytes_ty;
    }
    if let (Some((a, la)), Some((b, lb))) = (
        extract_array_shape(&mut env.arena, lhs),
        extract_array_shape(&mut env.arena, rhs),
    ) {
        let elem = env.arena.union([a, b]);
        env.coll_ops.insert(expr_id, CollectionOp::ArrayConcat);
        return match (la, lb) {
            (Some(da), Some(db)) => env.arena.array_len(elem, da.add(&db)),
            _ => env.arena.array(elem),
        };
    }
    let d = invalid_op_diag(
        &env.arena,
        interner,
        span,
        "++",
        &[lhs, rhs],
        "`++` requires two `Utf8String`, `Bytes`, or array operands",
    );
    push_constrained_diag(env, interner, d);
    env.arena.never
}

fn extract_array_shape(arena: &mut TypeArena, ty: TypeId) -> Option<(TypeId, Option<IntDomain>)> {
    let any_arr = arena.array(arena.any);
    if !is_subtype(arena, ty, any_arr).unwrap_or(false) {
        return None;
    }
    let mut stack = vec![ty];
    let mut elems: Vec<TypeId> = Vec::new();
    let mut len_dom: Option<Option<IntDomain>> = None;
    while let Some(cur) = stack.pop() {
        match arena.get(cur) {
            Some(TypeNode::Array { elem, len }) => {
                elems.push(*elem);
                len_dom = Some(match (len_dom, len) {
                    (None, l) => l.clone(),
                    (Some(Some(prev)), Some(next)) => Some(prev.join(next)),
                    _ => None,
                });
            }
            Some(TypeNode::Union(items)) => stack.extend(items.iter().copied()),
            Some(TypeNode::Diff(base, _)) => stack.push(*base),
            _ => {
                elems.push(arena.any);
                len_dom = Some(None);
            }
        }
    }
    let elem = arena.union(elems);
    Some((elem, len_dom.flatten()))
}

fn synth_arith(
    env: &mut TypeEnv,
    interner: &Interner,
    input: BinOpInput,
    lhs: TypeId,
    rhs: TypeId,
) -> TypeId {
    if is_subtype(&env.arena, lhs, env.arena.int_ty).unwrap_or(false)
        && is_subtype(&env.arena, rhs, env.arena.int_ty).unwrap_or(false)
    {
        return synth_int_arith(env, input, lhs, rhs);
    }
    if let (Some(fa), Some(fb)) = (
        extract_float_domain(&env.arena, lhs),
        extract_float_domain(&env.arena, rhs),
    ) && fa.kind() == fb.kind()
        && !matches!(input.op, BinOp::IntDiv | BinOp::Mod)
    {
        return env.arena.float(synth_float_arith(input.op, fa, fb));
    }
    if is_subtype(&env.arena, lhs, env.arena.rat_ty).unwrap_or(false)
        && is_subtype(&env.arena, rhs, env.arena.rat_ty).unwrap_or(false)
        && !matches!(input.op, BinOp::IntDiv | BinOp::Mod)
    {
        if matches!(input.op, BinOp::Div) {
            env.div_origins.insert(
                input.expr_id.0,
                DivZeroOrigin {
                    expr_span: input.span,
                    divisor_span: input.rhs_span,
                },
            );
            return env.arena.union([env.arena.rat_ty, env.div_by_zero_ty]);
        }
        return env.arena.rat_ty;
    }

    let d = invalid_op_diag(
        &env.arena,
        interner,
        input.span,
        input.op.as_str(),
        &[lhs, rhs],
        "arithmetic operands must share a compatible numeric carrier",
    );
    push_constrained_diag(env, interner, d);
    env.arena.never
}

fn synth_int_arith(env: &mut TypeEnv, input: BinOpInput, lhs: TypeId, rhs: TypeId) -> TypeId {
    let dl = extract_int_domain(&env.arena, lhs).unwrap_or_else(IntDomain::top);
    let dr = extract_int_domain(&env.arena, rhs).unwrap_or_else(IntDomain::top);
    match input.op {
        BinOp::Add => env.arena.int_domain(dl.add(&dr)),
        BinOp::Sub => env.arena.int_domain(dl.sub(&dr)),
        BinOp::Mul => env.arena.int_domain(dl.mul(&dr)),
        BinOp::Div | BinOp::IntDiv => {
            let zero_ty = env.arena.int_singleton(Int::zero());
            let proved_nonzero = is_disjoint(&env.arena, rhs, zero_ty).unwrap_or(false);
            let base = dl
                .div_euclid(&dr)
                .map_or(env.arena.never, |d| env.arena.int_domain(d));
            if proved_nonzero {
                base
            } else {
                env.div_origins.insert(
                    input.expr_id.0,
                    DivZeroOrigin {
                        expr_span: input.span,
                        divisor_span: input.rhs_span,
                    },
                );
                env.arena.union([base, env.div_by_zero_ty])
            }
        }
        BinOp::Mod => {
            let pos_iv = Interval::at_least(Int::one());
            let pos_ty = env.arena.int_interval(pos_iv.clone());
            let proved_pos = is_subtype(&env.arena, rhs, pos_ty).unwrap_or(false);
            let pos_dr = dr.interval().meet(&pos_iv);
            let base = if pos_dr.is_empty() {
                env.arena.never
            } else {
                let out_iv = dl.interval().rem_euclid(&pos_dr);
                IntDomain::reduce(out_iv, Congruence::top(), None)
                    .map_or(env.arena.never, |d| env.arena.int_domain(d))
            };
            if proved_pos {
                base
            } else {
                env.div_origins.insert(
                    input.expr_id.0,
                    DivZeroOrigin {
                        expr_span: input.span,
                        divisor_span: input.rhs_span,
                    },
                );
                env.arena.union([base, env.div_by_zero_ty])
            }
        }
        BinOp::Pow => {
            if let Some(exp) = dr
                .interval()
                .as_singleton()
                .and_then(Int::as_small)
                .and_then(|v| u32::try_from(v).ok())
            {
                env.arena.int_domain(dl.pow(exp))
            } else {
                synth_int_pow(env, dl.interval(), dr.interval())
            }
        }
        _ => env.arena.int_ty,
    }
}
