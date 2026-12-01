//! IEEE 754 NaN-safe floating-point comparison preimage narrowing for
//! [`crate::narrow`].
//!
//! Under IEEE 754, ordered comparisons (`<`, `<=`, `>`, `>=`) evaluate to
//! `false` whenever either operand is `NaN`. Negating `!(x < y)` therefore
//! corresponds to `(x >= y) || is_nan(x) || is_nan(y)` rather than total-order
//! `x >= y`: if the opposite operand may be `NaN`, no interval tightening is
//! sound, and otherwise `may_nan` on the narrowed operand must be preserved.

use zed_domains::preimage::{Guard, PreimageOutcome, narrow_float_cmp_const, narrow_guard};
use zed_domains::{
    CanonFloat, CmpOp, FloatInterval, FloatInterval16, FloatInterval32, FloatInterval64,
    FloatIntervalBf16, ScalarDomain, VarId,
};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64};
use zed_resolve::DefId;
use zed_syntax::ast::{AstArena, Expr, ExprId, UnaryOp};
use zed_types::FloatKind;

use crate::env::TypeEnv;
use crate::lit::parse_float_lexeme;
use crate::narrow::{
    apply_two_var_guard, flip_cmp, merge_narrowed_domain, negate_cmp, resolve_single_var,
};
use crate::narrow_arith::NarrowCtx;

#[derive(Clone, Copy)]
enum FloatDom {
    F64(FloatInterval64),
    F32(FloatInterval32),
    F16(FloatInterval16),
    Bf16(FloatIntervalBf16),
}

impl FloatDom {
    const fn from_scalar(dom: &ScalarDomain) -> Option<Self> {
        match *dom {
            ScalarDomain::Float64(iv) => Some(Self::F64(iv)),
            ScalarDomain::Float32(iv) => Some(Self::F32(iv)),
            ScalarDomain::Float16(iv) => Some(Self::F16(iv)),
            ScalarDomain::Bf16(iv) => Some(Self::Bf16(iv)),
            _ => None,
        }
    }

    const fn into_scalar(self) -> ScalarDomain {
        match self {
            Self::F64(iv) => ScalarDomain::float64(iv),
            Self::F32(iv) => ScalarDomain::float32(iv),
            Self::F16(iv) => ScalarDomain::float16(iv),
            Self::Bf16(iv) => ScalarDomain::bf16(iv),
        }
    }

    const fn may_nan(self) -> bool {
        match self {
            Self::F64(iv) => iv.may_nan(),
            Self::F32(iv) => iv.may_nan(),
            Self::F16(iv) => iv.may_nan(),
            Self::Bf16(iv) => iv.may_nan(),
        }
    }

    fn strip_nan(self) -> Self {
        match self {
            Self::F64(iv) => Self::F64(strip_nan(iv)),
            Self::F32(iv) => Self::F32(strip_nan(iv)),
            Self::F16(iv) => Self::F16(strip_nan(iv)),
            Self::Bf16(iv) => Self::Bf16(strip_nan(iv)),
        }
    }

    fn nan_only(self) -> Self {
        match self {
            Self::F64(_) => Self::F64(FloatInterval::nan_only()),
            Self::F32(_) => Self::F32(FloatInterval::nan_only()),
            Self::F16(_) => Self::F16(FloatInterval::nan_only()),
            Self::Bf16(_) => Self::Bf16(FloatInterval::nan_only()),
        }
    }

    fn with_nan(self) -> Self {
        match self {
            Self::F64(iv) => Self::F64(iv.join(FloatInterval::nan_only())),
            Self::F32(iv) => Self::F32(iv.join(FloatInterval::nan_only())),
            Self::F16(iv) => Self::F16(iv.join(FloatInterval::nan_only())),
            Self::Bf16(iv) => Self::Bf16(iv.join(FloatInterval::nan_only())),
        }
    }
}

/// Attempts NaN-safe float comparison narrowing for `lhs raw_op rhs == truthy`.
///
/// Returns `true` when the comparison was handled as a floating-point guard
/// (variable-vs-float-literal, float self-comparison, or two-variable float
/// comparison) and `false` to fall through to integer/boolean narrowing.
pub(crate) fn try_narrow_float_cmp(
    env: &mut TypeEnv,
    ctx: NarrowCtx<'_>,
    raw_op: CmpOp,
    truthy: bool,
    lhs: ExprId,
    rhs: ExprId,
) -> bool {
    if let (Some(def_id), Some(lit)) = (
        resolve_single_var(ctx.ast, ctx.resolved, lhs),
        eval_const_float_lit(ctx.ast, ctx.interner, rhs),
    ) {
        narrow_var_cmp_float_lit(env, def_id, raw_op, truthy, lit);
        return true;
    }
    if let (Some(lit), Some(def_id)) = (
        eval_const_float_lit(ctx.ast, ctx.interner, lhs),
        resolve_single_var(ctx.ast, ctx.resolved, rhs),
    ) {
        narrow_var_cmp_float_lit(env, def_id, flip_cmp(raw_op), truthy, lit);
        return true;
    }
    let (Some(x_def), Some(y_def)) = (
        resolve_single_var(ctx.ast, ctx.resolved, lhs),
        resolve_single_var(ctx.ast, ctx.resolved, rhs),
    ) else {
        return false;
    };
    let dx = env.scalar_domain(x_def);
    if x_def == y_def {
        let Some(fd) = FloatDom::from_scalar(&dx) else {
            return false;
        };
        narrow_float_self_cmp(env, x_def, fd, raw_op, truthy);
        return true;
    }
    let dy = env.scalar_domain(y_def);
    let fx = FloatDom::from_scalar(&dx);
    let fy = FloatDom::from_scalar(&dy);
    if fx.is_none() && fy.is_none() {
        return false;
    }
    narrow_float_two_var(env, x_def, y_def, fx, fy, raw_op, truthy);
    true
}

fn eval_const_float_lit(
    ast: &AstArena,
    interner: &Interner,
    mut id: ExprId,
) -> Option<(f64, FloatKind)> {
    let mut neg = false;
    loop {
        match ast.expr(id)? {
            Expr::Float(sym) => return parse_float_lexeme(interner.resolve(*sym)?, neg),
            Expr::Unary {
                op: UnaryOp::Neg,
                operand,
            } => {
                neg = !neg;
                id = *operand;
            }
            _ => return None,
        }
    }
}

fn narrow_var_cmp_float_lit(
    env: &mut TypeEnv,
    def_id: DefId,
    raw_op: CmpOp,
    truthy: bool,
    lit: (f64, FloatKind),
) {
    let (val, kind) = lit;
    let next = match (FloatDom::from_scalar(&env.scalar_domain(def_id)), kind) {
        (Some(FloatDom::F64(iv)), FloatKind::F64) => wrap_if_nonempty(
            narrow_iv_const(iv, raw_op, truthy, CanonF64::new(val)),
            ScalarDomain::float64,
        ),
        (Some(FloatDom::F32(iv)), FloatKind::F32) => wrap_if_nonempty(
            narrow_iv_const(iv, raw_op, truthy, CanonF32::new(val as f32)),
            ScalarDomain::float32,
        ),
        (Some(FloatDom::F16(iv)), FloatKind::F16) => wrap_if_nonempty(
            narrow_iv_const(iv, raw_op, truthy, CanonF16::from_f64(val)),
            ScalarDomain::float16,
        ),
        (Some(FloatDom::Bf16(iv)), FloatKind::Bf16) => wrap_if_nonempty(
            narrow_iv_const(iv, raw_op, truthy, CanonBf16::from_f64(val)),
            ScalarDomain::bf16,
        ),
        _ => return,
    };
    apply_single_float_outcome(env, def_id, next);
}

fn narrow_float_self_cmp(
    env: &mut TypeEnv,
    def_id: DefId,
    fd: FloatDom,
    raw_op: CmpOp,
    truthy: bool,
) {
    let next = match fd {
        FloatDom::F64(iv) => {
            wrap_if_nonempty(narrow_self_iv(iv, raw_op, truthy), ScalarDomain::float64)
        }
        FloatDom::F32(iv) => {
            wrap_if_nonempty(narrow_self_iv(iv, raw_op, truthy), ScalarDomain::float32)
        }
        FloatDom::F16(iv) => {
            wrap_if_nonempty(narrow_self_iv(iv, raw_op, truthy), ScalarDomain::float16)
        }
        FloatDom::Bf16(iv) => {
            wrap_if_nonempty(narrow_self_iv(iv, raw_op, truthy), ScalarDomain::bf16)
        }
    };
    apply_single_float_outcome(env, def_id, next);
}

fn narrow_float_two_var(
    env: &mut TypeEnv,
    x_def: DefId,
    y_def: DefId,
    fx: Option<FloatDom>,
    fy: Option<FloatDom>,
    raw_op: CmpOp,
    truthy: bool,
) {
    if truthy || matches!(raw_op, CmpOp::Eq | CmpOp::Ne) {
        let eff = if truthy { raw_op } else { negate_cmp(raw_op) };
        let g = Guard::VarCmpVar {
            x: VarId(0),
            op: eff,
            y: VarId(1),
        };
        apply_two_var_guard(env, x_def, y_def, g);
        return;
    }
    let (Some(a), Some(b)) = (fx, fy) else {
        // When either side is `Top` or an incompatible carrier, it may be `NaN`,
        // so negated ordered comparisons cannot soundly narrow either operand.
        return;
    };
    if std::mem::discriminant(&a) != std::mem::discriminant(&b) {
        return;
    }
    let guard = Guard::VarCmpVar {
        x: VarId(0),
        op: negate_cmp(raw_op),
        y: VarId(1),
    };
    let inputs = [a.strip_nan().into_scalar(), b.strip_nan().into_scalar()];
    let (ord_a, ord_b) = match narrow_guard(&inputs, &guard) {
        Ok(PreimageOutcome::Narrowed(doms)) if doms.len() == 2 => (
            FloatDom::from_scalar(&doms[0]),
            FloatDom::from_scalar(&doms[1]),
        ),
        _ => (None, None),
    };
    let next_a = restore_nan_operand(a, ord_a, b.may_nan());
    let next_b = restore_nan_operand(b, ord_b, a.may_nan());
    match (next_a, next_b) {
        (Some(na), Some(nb)) => {
            merge_narrowed_domain(env, x_def, na.into_scalar());
            merge_narrowed_domain(env, y_def, nb.into_scalar());
        }
        _ => {
            env.set_narrowed(x_def, env.arena.never);
            env.set_narrowed(y_def, env.arena.never);
            env.mark_unreachable();
        }
    }
}

fn restore_nan_operand(
    orig: FloatDom,
    ord: Option<FloatDom>,
    other_may_nan: bool,
) -> Option<FloatDom> {
    if other_may_nan {
        return Some(orig);
    }
    let Some(narrowed) = ord else {
        return orig.may_nan().then(|| orig.nan_only());
    };
    Some(if orig.may_nan() {
        narrowed.with_nan()
    } else {
        narrowed
    })
}

fn narrow_iv_const<F: CanonFloat>(
    iv: FloatInterval<F>,
    raw_op: CmpOp,
    truthy: bool,
    rhs: F,
) -> FloatInterval<F> {
    if truthy || matches!(raw_op, CmpOp::Eq | CmpOp::Ne) {
        let eff = if truthy { raw_op } else { negate_cmp(raw_op) };
        return narrow_float_cmp_const(iv, eff, rhs);
    }
    let ord = narrow_float_cmp_const(strip_nan(iv), negate_cmp(raw_op), rhs);
    if iv.may_nan() {
        ord.join(FloatInterval::nan_only())
    } else {
        ord
    }
}

fn narrow_self_iv<F: CanonFloat>(
    iv: FloatInterval<F>,
    raw_op: CmpOp,
    truthy: bool,
) -> FloatInterval<F> {
    match (raw_op, truthy) {
        (CmpOp::Eq | CmpOp::Le | CmpOp::Ge, true) | (CmpOp::Ne, false) => strip_nan(iv),
        (CmpOp::Ne, true) | (CmpOp::Eq | CmpOp::Le | CmpOp::Ge, false) => {
            if iv.may_nan() {
                FloatInterval::nan_only()
            } else {
                FloatInterval::empty()
            }
        }
        (CmpOp::Lt | CmpOp::Gt, true) => FloatInterval::empty(),
        (CmpOp::Lt | CmpOp::Gt, false) => iv,
    }
}

fn apply_single_float_outcome(env: &mut TypeEnv, def_id: DefId, next: Option<ScalarDomain>) {
    match next {
        Some(dom) => merge_narrowed_domain(env, def_id, dom),
        None => {
            env.set_narrowed(def_id, env.arena.never);
            env.mark_unreachable();
        }
    }
}

fn wrap_if_nonempty<F: CanonFloat>(
    iv: FloatInterval<F>,
    wrap: fn(FloatInterval<F>) -> ScalarDomain,
) -> Option<ScalarDomain> {
    (!iv.is_empty()).then(|| wrap(iv))
}

fn strip_nan<F: CanonFloat>(iv: FloatInterval<F>) -> FloatInterval<F> {
    match iv.bounds() {
        Some((lo, hi)) => FloatInterval::closed(lo, hi, false),
        None => FloatInterval::empty(),
    }
}
