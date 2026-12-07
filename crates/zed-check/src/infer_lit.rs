//! Bidirectional polymorphic numeric literal checking (`design/04-02 §2.2`):
//! exact integer-to-float/rational adoption under expected types and
//! `E_INEXACT_LITERAL` diagnostics for non-exact integer-in-float literals.

use std::cmp::Ordering;

use zed_diag::DiagDoc;
use zed_intern::SymId;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::{
    Carrier, FloatDomain, FloatKind, TypeArena, TypeId, TypeNode, is_subtype, without_atoms,
};

use crate::env::TypeEnv;
use crate::infer::{CheckInputs, CheckMode, record};
use crate::lit::{
    float_singleton_domain, parse_float_singleton, parse_int_lexeme, round_decimal_float,
    round_int_float, split_float_suffix,
};

/// Diagnostic code emitted when an integer literal in a floating-point context
/// cannot be represented exactly in the target IEEE-754 format.
pub const E_INEXACT_LITERAL: &str = "E_INEXACT_LITERAL";

const FLOAT_KINDS_PREF: [FloatKind; 4] = [
    FloatKind::F64,
    FloatKind::F32,
    FloatKind::F16,
    FloatKind::Bf16,
];

/// Synthesizes or bidirectionally checks an integer literal (`Expr::Int`).
pub(crate) fn check_int_lit(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    sym: SymId,
    mode: CheckMode,
    span: Span,
) -> TypeId {
    check_int_lit_signed(env, inputs, sym, false, mode, span)
}

/// Synthesizes or bidirectionally checks a floating-point literal (`Expr::Float`).
pub(crate) fn check_float_lit(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    sym: SymId,
    mode: CheckMode,
) -> TypeId {
    check_float_lit_signed(env, inputs, sym, false, mode)
}

/// Handles unary negation of a numeric literal under `CheckMode::Check(expected)`
/// so `-1` in `f64`/`rat` and `-0.5` in `rat`/`f32` adopt the expected carrier.
pub(crate) fn try_enter_neg_lit(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: (ExprId, ExprId, CheckMode, Span),
    vals: &mut Vec<TypeId>,
) -> bool {
    let (id, operand, mode, span) = site;
    let CheckMode::Check(expected) = mode else {
        return false;
    };
    let (default_ty, adopted) = match inputs.ast.expr(operand) {
        Some(Expr::Int(sym)) => {
            let Some(v) = inputs
                .interner
                .resolve(*sym)
                .and_then(|s| parse_int_lexeme(s, true))
            else {
                return false;
            };
            let def = env.arena.int_singleton(v);
            if is_subtype(&env.arena, def, expected).unwrap_or(false) {
                return false;
            }
            (
                def,
                check_int_lit_signed(env, inputs, *sym, true, mode, span),
            )
        }
        Some(Expr::Float(sym)) => {
            let Some(def) = inputs
                .interner
                .resolve(*sym)
                .and_then(|s| parse_float_singleton(&mut env.arena, s, true))
            else {
                return false;
            };
            if is_subtype(&env.arena, def, expected).unwrap_or(false) {
                return false;
            }
            (def, check_float_lit_signed(env, inputs, *sym, true, mode))
        }
        _ => return false,
    };
    if adopted == default_ty {
        return false;
    }
    let op_ty = operand_ty_for_neg(&mut env.arena, adopted);
    env.set_expr_type(operand, op_ty);
    record(env, id, adopted, vals);
    true
}

/// Computes the positive literal operand type corresponding to a bidirectionally
/// adopted negated literal (`-1`, `-0.5`, `-0.0`), flipping the sign bit on
/// floating-point singletons while leaving non-float carriers (`rat`, `never`)
/// unchanged.
fn operand_ty_for_neg(arena: &mut TypeArena, adopted: TypeId) -> TypeId {
    let Some(TypeNode::Float(dom)) = arena.get(adopted) else {
        return adopted;
    };
    let pos = match *dom {
        FloatDomain::F16(iv) => FloatDomain::F16(iv.neg()),
        FloatDomain::Bf16(iv) => FloatDomain::Bf16(iv.neg()),
        FloatDomain::F32(iv) => FloatDomain::F32(iv.neg()),
        FloatDomain::F64(iv) => FloatDomain::F64(iv.neg()),
    };
    arena.float(pos)
}

fn check_int_lit_signed(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    sym: SymId,
    neg: bool,
    mode: CheckMode,
    span: Span,
) -> TypeId {
    let Some(val) = inputs
        .interner
        .resolve(sym)
        .and_then(|raw| parse_int_lexeme(raw, neg))
    else {
        return env.arena.int_ty;
    };
    let default_ty = env.arena.int_singleton(val.clone());
    let CheckMode::Check(expected) = mode else {
        return default_ty;
    };
    if is_subtype(&env.arena, default_ty, expected).unwrap_or(false) {
        return default_ty;
    }
    let exp_pure = without_atoms(&mut env.arena, expected);
    let carriers = env.arena.carriers(exp_pure);
    if carriers.contains(Carrier::Int) {
        return default_ty;
    }
    if carriers.contains(Carrier::Rat)
        && is_subtype(&env.arena, env.arena.rat_ty, expected).unwrap_or(false)
    {
        return env.arena.rat_ty;
    }
    adopt_int_in_float(env, &val, expected, exp_pure, span).unwrap_or(default_ty)
}

fn adopt_int_in_float(
    env: &mut TypeEnv,
    val: &Int,
    expected: TypeId,
    exp_pure: TypeId,
    span: Span,
) -> Option<TypeId> {
    let carriers = env.arena.carriers(exp_pure);
    let mut first_kind: Option<FloatKind> = None;
    let mut exact_fallback: Option<TypeId> = None;
    for kind in FLOAT_KINDS_PREF {
        if !carriers.contains(kind.carrier()) {
            continue;
        }
        if first_kind.is_none() {
            first_kind = Some(kind);
        }
        if let Some(f) = int_exact_in_float(val, kind) {
            let cand = env.arena.float(float_singleton_domain(f, kind));
            if is_subtype(&env.arena, cand, expected).unwrap_or(false) {
                return Some(cand);
            }
            if exact_fallback.is_none() {
                exact_fallback = Some(cand);
            }
        }
    }
    if exact_fallback.is_some() {
        return exact_fallback;
    }
    let kind = first_kind?;
    emit_inexact_int_literal_diag(env, val, kind, span);
    Some(env.arena.never)
}

fn check_float_lit_signed(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    sym: SymId,
    neg: bool,
    mode: CheckMode,
) -> TypeId {
    let Some(raw) = inputs.interner.resolve(sym) else {
        return env.arena.f64_ty;
    };
    let default_ty = parse_float_singleton(&mut env.arena, raw, neg).unwrap_or(env.arena.f64_ty);
    let CheckMode::Check(expected) = mode else {
        return default_ty;
    };
    if is_subtype(&env.arena, default_ty, expected).unwrap_or(false) {
        return default_ty;
    }
    let clean = raw.replace('_', "");
    let (num_str, explicit_suffix) = split_float_suffix(&clean);
    if explicit_suffix.is_some() {
        return default_ty;
    }
    let exp_pure = without_atoms(&mut env.arena, expected);
    let carriers = env.arena.carriers(exp_pure);
    if carriers.contains(Carrier::Rat)
        && is_subtype(&env.arena, env.arena.rat_ty, expected).unwrap_or(false)
    {
        return env.arena.rat_ty;
    }
    for kind in [FloatKind::F32, FloatKind::F16, FloatKind::Bf16] {
        if !carriers.contains(kind.carrier()) {
            continue;
        }
        if let Some(v) = round_decimal_float(num_str, neg, kind) {
            let cand = env.arena.float(float_singleton_domain(v, kind));
            if is_subtype(&env.arena, cand, expected).unwrap_or(false) {
                return cand;
            }
        }
    }
    default_ty
}

fn int_exact_in_float(val: &Int, kind: FloatKind) -> Option<f64> {
    let rounded = round_int_float(val, kind);
    if !rounded.is_finite() {
        return None;
    }
    let exact = Rat::new(val.clone(), Int::one()).ok()?;
    (exact.cmp_f64(rounded) == Some(Ordering::Equal)).then_some(rounded)
}

fn emit_inexact_int_literal_diag(env: &mut TypeEnv, val: &Int, kind: FloatKind, span: Span) {
    let kname = kind.name();
    let nearest = round_int_float(val, kind);
    let nearest_desc = if nearest.is_finite() {
        format!("{nearest:.0}")
    } else {
        format!("finite {kname} range")
    };
    let mut diag = DiagDoc::error(
        E_INEXACT_LITERAL,
        span,
        format!("integer literal `{val}` is not exactly representable in `{kname}`"),
    );
    diag.notes.push(format!(
        "repair options: (1) use `int`, (2) use `rat`, (3) round explicitly to nearest representable value (`{nearest_desc}`), or (4) convert with `{kname}({val})` with explicit `inexact()`"
    ));
    env.push_diag(diag);
}
