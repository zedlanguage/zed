//! Exact numeric literal lexeme parsers and constant bound evaluators shared
//! across type lowering, occurrence narrowing, and expression synthesis.

use std::cmp::Ordering;

use zed_domains::{
    Bound, CanonFloat, FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16,
    Interval,
};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int, Rat};
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, UnaryOp};
use zed_types::{FloatDomain, FloatKind, TypeArena, TypeId};

mod range;

pub use self::range::seed_const_bind_defs;
pub(crate) use self::range::{
    ConstRangeVal, RangeSpec, eval_const_bound, lower_range_refinement, singleton_const_from_env,
};

/// Validates and lowers a bounded morphism arrow `L .. U -> R` into
/// `TypeNode::Morphism { guarantee: L, permission: U, val: R, finite: false }`.
pub(crate) fn lower_bounded_arrow(
    env: &mut crate::env::TypeEnv,
    interner: &Interner,
    lower: TypeId,
    upper: TypeId,
    ret: TypeId,
    span: zed_span::Span,
) -> TypeId {
    if upper != env.arena.any {
        crate::coll_ops::check_annotation_key_type(env, interner, upper, span);
    }
    if zed_types::is_subtype(&env.arena, lower, upper).unwrap_or(false) {
        env.arena.bounded_morphism(lower, upper, ret, false)
    } else {
        env.push_diag(zed_diag::DiagDoc::error(
            crate::diag::E_INVALID_RANGE,
            span,
            "bounded morphism lower domain bound must be a subtype of upper domain bound",
        ));
        env.arena.never
    }
}

/// Evaluates a constant integer literal expression (including unary `-`).
#[must_use]
pub fn eval_const_int(ast: &AstArena, interner: &Interner, mut id: ExprId) -> Option<Int> {
    let mut neg = false;
    loop {
        match ast.expr(id)? {
            Expr::Int(sym) => return parse_int_lexeme(interner.resolve(*sym)?, neg),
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

/// Evaluates a constant float or integer literal expression to `f64` (including unary `-`).
#[must_use]
pub fn eval_const_f64(ast: &AstArena, interner: &Interner, mut id: ExprId) -> Option<f64> {
    let mut neg = false;
    loop {
        match ast.expr(id)? {
            Expr::Float(sym) => {
                let (val, _) = parse_float_lexeme(interner.resolve(*sym)?, neg)?;
                return Some(val);
            }
            Expr::Int(sym) => {
                let text = interner.resolve(*sym)?.replace('_', "");
                let v: f64 = text.parse().ok()?;
                return Some(if neg { -v } else { v });
            }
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

/// Parses a Zed integer literal lexeme (decimal, `0x`, `0o`, `0b`, with `_`
/// separators) into an exact unbounded [`Int`].
#[must_use]
pub fn parse_int_lexeme(raw: &str, neg: bool) -> Option<Int> {
    let clean = raw.replace('_', "");
    let (digits, radix) = if let Some(h) = clean
        .strip_prefix("0x")
        .or_else(|| clean.strip_prefix("0X"))
    {
        (h, 16u32)
    } else if let Some(b) = clean
        .strip_prefix("0b")
        .or_else(|| clean.strip_prefix("0B"))
    {
        (b, 2u32)
    } else if let Some(o) = clean
        .strip_prefix("0o")
        .or_else(|| clean.strip_prefix("0O"))
    {
        (o, 8u32)
    } else {
        (clean.as_str(), 10u32)
    };
    if digits.is_empty() {
        return None;
    }
    if let Ok(v) = u64::from_str_radix(digits, radix) {
        let val = Int::from(v);
        return Some(if neg { val.neg() } else { val });
    }
    let base = Int::from(i64::from(radix));
    let mut acc = Int::zero();
    for ch in digits.chars() {
        let d = ch.to_digit(radix)?;
        acc = acc.mul(&base).add(&Int::from(i64::from(d)));
    }
    Some(if neg { acc.neg() } else { acc })
}

/// Splits an optional precision suffix (`bf16`, `f16`, `f32`, `f64`) off a
/// cleaned floating-point literal lexeme.
pub(crate) fn split_float_suffix(clean: &str) -> (&str, Option<FloatKind>) {
    if let Some(s) = clean.strip_suffix("bf16") {
        (s, Some(FloatKind::Bf16))
    } else if let Some(s) = clean.strip_suffix("f16") {
        (s, Some(FloatKind::F16))
    } else if let Some(s) = clean.strip_suffix("f32") {
        (s, Some(FloatKind::F32))
    } else if let Some(s) = clean.strip_suffix("f64") {
        (s, Some(FloatKind::F64))
    } else {
        (clean, None)
    }
}

/// Parses a Zed floating-point literal lexeme (`1.5`, `1.5f32`, `1.5f16`,
/// `1.5bf16`, `1.5f64`) with single IEEE-754 rounding directly to its target
/// format, returning `(rounded_f64, FloatKind)`.
#[must_use]
pub fn parse_float_lexeme(raw: &str, neg: bool) -> Option<(f64, FloatKind)> {
    let clean = raw.replace('_', "");
    let (num_str, explicit) = split_float_suffix(&clean);
    let kind = explicit.unwrap_or(FloatKind::F64);
    let v = round_decimal_float(num_str, neg, kind)?;
    Some((v, kind))
}

/// Builds a singleton [`FloatDomain`] for `v` at precision `kind`.
pub(crate) fn float_singleton_domain(v: f64, kind: FloatKind) -> FloatDomain {
    match kind {
        FloatKind::F64 => FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(v))),
        FloatKind::F32 => FloatDomain::F32(FloatInterval32::singleton(CanonF32::new(v as f32))),
        FloatKind::F16 => FloatDomain::F16(FloatInterval16::singleton(CanonF16::from_f64(v))),
        FloatKind::Bf16 => FloatDomain::Bf16(FloatIntervalBf16::singleton(CanonBf16::from_f64(v))),
    }
}

/// Interns a singleton float literal type with exact precision suffix handling.
#[must_use]
pub fn parse_float_singleton(arena: &mut TypeArena, raw: &str, neg: bool) -> Option<TypeId> {
    let (v, kind) = parse_float_lexeme(raw, neg)?;
    Some(arena.float(float_singleton_domain(v, kind)))
}

/// Interns the semantic acceptance type of a floating-point `match` literal
/// pattern under IEEE surface equality (`==`):
/// - `0.0` and `-0.0` both cover `[-0.0, +0.0]` (`{-0.0, +0.0}`), since `-0.0 == +0.0`.
/// - `NaN` covers nothing (`never`), since `NaN == x` is always `false`.
/// - All other values cover their exact singleton.
#[must_use]
pub fn parse_float_pat_type(arena: &mut TypeArena, raw: &str, neg: bool) -> Option<TypeId> {
    let (v, kind) = parse_float_lexeme(raw, neg)?;
    if v.is_nan() {
        return Some(arena.never);
    }
    let dom = match kind {
        FloatKind::F64 => {
            let c = CanonF64::new(v);
            if c.get() == 0.0 {
                FloatDomain::F64(FloatInterval64::closed(
                    CanonF64::new(-0.0),
                    CanonF64::new(0.0),
                    false,
                ))
            } else {
                FloatDomain::F64(FloatInterval64::singleton(c))
            }
        }
        FloatKind::F32 => {
            let c = CanonF32::new(v as f32);
            if c.get() == 0.0 {
                FloatDomain::F32(FloatInterval32::closed(
                    CanonF32::new(-0.0_f32),
                    CanonF32::new(0.0_f32),
                    false,
                ))
            } else {
                FloatDomain::F32(FloatInterval32::singleton(c))
            }
        }
        FloatKind::F16 => {
            let c = CanonF16::from_f64(v);
            if c.to_f64() == 0.0 {
                FloatDomain::F16(FloatInterval16::closed(
                    CanonF16::from_f64(-0.0),
                    CanonF16::from_f64(0.0),
                    false,
                ))
            } else {
                FloatDomain::F16(FloatInterval16::singleton(c))
            }
        }
        FloatKind::Bf16 => {
            let c = CanonBf16::from_f64(v);
            if c.to_f64() == 0.0 {
                FloatDomain::Bf16(FloatIntervalBf16::closed(
                    CanonBf16::from_f64(-0.0),
                    CanonBf16::from_f64(0.0),
                    false,
                ))
            } else {
                FloatDomain::Bf16(FloatIntervalBf16::singleton(c))
            }
        }
    };
    Some(arena.float(dom))
}

/// Maps every built-in primitive and fixed-width refined integer name to its
/// canonical [`TypeId`].
#[must_use]
pub fn lower_builtin_type_name(arena: &mut TypeArena, name: &str) -> Option<TypeId> {
    match name {
        "int" => Some(arena.int_ty),
        "rat" => Some(arena.rat_ty),
        "f16" => Some(arena.f16_ty),
        "bf16" => Some(arena.bf16_ty),
        "f32" => Some(arena.f32_ty),
        "f64" => Some(arena.f64_ty),
        "bool" => Some(arena.bool_ty),
        "Utf8String" | "String" => Some(arena.str_ty),
        "Bytes" => Some(arena.bytes_ty),
        "Unit" => Some(arena.unit),
        "Never" | "never" => Some(arena.never),
        "Any" | "any" => Some(arena.any),
        "NaN" => {
            let n16 = arena.float(FloatDomain::F16(FloatInterval16::nan_only()));
            let nb16 = arena.float(FloatDomain::Bf16(FloatIntervalBf16::nan_only()));
            let n32 = arena.float(FloatDomain::F32(FloatInterval32::nan_only()));
            let n64 = arena.float(FloatDomain::F64(FloatInterval64::nan_only()));
            Some(arena.union([n16, nb16, n32, n64]))
        }
        "Float" => Some(arena.union([arena.f16_ty, arena.bf16_ty, arena.f32_ty, arena.f64_ty])),
        "Num" => Some(arena.union([
            arena.int_ty,
            arena.rat_ty,
            arena.f16_ty,
            arena.bf16_ty,
            arena.f32_ty,
            arena.f64_ty,
        ])),
        "u8" => Some(arena.int_interval(Interval::from_i64(0, i64::from(u8::MAX)))),
        "u16" => Some(arena.int_interval(Interval::from_i64(0, i64::from(u16::MAX)))),
        "u32" => Some(arena.int_interval(Interval::from_i64(0, i64::from(u32::MAX)))),
        "u64" => Some(arena.int_interval(Interval::closed(
            Bound::Finite(Int::zero()),
            Bound::Finite(Int::from(u64::MAX)),
        ))),
        "i8" => {
            Some(arena.int_interval(Interval::from_i64(i64::from(i8::MIN), i64::from(i8::MAX))))
        }
        "i16" => {
            Some(arena.int_interval(Interval::from_i64(i64::from(i16::MIN), i64::from(i16::MAX))))
        }
        "i32" => {
            Some(arena.int_interval(Interval::from_i64(i64::from(i32::MIN), i64::from(i32::MAX))))
        }
        "i64" => Some(arena.int_interval(Interval::from_i64(i64::MIN, i64::MAX))),
        _ => None,
    }
}

/// Decodes a raw Zed string literal token (`"..."` or `"""..."""`), applying
/// canonical triple-string dedent (`design/02-01 §6.2`) before escape decoding (`§6.3`).
#[must_use]
pub fn unescape_string_lit(raw: &str) -> Option<String> {
    zed_syntax::decode_string_literal(raw)
}

/// Parses a Zed rational literal token (`3r`, `0.5r`, `1_000.25r`) into an exact [`Rat`].
#[must_use]
pub fn parse_rat_lit(raw: &str) -> Option<Rat> {
    let trimmed = raw.strip_suffix('r').unwrap_or(raw).replace('_', "");
    let (neg, body) = match trimmed.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, trimmed.as_str()),
    };
    if let Some((whole, frac)) = body.split_once('.') {
        let mut combined = String::with_capacity(whole.len() + frac.len());
        combined.push_str(whole);
        combined.push_str(frac);
        let num = parse_int_lexeme(&combined, neg)?;
        let mut den = Int::one();
        let ten = Int::from(10);
        for _ in 0..frac.len() {
            den = den.mul(&ten);
        }
        Rat::new(num, den).ok()
    } else {
        let num = parse_int_lexeme(body, neg)?;
        Rat::new(num, Int::one()).ok()
    }
}

/// Rounds `value` to IEEE-754 `kind` (`f64`, `f32`, `f16`, or `bf16`).
pub(crate) fn round_float(value: f64, kind: FloatKind) -> f64 {
    match kind {
        FloatKind::F64 => CanonF64::new(value).to_f64(),
        FloatKind::F32 => CanonF32::new(value as f32).to_f64(),
        FloatKind::F16 => CanonF16::from_f64(value).to_f64(),
        FloatKind::Bf16 => CanonBf16::from_f64(value).to_f64(),
    }
}

/// Applies Boldo-Melquiond 53-bit round-to-odd adjustment so rounding a real
/// value `r` (whose nearest `f64` is `nearest` with `exact_ord = cmp(r, nearest)`)
/// to `f32`, `f16`, or `bf16` performs a single exact IEEE-754 rounding.
fn round_real_once(nearest: f64, exact_ord: Ordering, kind: FloatKind) -> f64 {
    if kind == FloatKind::F64 || exact_ord == Ordering::Equal || !nearest.is_finite() {
        return round_float(nearest, kind);
    }
    let ro = if nearest == 0.0 {
        if exact_ord == Ordering::Greater {
            f64::from_bits(1)
        } else {
            f64::from_bits((1u64 << 63) | 1)
        }
    } else if (nearest.to_bits() & 1) == 1 {
        nearest
    } else if exact_ord == Ordering::Greater {
        nearest.next_up()
    } else {
        nearest.next_down()
    };
    round_float(ro, kind)
}

/// Converts an exact unbounded integer `n` to IEEE-754 `kind` with a single
/// rounding (eliminating `f64` double-rounding for `f32`, `f16`, and `bf16`).
pub(crate) fn round_int_float(n: &Int, kind: FloatKind) -> f64 {
    if let Some(v) = n.to_i128() {
        let nearest = v as f64;
        if kind == FloatKind::F64 {
            return round_float(nearest, kind);
        }
        const TWO_POW_127: f64 = 170_141_183_460_469_231_731_687_303_715_884_105_728.0;
        let exact_ord = if nearest >= TWO_POW_127 {
            Ordering::Less
        } else {
            v.cmp(&(nearest as i128))
        };
        return round_real_once(nearest, exact_ord, kind);
    }
    let inf = if n.is_negative() {
        f64::NEG_INFINITY
    } else {
        f64::INFINITY
    };
    if n.bit_len() > 1024 {
        return round_float(inf, kind);
    }
    let nearest = n.to_string().parse::<f64>().unwrap_or(inf);
    if kind == FloatKind::F64 || !nearest.is_finite() || (nearest.to_bits() & 1) == 1 {
        return round_float(nearest, kind);
    }
    let exact_ord = Rat::new(n.clone(), Int::one())
        .ok()
        .and_then(|r| r.cmp_f64(nearest))
        .unwrap_or(Ordering::Equal);
    round_real_once(nearest, exact_ord, kind)
}

/// Parses a suffix-free decimal float literal `num_str` and rounds it once
/// directly to IEEE-754 `kind`.
pub(crate) fn round_decimal_float(num_str: &str, neg: bool, kind: FloatKind) -> Option<f64> {
    let parsed: f64 = num_str.parse().ok()?;
    let nearest = if neg { -parsed } else { parsed };
    if kind == FloatKind::F64 || !nearest.is_finite() {
        return Some(round_float(nearest, kind));
    }
    let (sign_neg, unsigned) = if let Some(rest) = num_str.strip_prefix('-') {
        (!neg, rest)
    } else if let Some(rest) = num_str.strip_prefix('+') {
        (neg, rest)
    } else {
        (neg, num_str)
    };
    if nearest == 0.0 {
        let ord = if !decimal_has_nonzero_mantissa(unsigned) {
            Ordering::Equal
        } else if sign_neg {
            Ordering::Less
        } else {
            Ordering::Greater
        };
        return Some(round_real_once(nearest, ord, kind));
    }
    if (nearest.to_bits() & 1) == 1 {
        return Some(round_float(nearest, kind));
    }
    let exact_ord = cmp_decimal_to_f64(unsigned, sign_neg, nearest)?;
    Some(round_real_once(nearest, exact_ord, kind))
}

fn decimal_has_nonzero_mantissa(unsigned: &str) -> bool {
    let mantissa = unsigned.split(['e', 'E']).next().unwrap_or(unsigned);
    mantissa.bytes().any(|b| matches!(b, b'1'..=b'9'))
}

fn cmp_decimal_to_f64(unsigned: &str, sign_neg: bool, nearest: f64) -> Option<Ordering> {
    const MAX_FRAC_DEC: i64 = 1074;
    let (mantissa, exp_opt) = match unsigned.find(['e', 'E']) {
        Some(idx) => (&unsigned[..idx], Some(&unsigned[idx + 1..])),
        None => (unsigned, None),
    };
    let exp10: i64 = match exp_opt {
        Some(e) => e.parse().ok()?,
        None => 0,
    };
    let (whole, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let mut digits = Vec::with_capacity(whole.len() + frac.len());
    for b in whole.bytes().chain(frac.bytes()) {
        if !digits.is_empty() || b != b'0' {
            digits.push(b);
        }
    }
    let mut raw_exp = exp10.checked_sub(i64::try_from(frac.len()).ok()?)?;
    while digits.last() == Some(&b'0') {
        digits.pop();
        raw_exp = raw_exp.saturating_add(1);
    }
    let mut has_sticky = false;
    if raw_exp < -MAX_FRAC_DEC {
        let drop = usize::try_from(-MAX_FRAC_DEC - raw_exp).unwrap_or(usize::MAX);
        has_sticky = true;
        digits.truncate(digits.len().saturating_sub(drop));
        raw_exp = -MAX_FRAC_DEC;
    }
    let num = parse_int_lexeme(std::str::from_utf8(&digits).ok()?, sign_neg)?;
    let pow10 = Int::from(10)
        .pow_checked(&Int::from(raw_exp.unsigned_abs()), 1 << 16)
        .ok()?;
    let rat = if raw_exp >= 0 {
        Rat::new(num.mul(&pow10), Int::one()).ok()?
    } else {
        Rat::new(num, pow10).ok()?
    };
    let base_ord = rat.cmp_f64(nearest)?;
    let sticky_ord = if sign_neg {
        Ordering::Less
    } else {
        Ordering::Greater
    };
    Some(if has_sticky && base_ord == Ordering::Equal {
        sticky_ord
    } else {
        base_ord
    })
}

/// Evaluates a constant floating-point binary operation rounded in format `kind`.
pub(crate) fn eval_float_bin(op: BinOp, fa: f64, fb: f64, kind: FloatKind) -> Option<f64> {
    let raw = match (kind, op) {
        (FloatKind::F32, BinOp::Add) => f64::from(fa as f32 + fb as f32),
        (FloatKind::F32, BinOp::Sub) => f64::from(fa as f32 - fb as f32),
        (FloatKind::F32, BinOp::Mul) => f64::from(fa as f32 * fb as f32),
        (FloatKind::F32, BinOp::Div) => f64::from(fa as f32 / fb as f32),
        (_, BinOp::Add) => fa + fb,
        (_, BinOp::Sub) => fa - fb,
        (_, BinOp::Mul) => fa * fb,
        (_, BinOp::Div) => fa / fb,
        _ => return None,
    };
    Some(round_float(raw, kind))
}
