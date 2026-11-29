//! Exact numeric literal lexeme parsers and constant bound evaluators shared
//! across type lowering, occurrence narrowing, and expression synthesis.

use zed_domains::{FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};
use zed_syntax::ast::{AstArena, Expr, ExprId, UnaryOp};
use zed_types::{FloatDomain, FloatKind, TypeArena, TypeId};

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

/// Parses a Zed floating-point literal lexeme (`1.5`, `1.5f32`, `1.5f16`,
/// `1.5bf16`, `1.5f64`) returning `(f64_value, FloatKind)`.
#[must_use]
pub fn parse_float_lexeme(raw: &str, neg: bool) -> Option<(f64, FloatKind)> {
    let clean = raw.replace('_', "");
    let (num_str, kind) = if let Some(s) = clean.strip_suffix("bf16") {
        (s, FloatKind::Bf16)
    } else if let Some(s) = clean.strip_suffix("f16") {
        (s, FloatKind::F16)
    } else if let Some(s) = clean.strip_suffix("f32") {
        (s, FloatKind::F32)
    } else if let Some(s) = clean.strip_suffix("f64") {
        (s, FloatKind::F64)
    } else {
        (clean.as_str(), FloatKind::F64)
    };
    let v: f64 = num_str.parse().ok()?;
    Some((if neg { -v } else { v }, kind))
}

/// Interns a singleton float literal type with exact precision suffix handling.
#[must_use]
pub fn parse_float_singleton(arena: &mut TypeArena, raw: &str, neg: bool) -> Option<TypeId> {
    let (v, kind) = parse_float_lexeme(raw, neg)?;
    let dom = match kind {
        FloatKind::F64 => FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(v))),
        FloatKind::F32 => FloatDomain::F32(FloatInterval32::singleton(CanonF32::new(v as f32))),
        FloatKind::F16 => FloatDomain::F16(FloatInterval16::singleton(CanonF16::from_f64(v))),
        FloatKind::Bf16 => FloatDomain::Bf16(FloatIntervalBf16::singleton(CanonBf16::from_f64(v))),
    };
    Some(arena.float(dom))
}
