//! Exact numeric literal lexeme parsers and constant bound evaluators shared
//! across type lowering, occurrence narrowing, and expression synthesis.

use zed_diag::DiagDoc;
use zed_domains::{
    Bound, FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16, Interval,
};
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, RangeKind, UnaryOp};
use zed_types::{FloatDomain, FloatKind, TypeArena, TypeId, TypeNode};

use crate::diag::E_INVALID_RANGE;
use crate::env::TypeEnv;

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

/// Packed AST bounds for [`lower_range_refinement`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct RangeSpec {
    pub(crate) base: TypeId,
    pub(crate) low: Option<ExprId>,
    pub(crate) kind: RangeKind,
    pub(crate) high: Option<ExprId>,
    pub(crate) span: Span,
}

/// Refines a lowered integer or float base type by a constant `[lo..=hi]` / `[lo..<hi]` range.
pub(crate) fn lower_range_refinement(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    spec: RangeSpec,
) -> TypeId {
    let RangeSpec {
        base,
        low,
        kind,
        high,
        span,
    } = spec;
    match env.arena.get(base).cloned() {
        Some(TypeNode::Int(_)) => {
            let lo = low
                .and_then(|e| eval_const_int(ast, interner, e))
                .map_or(Bound::NegInf, Bound::Finite);
            let hi = match (kind, high) {
                (RangeKind::Open, _) | (_, None) => Bound::PosInf,
                (RangeKind::Through, Some(e)) => {
                    eval_const_int(ast, interner, e).map_or(Bound::PosInf, Bound::Finite)
                }
                (RangeKind::Below, Some(e)) => eval_const_int(ast, interner, e)
                    .map_or(Bound::PosInf, |v| Bound::Finite(v.sub(&Int::one()))),
            };
            let iv = Interval::closed(lo, hi);
            if iv.is_empty() {
                env.push_diag(DiagDoc::error(
                    E_INVALID_RANGE,
                    span,
                    "empty or inverted integer range refinement",
                ));
                return env.arena.never;
            }
            let range_ty = env.arena.int_interval(iv);
            env.arena.inter([base, range_ty])
        }
        Some(TypeNode::Float(fd)) => {
            let lo = low.and_then(|e| eval_const_f64(ast, interner, e));
            let hi = high.and_then(|e| eval_const_f64(ast, interner, e));
            let empty_half_open =
                kind == RangeKind::Below && lo.zip(hi).is_some_and(|(a, b)| a >= b);
            let range_ty = env.arena.float(build_float_range(fd.kind(), lo, hi));
            if empty_half_open || range_ty == env.arena.never {
                env.push_diag(DiagDoc::error(
                    E_INVALID_RANGE,
                    span,
                    "empty or inverted floating-point range refinement",
                ));
                return env.arena.never;
            }
            env.arena.inter([base, range_ty])
        }
        _ => {
            env.push_diag(DiagDoc::error(
                E_INVALID_RANGE,
                span,
                "range refinement base must be `int` or a floating-point type",
            ));
            env.arena.never
        }
    }
}

fn build_float_range(kind: FloatKind, lo: Option<f64>, hi: Option<f64>) -> FloatDomain {
    let lo_v = lo.unwrap_or(f64::NEG_INFINITY);
    let hi_v = hi.unwrap_or(f64::INFINITY);
    match kind {
        FloatKind::F64 => FloatDomain::F64(FloatInterval64::closed(
            CanonF64::new(lo_v),
            CanonF64::new(hi_v),
            false,
        )),
        FloatKind::F32 => FloatDomain::F32(FloatInterval32::closed(
            CanonF32::new(lo_v as f32),
            CanonF32::new(hi_v as f32),
            false,
        )),
        FloatKind::F16 => FloatDomain::F16(FloatInterval16::closed(
            CanonF16::from_f64(lo_v),
            CanonF16::from_f64(hi_v),
            false,
        )),
        FloatKind::Bf16 => FloatDomain::Bf16(FloatIntervalBf16::closed(
            CanonBf16::from_f64(lo_v),
            CanonBf16::from_f64(hi_v),
            false,
        )),
    }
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

/// Unescapes a raw Zed string literal token (`"..."` or `"""..."""`).
#[must_use]
pub fn unescape_string_lit(raw: &str) -> Option<String> {
    let inner = if raw.len() >= 6 && raw.starts_with("\"\"\"") && raw.ends_with("\"\"\"") {
        &raw[3..raw.len() - 3]
    } else if raw.len() >= 2 && raw.starts_with('"') && raw.ends_with('"') {
        &raw[1..raw.len() - 1]
    } else {
        raw
    };
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch != '\\' {
            out.push(ch);
            continue;
        }
        let esc = chars.next()?;
        match esc {
            'n' => out.push('\n'),
            'r' => out.push('\r'),
            't' => out.push('\t'),
            '0' => out.push('\0'),
            '\\' => out.push('\\'),
            '"' => out.push('"'),
            other => out.push(other),
        }
    }
    Some(out)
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
