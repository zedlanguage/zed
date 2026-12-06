//! AST parsing helpers for `with inexact(...)`, `with precision(...)`,
//! `@approx(...)`, transitive `Quant` type-alias recognition, exact float literal
//! checks, and `zed-domains` interval extraction for `zed-check::inexact`.

#![forbid(unsafe_code)]

use zed_domains::{Bound, CanonFloat, FloatInterval, Interval};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Decl, DeclId, Expr, ExprId, Type as AstType, TypeId as AstTypeId,
};
use zed_types::{FloatDomain, FloatKind, TypeId, TypeNode};

use crate::env::TypedUnit;
use crate::error_bounds::parse_approx_annot;
use crate::lit::{parse_int_lexeme, parse_rat_lit};

use super::lattice::is_rat_cast_proved_exact;
use super::{ApproxBounds, PrecisionLevel};

/// Separated producer seed level and upper-bound refusal cap parsed from type facets
/// (`design/04-05 §3`: `inexact(true)` means `>= #ieee`, never `<= #ieee`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct ParsedTypePrecision {
    /// Upper-bound refusal cap (`inexact(false)` -> `Some(Exact)`, `precision(L)` -> `Some(L)`,
    /// `inexact(true)` / `inexact()` -> `None`).
    pub(super) upper_bound: Option<PrecisionLevel>,
    /// Minimum precision level carried by a value/parameter of this type.
    pub(super) seed_level: PrecisionLevel,
}

/// Extracts separated `upper_bound` and `seed_level` from `inexact(...)` / `precision(...)`
/// facets attached to an AST type expression.
pub(super) fn extract_type_precision(
    ast: &AstArena,
    ty_id: AstTypeId,
    interner: &Interner,
) -> ParsedTypePrecision {
    let mut out = ParsedTypePrecision::default();
    let Some(facets) = ast.type_facets(ty_id) else {
        return out;
    };
    for f in facets {
        let Some(fname) = interner.resolve(f.facet) else {
            continue;
        };
        match fname {
            "inexact" => {
                let flag = match f.args.first().and_then(|a| a.value) {
                    Some(v) => match ast.expr(v) {
                        Some(Expr::Bool(b)) => *b,
                        _ => true,
                    },
                    None => true,
                };
                if flag {
                    // `inexact(true)` / `inexact()` is `precision >= #ieee` (no upper cap!).
                    out.seed_level = out.seed_level.join(&PrecisionLevel::Ieee);
                } else {
                    // `inexact(false)` is `precision(#exact)` (strict upper cap = Exact).
                    out.upper_bound = Some(match out.upper_bound.take() {
                        Some(prev) => prev.meet(&PrecisionLevel::Exact),
                        None => PrecisionLevel::Exact,
                    });
                }
            }
            "precision" => {
                if let Some(val) = f.args.first().and_then(|a| a.value)
                    && let Some(lvl) = parse_precision_arg_expr(ast, interner, val)
                {
                    out.seed_level = out.seed_level.join(&lvl);
                    out.upper_bound = Some(match out.upper_bound.take() {
                        Some(prev) => prev.meet(&lvl),
                        None => lvl,
                    });
                }
            }
            _ => {}
        }
    }
    out
}

/// Parses `with inexact(...)` or `with precision(...)` on a value expression.
pub(super) fn parse_precision_facet_args(
    ast: &AstArena,
    interner: &Interner,
    facet: SymId,
    args: &[CallArg],
) -> Option<PrecisionLevel> {
    match interner.resolve(facet)? {
        "inexact" => {
            if args.is_empty() {
                return Some(PrecisionLevel::Ieee);
            }
            if let Some(val) = args[0].value
                && let Some(Expr::Bool(b)) = ast.expr(val)
            {
                return Some(PrecisionLevel::from_inexact_flag(*b));
            }
            Some(PrecisionLevel::Ieee)
        }
        "precision" => {
            let val = args.first()?.value?;
            parse_precision_arg_expr(ast, interner, val)
        }
        _ => None,
    }
}

/// Parses an expression argument inside `precision(...)` (`#exact`, `#ieee`, `#approx(...)`, `#quantized`).
pub(super) fn parse_precision_arg_expr(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
) -> Option<PrecisionLevel> {
    match ast.expr(eid)? {
        Expr::Atom(sym) => match interner.resolve(*sym)? {
            "exact" => Some(PrecisionLevel::Exact),
            "ieee" => Some(PrecisionLevel::Ieee),
            "approx" => Some(PrecisionLevel::Approx(ApproxBounds::unbounded())),
            "quantized" => Some(PrecisionLevel::Quantized),
            _ => None,
        },
        Expr::Call { callee, args } => {
            let Some(Expr::Atom(sym)) = ast.expr(*callee) else {
                return None;
            };
            if interner.resolve(*sym) != Some("approx") {
                return None;
            }
            Some(PrecisionLevel::Approx(parse_approx_bounds_from_args(
                ast, interner, args,
            )))
        }
        _ => None,
    }
}

/// Extracts `#approx(relErr, absErr)` or precision level from annotations if present.
pub(super) fn precision_from_annots(
    ast: &AstArena,
    interner: &Interner,
    annots: &[Annot],
) -> Option<PrecisionLevel> {
    let mut acc: Option<PrecisionLevel> = None;
    for annot in annots {
        let lvl = match interner.resolve(annot.name) {
            Some("approx") => {
                let bounds = match parse_approx_annot(ast, interner, annot) {
                    Ok(spec) => ApproxBounds::new(spec.rel_err, spec.abs_err),
                    Err(_) => parse_approx_bounds_from_args(ast, interner, &annot.args),
                };
                Some(PrecisionLevel::Approx(bounds))
            }
            Some("inexact" | "precision") => {
                parse_precision_facet_args(ast, interner, annot.name, &annot.args)
            }
            _ => None,
        };
        if let Some(l) = lvl {
            acc = Some(match acc {
                Some(prev) => prev.join(&l),
                None => l,
            });
        }
    }
    acc
}

/// Collects all top-level type alias names that resolve transitively to `Quant(...)`
/// (including forward-referenced and chained aliases `type A = B; type B = Quant(...)`).
pub(super) fn collect_quant_type_aliases(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> FastHashSet<SymId> {
    let mut aliases: Vec<(SymId, AstTypeId)> = Vec::new();
    for &raw_did in top_decls {
        let mut did = raw_did;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
            did = *decl;
        }
        if let Some(Decl::TypeAlias { name, ty, .. }) = ast.decl(did) {
            aliases.push((*name, *ty));
        }
    }
    let mut quant_syms: FastHashSet<SymId> = FastHashSet::default();
    loop {
        let mut changed = false;
        for &(name, ty_id) in &aliases {
            if !quant_syms.contains(&name) && ast_type_is_quant(ast, ty_id, interner, &quant_syms) {
                quant_syms.insert(name);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    quant_syms
}

/// Returns `true` iff `ty_id` denotes a `Quant(...)` type, `[Quant(...)]`, or known `Quant` alias.
pub(super) fn ast_type_is_quant(
    ast: &AstArena,
    ty_id: AstTypeId,
    interner: &Interner,
    quant_aliases: &FastHashSet<SymId>,
) -> bool {
    let mut cur = ty_id;
    while let Some(ty) = ast.ty(cur) {
        match ty {
            AstType::Array(elem) | AstType::Range { base: elem, .. } => cur = *elem,
            AstType::Apply { path, .. } => {
                return path.len() == 1 && interner.resolve(path[0]) == Some("Quant");
            }
            AstType::Name(path) => {
                return path.len() == 1 && quant_aliases.contains(&path[0]);
            }
            _ => return false,
        }
    }
    false
}

/// Returns `true` iff `ty_id` denotes a float carrier (`f64`/`f32`/`f16`/`bf16`),
/// unwrapping `Range` refinements such as `f64[0.0..=1.0]`.
pub(super) fn ast_type_is_float(ast: &AstArena, ty_id: AstTypeId, interner: &Interner) -> bool {
    let mut cur = ty_id;
    while let Some(ty) = ast.ty(cur) {
        match ty {
            AstType::Range { base, .. } => cur = *base,
            AstType::Name(path) => {
                return path.len() == 1
                    && matches!(
                        interner.resolve(path[0]),
                        Some("f64" | "f32" | "f16" | "bf16")
                    );
            }
            _ => return false,
        }
    }
    false
}

/// Infers the [`FloatKind`] of a checked expression or type node, if it is a float carrier.
pub(super) fn expr_float_kind(
    ast: &AstArena,
    typed: &TypedUnit,
    eid: ExprId,
    interner: &Interner,
) -> Option<FloatKind> {
    if let Some(tid) = typed.expr_type(eid)
        && let Some(k) = type_float_kind(typed, tid)
    {
        return Some(k);
    }
    if let Some(Expr::Float(sym)) = ast.expr(eid) {
        let raw = interner.resolve(*sym).unwrap_or("");
        return Some(float_literal_kind(raw));
    }
    None
}

/// Extracts [`FloatKind`] from a `TypeId` in `TypedUnit`.
pub(super) fn type_float_kind(typed: &TypedUnit, tid: TypeId) -> Option<FloatKind> {
    match typed.arena.get(tid)? {
        TypeNode::Float(fd) => Some(fd.kind()),
        _ => None,
    }
}

/// Determines target [`FloatKind`] for a float literal lexeme (`f16`, `bf16`, `f32`, default `f64`).
pub(super) fn float_literal_kind(raw: &str) -> FloatKind {
    if raw.ends_with("bf16") {
        FloatKind::Bf16
    } else if raw.ends_with("f16") {
        FloatKind::F16
    } else if raw.ends_with("f32") {
        FloatKind::F32
    } else {
        FloatKind::F64
    }
}

/// Returns `true` iff decimal float literal `raw` is exactly representable in its target binary float.
pub(super) fn is_float_literal_exact(raw: &str) -> bool {
    let kind = float_literal_kind(raw);
    let Some(r) = parse_decimal_rat_exact(raw) else {
        return false;
    };
    is_rat_cast_proved_exact(&r, kind)
}

/// Extracts an exact integer `Interval` from `typed` or an integer literal AST node.
pub(super) fn expr_int_interval(
    ast: &AstArena,
    typed: &TypedUnit,
    eid: ExprId,
    interner: &Interner,
) -> Option<Interval> {
    if let Some(tid) = typed.expr_type(eid)
        && let Some(TypeNode::Int(id)) = typed.arena.get(tid)
    {
        return Some(id.interval().clone());
    }
    if let Some(Expr::Int(sym)) = ast.expr(eid)
        && let Some(v) = interner
            .resolve(*sym)
            .and_then(|s| parse_int_lexeme(s, false))
    {
        return Some(Interval::singleton(v));
    }
    None
}

/// Extracts a finite non-NaN rational interval `[lo, hi]` from `typed` or numeric literals.
pub(super) fn expr_finite_rat_bounds(
    ast: &AstArena,
    typed: &TypedUnit,
    eid: ExprId,
    interner: &Interner,
) -> Option<(Rat, Rat)> {
    if let Some(r) = expr_exact_const_rat(ast, eid, interner) {
        return Some((r.clone(), r));
    }
    let tid = typed.expr_type(eid)?;
    match typed.arena.get(tid)? {
        TypeNode::Int(id) => match (id.interval().lo(), id.interval().hi()) {
            (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) if lo <= hi => {
                Some((Rat::from_int(lo.clone()), Rat::from_int(hi.clone())))
            }
            _ => None,
        },
        TypeNode::Float(fd) => float_domain_rat_bounds(*fd),
        _ => None,
    }
}

/// Extracts a compile-time constant exact [`Rat`] from a literal or negated literal expression.
pub(super) fn expr_exact_const_rat(
    ast: &AstArena,
    eid: ExprId,
    interner: &Interner,
) -> Option<Rat> {
    match ast.expr(eid)? {
        Expr::Int(sym) => interner
            .resolve(*sym)
            .and_then(|s| parse_int_lexeme(s, false))
            .map(Rat::from_int),
        Expr::Rat(sym) => interner.resolve(*sym).and_then(parse_rat_lit),
        Expr::Float(sym) => interner.resolve(*sym).and_then(parse_decimal_rat_exact),
        Expr::Unary {
            op: zed_syntax::ast::UnaryOp::Neg,
            operand,
        } => expr_exact_const_rat(ast, *operand, interner).map(|r| r.neg()),
        _ => None,
    }
}

/// Parses a surface decimal/scientific float literal into an exact [`Rat`].
pub(crate) fn parse_decimal_rat_exact(raw: &str) -> Option<Rat> {
    let body = raw
        .strip_suffix("bf16")
        .or_else(|| raw.strip_suffix("f16"))
        .or_else(|| raw.strip_suffix("f32"))
        .or_else(|| raw.strip_suffix("f64"))
        .unwrap_or(raw)
        .replace('_', "");
    let (mant_str, exp10) = match body.find(['e', 'E']) {
        Some(idx) => {
            let e: i32 = body[idx + 1..].parse().ok()?;
            if e.abs() > 4096 {
                return None;
            }
            (&body[..idx], e)
        }
        None => (body.as_str(), 0i32),
    };
    let (neg, unsigned) = match mant_str.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, mant_str.strip_prefix('+').unwrap_or(mant_str)),
    };
    let (digits, frac_len) = match unsigned.split_once('.') {
        Some((w, f)) => (format!("{w}{f}"), i32::try_from(f.len()).ok()?),
        None => (unsigned.to_owned(), 0i32),
    };
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mant = parse_int_lexeme(&digits, neg)?;
    let total_exp = exp10.checked_sub(frac_len)?;
    if total_exp.abs() > 4096 {
        return None;
    }
    let scale = pow10_int(total_exp.unsigned_abs());
    if total_exp >= 0 {
        Some(Rat::from_int(mant.mul(&scale)))
    } else {
        Rat::new(mant, scale).ok()
    }
}

fn parse_approx_bounds_from_args(
    ast: &AstArena,
    interner: &Interner,
    args: &[CallArg],
) -> ApproxBounds {
    let mut rel_err = None;
    let mut abs_err = None;
    for arg in args {
        let Some(val) = arg.value else {
            continue;
        };
        let label = arg.label.and_then(|s| interner.resolve(s)).unwrap_or("");
        match label {
            "relErr" => rel_err = expr_exact_const_rat(ast, val, interner),
            "absErr" => abs_err = expr_exact_const_rat(ast, val, interner),
            _ => {}
        }
    }
    ApproxBounds::new(rel_err, abs_err)
}

fn float_domain_rat_bounds(fd: FloatDomain) -> Option<(Rat, Rat)> {
    match fd {
        FloatDomain::F16(iv) => float_iv_rat_bounds(iv),
        FloatDomain::Bf16(iv) => float_iv_rat_bounds(iv),
        FloatDomain::F32(iv) => float_iv_rat_bounds(iv),
        FloatDomain::F64(iv) => float_iv_rat_bounds(iv),
    }
}

fn float_iv_rat_bounds<F: CanonFloat>(iv: FloatInterval<F>) -> Option<(Rat, Rat)> {
    let (lo_f, hi_f) = iv.bounds()?;
    if iv.may_nan() || lo_f.is_infinite() || hi_f.is_infinite() {
        return None;
    }
    let lo = Rat::from_f64(lo_f.to_f64()).ok()?;
    let hi = Rat::from_f64(hi_f.to_f64()).ok()?;
    (lo <= hi).then_some((lo, hi))
}

fn pow10_int(mut exp: u32) -> Int {
    let mut base = Int::from(10);
    let mut acc = Int::one();
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.mul(&base);
        }
        exp >>= 1;
        if exp > 0 {
            base = base.mul(&base);
        }
    }
    acc
}
