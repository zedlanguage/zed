//! AST parsing helpers for `with inexact(...)`, `with precision(...)`,
//! `@approx(...)`, transitive `Quant` type-alias recognition, exact float literal
//! checks, and `zed-domains` interval extraction for `zed-check::inexact`.

#![forbid(unsafe_code)]

use zed_domains::{Bound, Interval};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::Rat;
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, CallArg, Decl, DeclId, Expr, ExprId, Type as AstType, TypeId as AstTypeId,
};
use zed_types::{FloatKind, TypeId, TypeNode};

use crate::env::TypedUnit;
use crate::error_bounds::parse_approx_annot;
use crate::lit::{parse_int_lexeme, parse_rat_lit};

use super::lattice::{float_domain_rat_bounds, is_rat_cast_proved_exact, parse_decimal_rat_exact};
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
    /// Invalid `#approx(...)` bound errors encountered while parsing precision facets.
    pub(super) invalid_bounds: Vec<(Span, String)>,
}

/// Parsed precision annotation or value-level `with precision(...)` result.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct ParsedPrecisionAnnot {
    pub(super) level: Option<PrecisionLevel>,
    pub(super) invalid_bounds: Vec<(Span, String)>,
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
                if let Some(val) = f.args.first().and_then(|a| a.value) {
                    match parse_precision_arg_expr(ast, interner, val) {
                        Ok(Some(lvl)) => {
                            out.seed_level = out.seed_level.join(&lvl);
                            out.upper_bound = Some(match out.upper_bound.take() {
                                Some(prev) => prev.meet(&lvl),
                                None => lvl,
                            });
                        }
                        Ok(None) => {}
                        Err(err) => {
                            // Fail closed: invalid precision bound never weakens into unbounded.
                            out.invalid_bounds.push(err);
                            out.upper_bound = Some(PrecisionLevel::Exact);
                        }
                    }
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
) -> ParsedPrecisionAnnot {
    let mut out = ParsedPrecisionAnnot::default();
    let Some(name) = interner.resolve(facet) else {
        return out;
    };
    match name {
        "inexact" => {
            if args.is_empty() {
                out.level = Some(PrecisionLevel::Ieee);
                return out;
            }
            if let Some(val) = args[0].value
                && let Some(Expr::Bool(b)) = ast.expr(val)
            {
                out.level = Some(PrecisionLevel::from_inexact_flag(*b));
                return out;
            }
            out.level = Some(PrecisionLevel::Ieee);
        }
        "precision" => {
            if let Some(val) = args.first().and_then(|a| a.value) {
                match parse_precision_arg_expr(ast, interner, val) {
                    Ok(lvl) => out.level = lvl,
                    Err(err) => {
                        out.invalid_bounds.push(err);
                        out.level = Some(PrecisionLevel::Approx(ApproxBounds::unbounded()));
                    }
                }
            }
        }
        _ => {}
    }
    out
}

/// Parses an expression argument inside `precision(...)` (`#exact`, `#ieee`, `#approx(...)`, `#quantized`).
pub(super) fn parse_precision_arg_expr(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
) -> Result<Option<PrecisionLevel>, (Span, String)> {
    let Some(expr) = ast.expr(eid) else {
        return Ok(None);
    };
    match expr {
        Expr::Atom(sym) => match interner.resolve(*sym) {
            Some("exact") => Ok(Some(PrecisionLevel::Exact)),
            Some("ieee") => Ok(Some(PrecisionLevel::Ieee)),
            Some("approx") => Ok(Some(PrecisionLevel::Approx(ApproxBounds::unbounded()))),
            Some("quantized") => Ok(Some(PrecisionLevel::Quantized)),
            _ => Ok(None),
        },
        Expr::Call { callee, args } => {
            let Some(Expr::Atom(sym)) = ast.expr(*callee) else {
                return Ok(None);
            };
            if interner.resolve(*sym) != Some("approx") {
                return Ok(None);
            }
            let bounds = parse_approx_bounds_from_args(ast, interner, args)?;
            Ok(Some(PrecisionLevel::Approx(bounds)))
        }
        _ => Ok(None),
    }
}

/// Extracts `#approx(relErr, absErr)` or precision level from annotations if present.
pub(super) fn precision_from_annots(
    ast: &AstArena,
    interner: &Interner,
    annots: &[Annot],
) -> ParsedPrecisionAnnot {
    let mut out = ParsedPrecisionAnnot::default();
    for annot in annots {
        let lvl = match interner.resolve(annot.name) {
            Some("approx") => match parse_approx_annot(ast, interner, annot) {
                Ok(spec) => {
                    if spec.rel_err.as_ref().is_some_and(Rat::is_negative)
                        || spec.abs_err.as_ref().is_some_and(Rat::is_negative)
                    {
                        out.invalid_bounds.push((
                            annot.span,
                            "`@approx` tolerance must be non-negative".to_owned(),
                        ));
                        Some(PrecisionLevel::Approx(ApproxBounds::unbounded()))
                    } else {
                        Some(PrecisionLevel::Approx(ApproxBounds::new(
                            spec.rel_err,
                            spec.abs_err,
                        )))
                    }
                }
                Err(_) => {
                    out.invalid_bounds.push((
                        annot.span,
                        "`@approx` requires constant non-negative `relErr:`/`absErr:` bounds"
                            .to_owned(),
                    ));
                    Some(PrecisionLevel::Approx(ApproxBounds::unbounded()))
                }
            },
            Some("inexact" | "precision") => {
                let sub = parse_precision_facet_args(ast, interner, annot.name, &annot.args);
                out.invalid_bounds.extend(sub.invalid_bounds);
                sub.level
            }
            _ => None,
        };
        if let Some(l) = lvl {
            out.level = Some(match out.level.take() {
                Some(prev) => prev.join(&l),
                None => l,
            });
        }
    }
    out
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

fn parse_approx_bounds_from_args(
    ast: &AstArena,
    interner: &Interner,
    args: &[CallArg],
) -> Result<ApproxBounds, (Span, String)> {
    let mut rel_err: Option<Rat> = None;
    let mut abs_err: Option<Rat> = None;
    for arg in args {
        let Some(label) = arg.label.and_then(|s| interner.resolve(s)) else {
            return Err((
                arg.span,
                "`#approx(...)` arguments must be labeled `relErr:` or `absErr:`".to_owned(),
            ));
        };
        let Some(val) = arg.value else {
            return Err((
                arg.span,
                format!("`#approx` argument `{label}:` is missing a constant bound"),
            ));
        };
        let Some(r) = expr_exact_const_rat(ast, val, interner) else {
            return Err((
                arg.span,
                format!("`#approx` `{label}:` bound must be a compile-time numeric constant"),
            ));
        };
        if r.is_negative() {
            return Err((
                arg.span,
                format!("`#approx` `{label}:` bound must be non-negative"),
            ));
        }
        match label {
            "relErr" if rel_err.is_none() => rel_err = Some(r),
            "absErr" if abs_err.is_none() => abs_err = Some(r),
            "relErr" | "absErr" => {
                return Err((
                    arg.span,
                    format!("duplicate `#approx` parameter `{label}:`"),
                ));
            }
            _ => {
                return Err((arg.span, format!("unknown `#approx` parameter `{label}:`")));
            }
        }
    }
    Ok(ApproxBounds::new(rel_err, abs_err))
}
