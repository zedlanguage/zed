//! Compile-time-finite host-domain classification and `with units([...])`
//! argument parsing for [`super::ast_bridge`] (`design/04-05 §8.4`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_syntax::ast::{
    AstArena, CallArg, Expr, ExprId, RangeKind, Type, TypeId as AstTypeId, UnaryOp,
};

use crate::lit::parse_int_lexeme;

/// Classification of the host domain of a `with units([...])` facet.
pub(super) enum DomainFiniteness {
    /// Statically known positive finite cardinality (`int[0..<k]`, `bool`, finite tuples/unions).
    Exact(usize),
    /// Non-builtin nominal domain (e.g. user-defined finite enum `Body` or `Qty`).
    FiniteNominal,
    /// Provably non-finite, symbolic, empty, or invalid domain for a level unit map.
    Invalid(&'static str),
}

/// Parsed argument form of a `with units(...)` type facet.
pub(super) enum UnitsFacetArg {
    /// Scalar `with units("m")` or non-array facet — handled by scalar unit checking.
    ScalarOrOther,
    /// Array per-level unit map `with units(["u0", ...])`.
    List(Vec<String>),
    /// Malformed array-form or empty `with units(...)` facet.
    Invalid(&'static str),
}

/// Iteratively classifies whether `tid` is a compile-time-finite key domain
/// suitable for attaching a per-level unit map `with units([...])` (`§8.4`).
pub(super) fn classify_level_domain(
    root: AstTypeId,
    ast: &AstArena,
    interner: &Interner,
) -> DomainFiniteness {
    let mut stack = vec![root];
    let mut exact_prod: usize = 1;
    let mut saw_nominal = false;

    while let Some(tid) = stack.pop() {
        let Some(ty) = ast.ty(tid) else {
            return DomainFiniteness::Invalid("malformed host domain for per-level unit map");
        };
        match ty {
            Type::Tuple(elems) => {
                for &child in elems.iter().rev() {
                    stack.push(child);
                }
            }
            Type::Range {
                low, kind, high, ..
            } => match classify_range(*low, *kind, *high, ast, interner) {
                Ok(k) => exact_prod = exact_prod.saturating_mul(k),
                Err(msg) => return DomainFiniteness::Invalid(msg),
            },
            Type::Name(segs) => {
                let single = match segs.as_slice() {
                    [sym] => interner.resolve(*sym).unwrap_or(""),
                    _ => "",
                };
                match single {
                    "bool" => {
                        exact_prod = exact_prod.saturating_mul(2);
                    }
                    "int" | "rat" | "f64" | "f32" | "f16" | "bf16" | "String" | "Utf8String"
                    | "Bytes" | "str" | "never" | "Never" => {
                        return DomainFiniteness::Invalid(
                            "infinite or non-finite built-in domain cannot attach per-level unit map",
                        );
                    }
                    _ => saw_nominal = true,
                }
            }
            Type::Or(alts) => {
                if alts.is_empty() || !alts.iter().all(|&a| is_singleton_type(ast.ty(a))) {
                    return DomainFiniteness::Invalid(
                        "non-finite union domain cannot attach per-level unit map",
                    );
                }
                exact_prod = exact_prod.saturating_mul(alts.len());
            }
            Type::Atom(_) | Type::LitInt { .. } | Type::LitBool(_) | Type::LitString(_) => {}
            _ => {
                return DomainFiniteness::Invalid(
                    "host domain is not compile-time-finite for per-level unit map",
                );
            }
        }
    }
    if saw_nominal {
        DomainFiniteness::FiniteNominal
    } else {
        DomainFiniteness::Exact(exact_prod)
    }
}

fn is_singleton_type(ty: Option<&Type>) -> bool {
    matches!(
        ty,
        Some(Type::Atom(_) | Type::LitInt { .. } | Type::LitBool(_) | Type::LitString(_))
    )
}

fn classify_range(
    low: Option<ExprId>,
    kind: RangeKind,
    high: Option<ExprId>,
    ast: &AstArena,
    interner: &Interner,
) -> Result<usize, &'static str> {
    let (Some(lo_id), Some(hi_id)) = (low, high) else {
        return Err("open or unbounded range is not compile-time-finite for per-level unit map");
    };
    let (Some(lo), Some(hi)) = (
        eval_const_int_iter(ast, lo_id, interner),
        eval_const_int_iter(ast, hi_id, interner),
    ) else {
        return Err("symbolic range bound is not compile-time-finite for per-level unit map");
    };
    let len_int = match kind {
        RangeKind::Through => hi.sub(&lo).add(&Int::one()),
        RangeKind::Below | RangeKind::Open => hi.sub(&lo),
    };
    let Some(len) = len_int.to_i64().and_then(|v| usize::try_from(v).ok()) else {
        return Err("empty or negative range cannot carry a per-level unit map");
    };
    if len == 0 {
        return Err("empty range cannot carry a per-level unit map");
    }
    Ok(len)
}

fn eval_const_int_iter(ast: &AstArena, mut eid: ExprId, interner: &Interner) -> Option<Int> {
    let mut neg = false;
    while let Some(Expr::Unary {
        op: UnaryOp::Neg,
        operand,
    }) = ast.expr(eid)
    {
        neg = !neg;
        eid = *operand;
    }
    let Expr::Int(sym) = ast.expr(eid)? else {
        return None;
    };
    let val = parse_int_lexeme(interner.resolve(*sym)?, false)?;
    Some(if neg { val.neg() } else { val })
}

/// Classifies the argument list of `with units(...)`, distinguishing scalar
/// `units("m")` from array-form `units(["m", "m/s"])` and malformed array calls.
pub(super) fn extract_units_facet_arg(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
) -> UnitsFacetArg {
    if args.is_empty() {
        return UnitsFacetArg::Invalid("`with units(...)` requires a unit argument");
    }
    if args.len() > 1 {
        let has_arr = args
            .iter()
            .filter_map(|a| a.value)
            .any(|eid| matches!(ast.expr(eid), Some(Expr::Array(_))));
        return if has_arr {
            UnitsFacetArg::Invalid("`with units([...])` expects a single array argument")
        } else {
            UnitsFacetArg::ScalarOrOther
        };
    }
    let Some(val_id) = args[0].value else {
        return UnitsFacetArg::ScalarOrOther;
    };
    let Some(Expr::Array(items)) = ast.expr(val_id) else {
        return UnitsFacetArg::ScalarOrOther;
    };
    let mut out = Vec::with_capacity(items.len());
    for &item_id in items {
        let Some(Expr::String(sym)) = ast.expr(item_id) else {
            return UnitsFacetArg::Invalid(
                "`with units([...])` array elements must be string unit literals",
            );
        };
        let raw = interner.resolve(*sym).unwrap_or("");
        let inner = raw
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .unwrap_or(raw);
        out.push(inner.replace("\\\"", "\"").replace("\\\\", "\\"));
    }
    UnitsFacetArg::List(out)
}
