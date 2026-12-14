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

const ERR_OVERFLOW: &str = "domain cardinality overflows supported finite limit";

fn is_nonfinite_builtin(name: &str) -> bool {
    matches!(
        name,
        "int"
            | "rat"
            | "f128"
            | "f64"
            | "f32"
            | "f16"
            | "bf16"
            | "tf32"
            | "f8e4m3"
            | "f8e4m3fn"
            | "f8e4m3fnuz"
            | "f8e5m2"
            | "f8e5m2fnuz"
            | "f6e2m3"
            | "f6e3m2"
            | "f4e2m1"
            | "e8m0"
            | "String"
            | "string"
            | "Utf8String"
            | "Bytes"
            | "bytes"
            | "str"
            | "never"
            | "Never"
    )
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
                Ok(k) => match exact_prod.checked_mul(k) {
                    Some(next) => exact_prod = next,
                    None => return DomainFiniteness::Invalid(ERR_OVERFLOW),
                },
                Err(msg) => return DomainFiniteness::Invalid(msg),
            },
            Type::Name(segs) => {
                let single = match segs.as_slice() {
                    [sym] => interner.resolve(*sym).unwrap_or(""),
                    _ => "",
                };
                if single == "bool" {
                    match exact_prod.checked_mul(2) {
                        Some(next) => exact_prod = next,
                        None => return DomainFiniteness::Invalid(ERR_OVERFLOW),
                    }
                } else if is_nonfinite_builtin(single) {
                    return DomainFiniteness::Invalid(
                        "infinite or non-finite built-in domain cannot attach per-level unit map",
                    );
                } else {
                    saw_nominal = true;
                }
            }
            Type::Or(alts) => {
                if alts.is_empty() || !alts.iter().all(|&a| is_singleton_type(ast.ty(a))) {
                    return DomainFiniteness::Invalid(
                        "non-finite union domain cannot attach per-level unit map",
                    );
                }
                match exact_prod.checked_mul(alts.len()) {
                    Some(next) => exact_prod = next,
                    None => return DomainFiniteness::Invalid(ERR_OVERFLOW),
                }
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
    if kind == RangeKind::Open {
        return Err("open or unbounded range is not compile-time-finite for per-level unit map");
    }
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
        RangeKind::Below => hi.sub(&lo),
        RangeKind::Open => unreachable!("open range rejected above"),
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

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::Span;
    use zed_syntax::ast::{AstArena, CallArg, Expr, RangeKind, Type, TypeId as AstTypeId};

    fn sp() -> Span {
        Span::synthetic()
    }

    fn mk_range(
        ast: &mut AstArena,
        base: AstTypeId,
        low: Option<ExprId>,
        kind: RangeKind,
        high: Option<ExprId>,
    ) -> AstTypeId {
        let ty = Type::Range {
            base,
            low,
            kind,
            high,
        };
        ast.alloc_type(ty, sp())
    }

    #[test]
    fn classify_range_and_exact_product_branches() {
        let mut ast = AstArena::new();
        let mut it = Interner::new();
        let z0 = ast.alloc_expr(Expr::Int(it.intern("0")), sp());
        let z3 = ast.alloc_expr(Expr::Int(it.intern("3")), sp());
        let one = ast.alloc_expr(Expr::Int(it.intern("1")), sp());
        let neg1 = ast.alloc_expr(
            Expr::Unary {
                op: UnaryOp::Neg,
                operand: one,
            },
            sp(),
        );
        let sym_x = ast.alloc_expr(Expr::Name(it.intern("x")), sp());
        let t_int = ast.alloc_type(Type::Name(vec![it.intern("int")]), sp());

        // Bug 1: RangeKind::Open must fail closed even if high is Some.
        for bad in [
            mk_range(&mut ast, t_int, Some(z0), RangeKind::Open, Some(z3)),
            mk_range(&mut ast, t_int, None, RangeKind::Below, Some(z3)),
            mk_range(&mut ast, t_int, Some(z0), RangeKind::Below, Some(sym_x)),
            mk_range(&mut ast, t_int, Some(z3), RangeKind::Below, Some(z3)),
            mk_range(&mut ast, t_int, Some(z3), RangeKind::Through, Some(neg1)),
        ] {
            assert!(matches!(
                classify_level_domain(bad, &ast, &it),
                DomainFiniteness::Invalid(_)
            ));
        }

        let r_ok = mk_range(&mut ast, t_int, Some(neg1), RangeKind::Through, Some(z3));
        let t_bool = ast.alloc_type(Type::Name(vec![it.intern("bool")]), sp());
        let t_atom = ast.alloc_type(Type::Atom(it.intern("a")), sp());
        let t_li = ast.alloc_type(
            Type::LitInt {
                neg: false,
                text: it.intern("1"),
            },
            sp(),
        );
        let t_lb = ast.alloc_type(Type::LitBool(true), sp());
        let t_ls = ast.alloc_type(Type::LitString(it.intern("\"x\"")), sp());
        let t_or = ast.alloc_type(Type::Or(vec![t_atom, t_li, t_lb, t_ls]), sp());
        let t_tup = ast.alloc_type(Type::Tuple(vec![r_ok, t_bool, t_or, t_atom]), sp());
        assert!(matches!(
            classify_level_domain(t_tup, &ast, &it),
            DomainFiniteness::Exact(40)
        ));
    }

    #[test]
    fn classify_nonfinite_nominal_and_overflow_branches() {
        let mut ast = AstArena::new();
        let mut it = Interner::new();
        let z0 = ast.alloc_expr(Expr::Int(it.intern("0")), sp());
        let big = ast.alloc_expr(Expr::Int(it.intern("10000000000")), sp());
        let t_int = ast.alloc_type(Type::Name(vec![it.intern("int")]), sp());
        let t_bool = ast.alloc_type(Type::Name(vec![it.intern("bool")]), sp());
        let t_atom = ast.alloc_type(Type::Atom(it.intern("a")), sp());
        let t_or = ast.alloc_type(Type::Or(vec![t_atom, t_atom]), sp());

        // Bug 2: extended non-finite builtins rejected.
        for bad in ["bytes", "string", "f128", "tf32", "f8e4m3fn", "e8m0", "int"] {
            let tid = ast.alloc_type(Type::Name(vec![it.intern(bad)]), sp());
            assert!(matches!(
                classify_level_domain(tid, &ast, &it),
                DomainFiniteness::Invalid(_)
            ));
        }
        let t_nom = ast.alloc_type(Type::Name(vec![it.intern("Body")]), sp());
        let t_q = ast.alloc_type(Type::Name(vec![it.intern("m"), it.intern("Body")]), sp());
        assert!(matches!(
            classify_level_domain(t_nom, &ast, &it),
            DomainFiniteness::FiniteNominal
        ));
        assert!(matches!(
            classify_level_domain(t_q, &ast, &it),
            DomainFiniteness::FiniteNominal
        ));
        for bad in [
            AstTypeId(9999),
            ast.alloc_type(Type::Or(vec![t_int]), sp()),
            ast.alloc_type(Type::Array(t_int), sp()),
        ] {
            assert!(matches!(
                classify_level_domain(bad, &ast, &it),
                DomainFiniteness::Invalid(_)
            ));
        }

        // Bug 3: checked_mul overflow must fail closed (never saturate).
        let r_big = mk_range(&mut ast, t_int, Some(z0), RangeKind::Below, Some(big));
        for ov in [
            ast.alloc_type(Type::Tuple(vec![r_big, r_big, r_big]), sp()),
            ast.alloc_type(Type::Tuple(vec![r_big, r_big, t_bool]), sp()),
            ast.alloc_type(Type::Tuple(vec![r_big, r_big, t_or]), sp()),
        ] {
            assert!(matches!(
                classify_level_domain(ov, &ast, &it),
                DomainFiniteness::Invalid(ERR_OVERFLOW)
            ));
        }
    }

    #[test]
    fn extract_units_facet_arg_all_forms() {
        let mut ast = AstArena::new();
        let mut it = Interner::new();
        let s_m = ast.alloc_expr(Expr::String(it.intern("\"m\"")), sp());
        let s_esc = ast.alloc_expr(Expr::String(it.intern("\"m/s\"")), sp());
        let n_1 = ast.alloc_expr(Expr::Int(it.intern("1")), sp());
        let arr_ok = ast.alloc_expr(Expr::Array(vec![s_m, s_esc]), sp());
        let arr_bad = ast.alloc_expr(Expr::Array(vec![s_m, n_1]), sp());
        let mk = |v| CallArg {
            label: None,
            value: v,
            span: sp(),
        };

        assert!(matches!(
            extract_units_facet_arg(&ast, &[], &it),
            UnitsFacetArg::Invalid(_)
        ));
        assert!(matches!(
            extract_units_facet_arg(&ast, &[mk(Some(s_m)), mk(Some(arr_ok))], &it),
            UnitsFacetArg::Invalid(_)
        ));
        assert!(matches!(
            extract_units_facet_arg(&ast, &[mk(Some(s_m)), mk(Some(s_esc))], &it),
            UnitsFacetArg::ScalarOrOther
        ));
        assert!(matches!(
            extract_units_facet_arg(&ast, &[mk(None)], &it),
            UnitsFacetArg::ScalarOrOther
        ));
        assert!(matches!(
            extract_units_facet_arg(&ast, &[mk(Some(s_m))], &it),
            UnitsFacetArg::ScalarOrOther
        ));
        assert!(matches!(
            extract_units_facet_arg(&ast, &[mk(Some(arr_bad))], &it),
            UnitsFacetArg::Invalid(_)
        ));
        assert!(matches!(
            extract_units_facet_arg(&ast, &[mk(Some(arr_ok))], &it),
            UnitsFacetArg::List(v) if v == ["m", "m/s"]
        ));
    }
}
