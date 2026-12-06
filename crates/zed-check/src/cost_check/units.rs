//! Lossless information-unit rescaling (`@stack`/`@preallocated`), time-unit
//! detection (`@cost` refusal -> `@timeout(...)` repair), and compact surface
//! expression rendering for repair suggestions (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId};

use crate::lit::eval_const_int;

use super::CostRefusal;

/// Time-unit spellings forbidden inside `@cost(...)` (`design/04-06 §6.1`).
const TIME_UNITS: &[&str] = &["ns", "us", "µs", "ms", "s", "sec", "min", "h", "hr"];

/// Checks iteratively whether `root` contains any `with units("<time>")` subexpression.
/// Returns the first offending `(unit_text, expr_span)` if found.
#[must_use]
pub(super) fn detect_time_unit(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
) -> Option<(String, Span)> {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::WithFacet { base, facet, args } => {
                if interner.resolve(*facet) == Some("units")
                    && let Some(first) = args.first().and_then(|a| a.value)
                    && let Some(u_str) = extract_str_lit(ast, interner, first)
                    && TIME_UNITS.contains(&u_str.as_str())
                {
                    let sp = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
                    return Some((u_str, sp));
                }
                stack.push(*base);
                for a in args {
                    if let Some(v) = a.value {
                        stack.push(v);
                    }
                }
            }
            Expr::Unary { operand, .. } => stack.push(*operand),
            Expr::Binary { lhs, rhs, .. } => {
                stack.push(*rhs);
                stack.push(*lhs);
            }
            Expr::Call { callee, args } => {
                stack.push(*callee);
                for a in args {
                    if let Some(v) = a.value {
                        stack.push(v);
                    }
                }
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    if let Some(zed_syntax::ast::Stmt::Bind { value, .. }) = ast.stmt(sid) {
                        stack.push(*value);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn mem_err(span: Span, contract: &'static str, detail: impl Into<String>) -> CostRefusal {
    CostRefusal::MemoryContract {
        span,
        contract,
        detail: detail.into(),
    }
}

/// Evaluates a byte-count expression for `@stack(bytes: ...)` or `@preallocated(bytes: ...)`,
/// applying exact lossless information-unit rescaling (e.g. `1 with units("Gbit") -> 125_000_000 B`)
/// and rejecting any lossy bit-to-byte conversion or unknown/non-information unit.
pub(super) fn parse_exact_byte_bound(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    contract: &'static str,
    span: Span,
) -> Result<u64, CostRefusal> {
    if let Some(Expr::WithFacet { base, facet, args }) = ast.expr(eid)
        && interner.resolve(*facet) == Some("units")
    {
        let Some(unit_eid) = args.first().and_then(|a| a.value) else {
            return Err(mem_err(
                span,
                contract,
                "`with units(...)` requires a unit string literal",
            ));
        };
        let Some(unit_name) = extract_str_lit(ast, interner, unit_eid) else {
            return Err(mem_err(
                span,
                contract,
                "`with units(...)` argument must be a string literal",
            ));
        };
        let qty = eval_nonneg_u128(ast, interner, *base, contract, span)?;
        return rescale_info_unit_to_bytes(qty, &unit_name, contract, span);
    }
    let qty = eval_nonneg_u128(ast, interner, eid, contract, span)?;
    let Ok(bytes) = u64::try_from(qty) else {
        return Err(mem_err(span, contract, "byte bound exceeds `u64::MAX`"));
    };
    Ok(bytes)
}

fn eval_nonneg_u128(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    contract: &'static str,
    span: Span,
) -> Result<u128, CostRefusal> {
    let Some(iv) = eval_const_int(ast, interner, eid) else {
        return Err(mem_err(
            span,
            contract,
            "byte bound must be a compile-time non-negative integer constant",
        ));
    };
    if iv.is_negative() {
        return Err(mem_err(span, contract, "byte bound cannot be negative"));
    }
    let Some(val) = iv.to_u128() else {
        return Err(mem_err(
            span,
            contract,
            "byte bound overflows integer range",
        ));
    };
    Ok(val)
}

/// Exact lossless conversion from `(qty, unit)` to whole bytes (`u64`), rejecting
/// non-multiple-of-8 bit counts and non-information units.
fn rescale_info_unit_to_bytes(
    qty: u128,
    unit: &str,
    contract: &'static str,
    span: Span,
) -> Result<u64, CostRefusal> {
    let (num, div): (u128, u128) = match unit {
        "B" | "byte" | "bytes" => (1, 1),
        "kB" => (1_000, 1),
        "MB" => (1_000_000, 1),
        "GB" => (1_000_000_000, 1),
        "KiB" => (1_024, 1),
        "MiB" => (1_048_576, 1),
        "GiB" => (1_073_741_824, 1),
        "bit" | "bits" | "b" => (1, 8),
        "kbit" => (125, 1),
        "Mbit" => (125_000, 1),
        "Gbit" => (125_000_000, 1),
        "Kibit" => (128, 1),
        "Mibit" => (131_072, 1),
        "Gibit" => (134_217_728, 1),
        other => {
            return Err(mem_err(
                span,
                contract,
                format!("unsupported memory size unit `{other}`"),
            ));
        }
    };
    let Some(scaled) = qty.checked_mul(num) else {
        return Err(mem_err(
            span,
            contract,
            "rescaled byte bound overflows `u128`",
        ));
    };
    if scaled % div != 0 {
        return Err(mem_err(
            span,
            contract,
            format!("lossy bit-to-byte conversion: `{qty} {unit}` is not an exact number of bytes"),
        ));
    }
    let Ok(bytes) = u64::try_from(scaled / div) else {
        return Err(mem_err(
            span,
            contract,
            "rescaled byte bound exceeds `u64::MAX`",
        ));
    };
    Ok(bytes)
}

/// Extracts a decoded string literal from `eid` if it is `Expr::String`.
#[must_use]
pub(super) fn extract_str_lit(ast: &AstArena, interner: &Interner, eid: ExprId) -> Option<String> {
    let Some(Expr::String(sym)) = ast.expr(eid) else {
        return None;
    };
    let raw = interner.resolve(*sym)?;
    let inner = raw
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(raw);
    Some(inner.replace("\\\"", "\"").replace("\\\\", "\\"))
}

enum BriefItem {
    Expr(ExprId),
    Lit(&'static str),
    Owned(String),
}

/// Concise iterative surface renderer used to build verified `@cost`/`@timeout` repair strings.
#[must_use]
pub(super) fn render_expr_brief(ast: &AstArena, interner: &Interner, root: ExprId) -> String {
    let mut out = String::new();
    let mut stack = vec![BriefItem::Expr(root)];
    let mut steps = 0usize;
    while let Some(it) = stack.pop() {
        steps += 1;
        if steps > 128 {
            out.push_str("...");
            break;
        }
        match it {
            BriefItem::Lit(s) => out.push_str(s),
            BriefItem::Owned(s) => out.push_str(&s),
            BriefItem::Expr(eid) => push_brief_expr(ast, interner, eid, &mut stack, &mut out),
        }
    }
    out
}

fn push_brief_expr(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    stack: &mut Vec<BriefItem>,
    out: &mut String,
) {
    match ast.expr(eid) {
        Some(Expr::Int(s) | Expr::Rat(s) | Expr::Float(s) | Expr::Name(s)) => {
            out.push_str(interner.resolve(*s).unwrap_or("_"));
        }
        Some(Expr::String(s)) => out.push_str(interner.resolve(*s).unwrap_or("\"\"")),
        Some(Expr::Atom(s)) => {
            out.push('#');
            out.push_str(interner.resolve(*s).unwrap_or("_"));
        }
        Some(Expr::ReadFacet { receiver, facet }) => {
            stack.push(BriefItem::Owned(
                interner.resolve(*facet).unwrap_or("_").to_owned(),
            ));
            stack.push(BriefItem::Lit("::"));
            stack.push(BriefItem::Expr(*receiver));
        }
        Some(Expr::Field { receiver, field }) => {
            stack.push(BriefItem::Owned(
                interner.resolve(*field).unwrap_or("_").to_owned(),
            ));
            stack.push(BriefItem::Lit("."));
            stack.push(BriefItem::Expr(*receiver));
        }
        Some(Expr::Binary { op, lhs, rhs }) => {
            let sym = match op {
                BinOp::Add => " + ",
                BinOp::Sub => " - ",
                BinOp::Mul => " * ",
                BinOp::Div => " / ",
                BinOp::Pow => "^",
                _ => " ",
            };
            stack.push(BriefItem::Expr(*rhs));
            stack.push(BriefItem::Lit(sym));
            stack.push(BriefItem::Expr(*lhs));
        }
        Some(Expr::WithFacet { base, facet, args }) => {
            stack.push(BriefItem::Lit(")"));
            if let Some(a) = args.first().and_then(|x| x.value) {
                stack.push(BriefItem::Expr(a));
            }
            stack.push(BriefItem::Lit("("));
            stack.push(BriefItem::Owned(
                interner.resolve(*facet).unwrap_or("_").to_owned(),
            ));
            stack.push(BriefItem::Lit(" with "));
            stack.push(BriefItem::Expr(*base));
        }
        Some(Expr::Call { callee, args }) => {
            stack.push(BriefItem::Lit(")"));
            for (idx, a) in args.iter().enumerate().rev() {
                if let Some(v) = a.value {
                    stack.push(BriefItem::Expr(v));
                }
                if idx > 0 {
                    stack.push(BriefItem::Lit(", "));
                }
            }
            stack.push(BriefItem::Lit("("));
            stack.push(BriefItem::Expr(*callee));
        }
        _ => out.push('_'),
    }
}
