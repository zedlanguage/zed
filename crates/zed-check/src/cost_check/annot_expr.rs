//! Strictly iterative parser turning surface cost AST expressions
//! (`(n + m) * log(n)`, `2^n`, `xs::len`, `g.nodes::card`, `t::shape[0]`) into
//! canonical [`CostExpr`] terms (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId};

use crate::lit::{eval_const_int, parse_int_lexeme, parse_rat_lit};

use super::CostRefusal;
use super::annot::SizeScope;
use super::expr::{CostExpr, CostMonomial, CostTerm, SizeVar};
use super::expr_ops::pow_exp_base;

enum Step {
    Eval(ExprId),
    Bin(BinOp, ExprId, ExprId),
    FinishLog,
}

/// Strictly iterative parser turning a cost AST expression into a canonical [`CostExpr`].
pub(super) fn eval_cost_expr(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
    scope: &mut SizeScope,
    span: Span,
) -> Result<CostExpr, CostRefusal> {
    let mut stack = vec![Step::Eval(root)];
    let mut vals: Vec<CostExpr> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            Step::Eval(eid) => {
                eval_cost_step(ast, interner, eid, scope, span, &mut stack, &mut vals)?
            }
            Step::Bin(op, lhs_id, rhs_id) => {
                let r = vals.pop().unwrap_or_else(CostExpr::zero);
                let l = vals.pop().unwrap_or_else(CostExpr::zero);
                vals.push(apply_cost_binop(
                    op, l, r, ast, interner, lhs_id, rhs_id, span,
                )?);
            }
            Step::FinishLog => {
                let inner = vals.pop().unwrap_or_else(CostExpr::zero);
                vals.push(inner.log_upper());
            }
        }
    }
    Ok(vals.pop().unwrap_or_else(CostExpr::zero))
}

fn eval_cost_step(
    ast: &AstArena,
    interner: &Interner,
    eid: ExprId,
    scope: &mut SizeScope,
    span: Span,
    stack: &mut Vec<Step>,
    vals: &mut Vec<CostExpr>,
) -> Result<(), CostRefusal> {
    let Some(expr) = ast.expr(eid) else {
        return Err(bad_cost_expr(span, "missing cost expression"));
    };
    match expr {
        Expr::Int(sym) => {
            let raw = interner.resolve(*sym).unwrap_or("");
            let Some(iv) = parse_int_lexeme(raw, false) else {
                return Err(bad_cost_expr(span, "invalid integer in `@cost`"));
            };
            vals.push(CostExpr::from_rat(Rat::from_int(iv)));
        }
        Expr::Rat(sym) => {
            let raw = interner.resolve(*sym).unwrap_or("");
            let Some(rv) = parse_rat_lit(raw) else {
                return Err(bad_cost_expr(span, "invalid rational in `@cost`"));
            };
            vals.push(CostExpr::from_rat(rv));
        }
        Expr::Name(sym) => vals.push(resolve_name_cost(*sym, interner, scope, span)?),
        Expr::ReadFacet { receiver, facet } => {
            let sv = resolve_read_facet_size(ast, interner, *receiver, *facet, scope, span)?;
            vals.push(CostExpr::var(sv));
        }
        Expr::Index { receiver, index } => {
            let sv = resolve_shape_dim(ast, interner, *receiver, *index, scope, span)?;
            vals.push(CostExpr::var(sv));
        }
        Expr::Binary { op, lhs, rhs } => {
            stack.push(Step::Bin(*op, *lhs, *rhs));
            stack.push(Step::Eval(*rhs));
            stack.push(Step::Eval(*lhs));
        }
        Expr::Call { callee, args } => {
            let Some(Expr::Name(sym)) = ast.expr(*callee) else {
                return Err(bad_cost_expr(span, "unsupported call in `@cost`"));
            };
            let cname = interner.resolve(*sym).unwrap_or("");
            if matches!(cname, "log" | "log2")
                && args.len() == 1
                && let Some(arg_e) = args[0].value
            {
                stack.push(Step::FinishLog);
                stack.push(Step::Eval(arg_e));
            } else {
                return Err(bad_cost_expr(
                    span,
                    &format!("unsupported call `{cname}` in `@cost`"),
                ));
            }
        }
        _ => {
            return Err(bad_cost_expr(
                span,
                "unsupported expression form in `@cost`",
            ));
        }
    }
    Ok(())
}

fn resolve_name_cost(
    sym: SymId,
    interner: &Interner,
    scope: &SizeScope,
    span: Span,
) -> Result<CostExpr, CostRefusal> {
    if let Some(alias) = scope.local_aliases.get(&sym) {
        return Ok(alias.clone());
    }
    if let Some(&idx) = scope.param_idx.get(&sym) {
        let sv = if scope.param_is_coll.get(&idx).copied().unwrap_or(false) {
            SizeVar::Len(idx)
        } else {
            SizeVar::Param(idx)
        };
        return Ok(CostExpr::var(sv));
    }
    let name = interner.resolve(sym).unwrap_or("?");
    Err(bad_cost_expr(
        span,
        &format!("unknown size variable `{name}`"),
    ))
}

#[expect(
    clippy::too_many_arguments,
    reason = "handles +, *, and exponential ^ over both symbolic cost expressions and constant exponents"
)]
fn apply_cost_binop(
    op: BinOp,
    l: CostExpr,
    r: CostExpr,
    ast: &AstArena,
    interner: &Interner,
    lhs_id: ExprId,
    rhs_id: ExprId,
    span: Span,
) -> Result<CostExpr, CostRefusal> {
    match op {
        BinOp::Add => Ok(l.add(&r)),
        BinOp::Mul => Ok(l.mul(&r)),
        BinOp::Pow => {
            if let Some(exp_i) = eval_const_int(ast, interner, rhs_id)
                && let Some(e16) = exp_i.to_u64().and_then(|u| u16::try_from(u).ok())
            {
                return Ok(l.pow_u16(e16));
            }
            if let Some(base_i) = eval_const_int(ast, interner, lhs_id)
                && base_i >= Int::from(2)
                && let CostExpr::Sum(ts) = &r
                && ts.len() == 1
                && ts[0].monomial.poly.len() == 1
                && ts[0].monomial.logs.is_empty()
                && ts[0].monomial.exps.is_empty()
            {
                let (v, vp) = ts[0].monomial.poly[0];
                if let Some(eff_base) = pow_exp_base(&base_i, &ts[0].coeff, 1)
                    && let Some(m) = CostMonomial::exp_var(v, eff_base, vp)
                {
                    return Ok(CostExpr::Sum(vec![CostTerm {
                        coeff: Rat::one(),
                        monomial: m,
                    }]));
                }
                return Err(bad_cost_expr(
                    span,
                    "exponential multiplier must be a positive integer within base-bit limit",
                ));
            }
            Err(bad_cost_expr(
                span,
                "exponentiation in `@cost` requires constant exponent or `b^n`",
            ))
        }
        _ => Err(bad_cost_expr(
            span,
            "only `+`, `*`, and `^` are permitted in `@cost`",
        )),
    }
}

pub(super) fn resolve_read_facet_size(
    ast: &AstArena,
    interner: &Interner,
    receiver: ExprId,
    facet: SymId,
    scope: &mut SizeScope,
    span: Span,
) -> Result<SizeVar, CostRefusal> {
    let fname = interner.resolve(facet).unwrap_or("");
    if !matches!(fname, "len" | "card" | "count") {
        return Err(bad_cost_expr(
            span,
            &format!("unsupported size facet `::{fname}` in `@cost`"),
        ));
    }
    match ast.expr(receiver) {
        Some(Expr::Name(psym)) => {
            let Some(&idx) = scope.param_idx.get(psym) else {
                return Err(bad_cost_expr(
                    span,
                    "size facet receiver must name a parameter",
                ));
            };
            Ok(if fname == "card" {
                SizeVar::Card(idx)
            } else {
                SizeVar::Len(idx)
            })
        }
        Some(Expr::Field {
            receiver: base,
            field,
        }) => {
            let Some(Expr::Name(psym)) = ast.expr(*base) else {
                return Err(bad_cost_expr(
                    span,
                    "field size receiver must start at a parameter",
                ));
            };
            let Some(&idx) = scope.param_idx.get(psym) else {
                return Err(bad_cost_expr(span, "unknown parameter in field size path"));
            };
            Ok(scope.intern_field_size(idx, *field))
        }
        _ => Err(bad_cost_expr(
            span,
            "unsupported size facet receiver in `@cost`",
        )),
    }
}

fn resolve_shape_dim(
    ast: &AstArena,
    interner: &Interner,
    receiver: ExprId,
    index: ExprId,
    scope: &SizeScope,
    span: Span,
) -> Result<SizeVar, CostRefusal> {
    if let Some(Expr::ReadFacet { receiver: r, facet }) = ast.expr(receiver)
        && interner.resolve(*facet) == Some("shape")
        && let Some(Expr::Name(psym)) = ast.expr(*r)
        && let Some(&idx) = scope.param_idx.get(psym)
        && let Some(ax_i) = eval_const_int(ast, interner, index)
        && let Some(ax) = ax_i.to_u64().and_then(|u| u8::try_from(u).ok())
    {
        return Ok(SizeVar::ShapeDim(idx, ax));
    }
    Err(bad_cost_expr(
        span,
        "indexing in `@cost` only supports `t::shape[k]`",
    ))
}

fn bad_cost_expr(span: Span, msg: &str) -> CostRefusal {
    CostRefusal::InvalidAnnot {
        span,
        detail: msg.to_owned(),
    }
}
