//! Piecewise integer `if`/`else if`/`else` guard extraction for [`super::extract`].

use zed_domains::{Interval, KeyExpr, PieceBranch};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_syntax::ast::{BinOp, Expr, ExprId};

use crate::lit::eval_const_int;
use crate::witness::extract::extract_with_locals;
use crate::witness::{WitnessContext, resolved_expr_def};

/// Extracts an `if k < c { e1 } else if k < c2 { e2 } else { e3 }` chain into
/// [`KeyExpr::Piecewise`] over exact narrowed integer intervals.
pub(crate) fn try_extract_if_piecewise(
    ctx: &WitnessContext<'_>,
    root: ExprId,
    locals: &mut FastHashMap<SymId, KeyExpr>,
    targets: &mut Vec<(u32, String)>,
) -> Option<KeyExpr> {
    let mut cur = root;
    let mut target_coord: Option<u32> = None;
    let mut remaining = Interval::top();
    let mut branches: Vec<PieceBranch> = Vec::new();

    while let Some(Expr::If {
        cond,
        then_branch,
        else_branch,
    }) = ctx.ast.expr(cur)
    {
        let (coord, then_iv, else_iv) = parse_int_guard(ctx, *cond, locals)?;
        if let Some(prev) = target_coord
            && prev != coord
        {
            return None;
        }
        target_coord = Some(coord);
        let active_then = remaining.meet(&then_iv);
        let then_expr =
            extract_with_locals(ctx, unwrap_single_block(ctx, *then_branch), locals, targets);
        if !active_then.is_empty() {
            branches.push(PieceBranch {
                domain: active_then,
                expr: then_expr,
            });
        }
        remaining = remaining.meet(&else_iv);
        let eb = (*else_branch)?;
        cur = unwrap_single_block(ctx, eb);
    }

    let coord = target_coord?;
    let else_expr = extract_with_locals(ctx, cur, locals, targets);
    if !remaining.is_empty() {
        branches.push(PieceBranch {
            domain: remaining,
            expr: else_expr,
        });
    }
    Some(KeyExpr::Piecewise { coord, branches })
}

fn unwrap_single_block(ctx: &WitnessContext<'_>, eid: ExprId) -> ExprId {
    if let Some(Expr::Block {
        stmts,
        tail: Some(t),
    }) = ctx.ast.expr(eid)
        && stmts.is_empty()
    {
        *t
    } else {
        eid
    }
}

fn parse_int_guard(
    ctx: &WitnessContext<'_>,
    cond: ExprId,
    locals: &FastHashMap<SymId, KeyExpr>,
) -> Option<(u32, Interval, Interval)> {
    let Expr::Binary { op, lhs, rhs } = ctx.ast.expr(cond)? else {
        return None;
    };
    if let (Some(coord), Some(c)) = (
        expr_as_key_coord(ctx, *lhs, locals),
        eval_const_int(ctx.ast, ctx.interner, *rhs),
    ) {
        return cmp_intervals(*op, c).map(|(t, f)| (coord, t, f));
    }
    if let (Some(c), Some(coord)) = (
        eval_const_int(ctx.ast, ctx.interner, *lhs),
        expr_as_key_coord(ctx, *rhs, locals),
    ) {
        let flipped = match op {
            BinOp::Lt => BinOp::Gt,
            BinOp::Le => BinOp::Ge,
            BinOp::Gt => BinOp::Lt,
            BinOp::Ge => BinOp::Le,
            _ => return None,
        };
        return cmp_intervals(flipped, c).map(|(t, f)| (coord, t, f));
    }
    None
}

fn expr_as_key_coord(
    ctx: &WitnessContext<'_>,
    eid: ExprId,
    locals: &FastHashMap<SymId, KeyExpr>,
) -> Option<u32> {
    if let Expr::Name(sym) = ctx.ast.expr(eid)? {
        if locals.contains_key(sym) {
            return None;
        }
        let resolved_def = resolved_expr_def(ctx.resolved, eid);
        for (idx, &(k_sym, k_def, _)) in ctx.key_params.iter().enumerate() {
            let same = match (resolved_def, k_def) {
                (Some(a), Some(b)) => a == b,
                _ => *sym == k_sym,
            };
            if same {
                return Some(idx as u32);
            }
        }
    }
    None
}

fn cmp_intervals(op: BinOp, c: Int) -> Option<(Interval, Interval)> {
    let one = Int::one();
    match op {
        BinOp::Lt => Some((Interval::at_most(c.sub(&one)), Interval::at_least(c))),
        BinOp::Le => Some((
            Interval::at_most(c.clone()),
            Interval::at_least(c.add(&one)),
        )),
        BinOp::Gt => Some((Interval::at_least(c.add(&one)), Interval::at_most(c))),
        BinOp::Ge => Some((
            Interval::at_least(c.clone()),
            Interval::at_most(c.sub(&one)),
        )),
        _ => None,
    }
}
