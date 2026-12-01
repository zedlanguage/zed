//! Shared 100% iterative AST inspection and local-binding helpers for
//! prefix-scan combiner synthesis (`R3-02b2`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_resolve::{DefId, DefKind, Resolution};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, BindTarget, Expr, ExprId, Stmt, UnaryOp};
use zed_zir::ScanMonoidOp;

use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::lit::parse_int_lexeme;
use crate::order::push_expr_children;

/// Identifier reference to the accumulator parameter of a scan step lambda.
#[derive(Clone, Copy, Debug)]
pub(crate) struct AccRef {
    pub(crate) def: Option<DefId>,
}

/// Pure single-target `let`/`=` bindings collected from a block prefix, keyed by
/// resolved [`DefId`] so inner shadowing bindings never alias outer parameters.
#[derive(Clone, Debug, Default)]
pub(crate) struct LocalSubst {
    pub(crate) by_def: FastHashMap<DefId, ExprId>,
}

impl LocalSubst {
    pub(crate) fn lookup(&self, inputs: &CheckInputs<'_>, eid: ExprId) -> Option<ExprId> {
        if let Some(Resolution::Single(def)) = inputs.resolved.expr_resolution(eid) {
            return self.by_def.get(def).copied();
        }
        None
    }
}

/// Unwraps trivial single-tail blocks and collects pure local bindings into `subst`,
/// keyed by each binding's distinct [`DefId`].
pub(crate) fn peel_block_bindings(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    root: ExprId,
    acc: AccRef,
    subst: &mut LocalSubst,
) -> ExprId {
    let mut cur = root;
    while let Some(Expr::Block {
        stmts,
        tail: Some(t),
    }) = inputs.ast.expr(cur)
    {
        for &sid in stmts {
            let span = inputs.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
            if let Some(Stmt::Bind { targets, value, .. }) = inputs.ast.stmt(sid)
                && let [BindTarget::Name(sym)] = targets.as_slice()
                && let Some(def) = env.binder_def(*sym, span)
                && Some(def) != acc.def
            {
                subst.by_def.insert(def, *value);
            }
        }
        cur = *t;
    }
    cur
}

/// Unwraps nested blocks with zero statements to their tail expression.
#[must_use]
pub(crate) fn unwrap_trivial_block(ast: &AstArena, mut eid: ExprId) -> ExprId {
    while let Some(Expr::Block {
        stmts,
        tail: Some(t),
    }) = ast.expr(eid)
        && stmts.is_empty()
    {
        eid = *t;
    }
    eid
}

/// Resolves chained pure local aliases iteratively (bounded depth).
#[must_use]
pub(crate) fn resolve_alias(
    inputs: &CheckInputs<'_>,
    mut eid: ExprId,
    subst: &LocalSubst,
) -> ExprId {
    for _ in 0..32 {
        eid = unwrap_trivial_block(inputs.ast, eid);
        if let Some(next) = subst.lookup(inputs, eid) {
            eid = next;
        } else {
            break;
        }
    }
    eid
}

/// Returns `true` iff `eid` directly refers to the accumulator parameter `acc`.
#[must_use]
pub(crate) fn is_acc_ref(inputs: &CheckInputs<'_>, eid: ExprId, acc: AccRef) -> bool {
    let e = unwrap_trivial_block(inputs.ast, eid);
    matches!(
        (
            inputs.ast.expr(e),
            acc.def,
            inputs.resolved.expr_resolution(e),
        ),
        (
            Some(Expr::Name(_)),
            Some(acc_def),
            Some(Resolution::Single(res_def)),
        ) if *res_def == acc_def
    )
}

/// Pushes all child expressions of `expr` (including block bindings/tails and lambda bodies).
pub(crate) fn push_expr_children_full(ast: &AstArena, expr: &Expr, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::Block { stmts, tail } => {
            for &sid in stmts {
                if let Some(Stmt::Bind { value, .. }) = ast.stmt(sid) {
                    stack.push(*value);
                }
            }
            stack.extend(tail.iter().copied());
        }
        Expr::Lambda { body, .. } => stack.push(*body),
        _ => push_expr_children(expr, stack),
    }
}

/// Returns `true` iff `root` (transitively through `subst`) mentions `acc`.
#[must_use]
pub(crate) fn expr_mentions_acc(
    inputs: &CheckInputs<'_>,
    root: ExprId,
    acc: AccRef,
    subst: &LocalSubst,
) -> bool {
    let mut visited: FastHashSet<ExprId> = FastHashSet::default();
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        if !visited.insert(eid) {
            continue;
        }
        if is_acc_ref(inputs, eid, acc) {
            return true;
        }
        if let Some(bound) = subst.lookup(inputs, eid) {
            stack.push(bound);
            continue;
        }
        if let Some(expr) = inputs.ast.expr(eid) {
            push_expr_children_full(inputs.ast, expr, &mut stack);
        }
    }
    false
}

/// Recognizes prelude `min(a, b)`, `max(a, b)`, or (when `allow_if_cmp` is `true`,
/// i.e. exact total-order carriers only — never IEEE floats where `<`/`>` is
/// non-associative on `NaN`/`-0.0`) conditional extremum `if a > b { a } else { b }`.
pub(crate) fn extract_extremum_pair(
    inputs: &CheckInputs<'_>,
    eid: ExprId,
    subst: &LocalSubst,
    allow_if_cmp: bool,
) -> Option<(ScanMonoidOp, ExprId, ExprId)> {
    let e = resolve_alias(inputs, eid, subst);
    match inputs.ast.expr(e) {
        Some(Expr::Call { callee, args }) if args.len() == 2 => {
            let op = extract_min_max_callee(inputs, *callee)?;
            Some((
                op,
                resolve_alias(inputs, args[0].value?, subst),
                resolve_alias(inputs, args[1].value?, subst),
            ))
        }
        Some(Expr::If {
            cond,
            then_branch,
            else_branch: Some(else_br),
        }) if allow_if_cmp => {
            let c = resolve_alias(inputs, *cond, subst);
            let t = resolve_alias(inputs, *then_branch, subst);
            let el = resolve_alias(inputs, *else_br, subst);
            let Some(Expr::Binary { op, lhs, rhs }) = inputs.ast.expr(c) else {
                return None;
            };
            let (cl, cr) = (
                resolve_alias(inputs, *lhs, subst),
                resolve_alias(inputs, *rhs, subst),
            );
            let pick_max = match op {
                BinOp::Gt | BinOp::Ge => true,
                BinOp::Lt | BinOp::Le => false,
                _ => return None,
            };
            let is_max = if expr_same_atom(inputs, cl, t) && expr_same_atom(inputs, cr, el) {
                pick_max
            } else if expr_same_atom(inputs, cl, el) && expr_same_atom(inputs, cr, t) {
                !pick_max
            } else {
                return None;
            };
            Some((
                if is_max {
                    ScanMonoidOp::Max
                } else {
                    ScanMonoidOp::Min
                },
                cl,
                cr,
            ))
        }
        _ => None,
    }
}

/// Recognizes unshadowed prelude `min` or `max` callees.
pub(crate) fn extract_min_max_callee(
    inputs: &CheckInputs<'_>,
    callee: ExprId,
) -> Option<ScanMonoidOp> {
    let Some(Expr::Name(sym)) = inputs.ast.expr(callee) else {
        return None;
    };
    let is_prelude = matches!(
        inputs.resolved.expr_resolution(callee),
        Some(Resolution::Single(def))
            if inputs.resolved.def(*def).is_some_and(|d| matches!(d.kind, DefKind::Prelude { .. }))
    );
    if !is_prelude {
        return None;
    }
    match inputs.interner.resolve(*sym) {
        Some("min") => Some(ScanMonoidOp::Min),
        Some("max") => Some(ScanMonoidOp::Max),
        _ => None,
    }
}

/// Parses a signed integer literal (including unary negation) iteratively.
pub(crate) fn literal_int(inputs: &CheckInputs<'_>, mut eid: ExprId) -> Option<Int> {
    let mut neg = false;
    loop {
        eid = unwrap_trivial_block(inputs.ast, eid);
        match inputs.ast.expr(eid) {
            Some(Expr::Int(sym)) => return parse_int_lexeme(inputs.interner.resolve(*sym)?, neg),
            Some(Expr::Unary {
                op: UnaryOp::Neg,
                operand,
            }) => {
                neg = !neg;
                eid = *operand;
            }
            _ => return None,
        }
    }
}

/// Iterative structural equality check for simple comparison/extremum expressions.
pub(crate) fn expr_same_atom(inputs: &CheckInputs<'_>, a: ExprId, b: ExprId) -> bool {
    let mut stack = vec![(a, b)];
    while let Some((x, y)) = stack.pop() {
        if x == y {
            continue;
        }
        match (inputs.ast.expr(x), inputs.ast.expr(y)) {
            (Some(Expr::Name(sa)), Some(Expr::Name(sb)))
                if sa == sb
                    && inputs.resolved.expr_resolution(x) == inputs.resolved.expr_resolution(y) => {
            }
            (Some(Expr::Int(sa)), Some(Expr::Int(sb))) if sa == sb => {}
            (
                Some(Expr::Binary {
                    op: oa,
                    lhs: la,
                    rhs: ra,
                }),
                Some(Expr::Binary {
                    op: ob,
                    lhs: lb,
                    rhs: rb,
                }),
            ) if oa == ob => {
                stack.push((*la, *lb));
                stack.push((*ra, *rb));
            }
            _ => return false,
        }
    }
    true
}
