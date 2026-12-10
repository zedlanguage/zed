//! Strictly iterative AST-to-[`TheoryExpr`] lowering, automatic
//! [`TheoryLawKind`] classification, and concrete model op inlining
//! (`R7-03b/theories`, `design/04-01 §8`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, UnaryOp};

use crate::theories::{TheoryBinOp, TheoryExpr, TheoryLawKind, TheoryUnOp, TheoryVal, subst_expr};

fn pop_theory_expr(out: &mut Vec<TheoryExpr>) -> TheoryExpr {
    out.pop().unwrap_or(TheoryExpr::Val(TheoryVal::Bool(false)))
}

fn pop_theory_many(out: &mut Vec<TheoryExpr>, len: usize) -> Vec<TheoryExpr> {
    let start = out.len().saturating_sub(len);
    out.split_off(start)
}

/// Concrete model operation body extracted from a `@model` struct/record field.
#[derive(Clone, Debug)]
pub(crate) struct ModelOpBody {
    pub(crate) params: Vec<SymId>,
    pub(crate) body: TheoryExpr,
}

enum AstLowerStep {
    Visit(ExprId),
    Unary(TheoryUnOp),
    Binary(TheoryBinOp),
    Call(SymId, usize),
    Tuple(usize),
    If,
}

/// Strictly iterative lowering of a surface AST expression into [`TheoryExpr`].
///
/// Any variable referencing a 0-arity theory constant in `zero_arity_ops` is
/// normalized to `TheoryExpr::call(sym, vec![])` so it matches `law_shape` and
/// `zed-stage::decides` identity law patterns directly.
#[must_use]
pub(crate) fn ast_expr_to_theory_expr(
    ast: &AstArena,
    root: ExprId,
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
) -> Option<TheoryExpr> {
    let mut stack = vec![AstLowerStep::Visit(root)];
    let mut out: Vec<TheoryExpr> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            AstLowerStep::Visit(eid) => {
                visit_ast_expr(ast, eid, zero_arity_ops, interner, &mut stack, &mut out)?;
            }
            AstLowerStep::Unary(op) => {
                let arg = pop_theory_expr(&mut out);
                out.push(TheoryExpr::unary(op, arg));
            }
            AstLowerStep::Binary(op) => {
                let rhs = pop_theory_expr(&mut out);
                let lhs = pop_theory_expr(&mut out);
                out.push(TheoryExpr::binary(op, lhs, rhs));
            }
            AstLowerStep::Call(func, len) => {
                let args = pop_theory_many(&mut out, len);
                out.push(TheoryExpr::call(func, args));
            }
            AstLowerStep::Tuple(len) => {
                let elems = pop_theory_many(&mut out, len);
                out.push(TheoryExpr::Tuple(elems));
            }
            AstLowerStep::If => {
                let eb = pop_theory_expr(&mut out);
                let tb = pop_theory_expr(&mut out);
                let cond = pop_theory_expr(&mut out);
                out.push(TheoryExpr::If {
                    cond: Box::new(cond),
                    then_branch: Box::new(tb),
                    else_branch: Box::new(eb),
                });
            }
        }
    }
    out.pop()
}

fn visit_ast_expr(
    ast: &AstArena,
    eid: ExprId,
    zero_arity_ops: &FastHashSet<SymId>,
    interner: &Interner,
    stack: &mut Vec<AstLowerStep>,
    out: &mut Vec<TheoryExpr>,
) -> Option<()> {
    match ast.expr(eid)? {
        Expr::Annotated { expr: inner, .. } => stack.push(AstLowerStep::Visit(*inner)),
        Expr::Block { stmts, tail } if stmts.is_empty() => {
            stack.push(AstLowerStep::Visit((*tail)?));
        }
        Expr::Bool(b) => out.push(TheoryExpr::bool_lit(*b)),
        Expr::Int(sym) => {
            let cleaned: String = interner
                .resolve(*sym)?
                .chars()
                .filter(|&c| c != '_')
                .collect();
            out.push(TheoryExpr::int_lit(cleaned.parse::<i64>().ok()?));
        }
        Expr::Atom(a) => out.push(TheoryExpr::atom_lit(*a)),
        Expr::Name(s) => {
            if zero_arity_ops.contains(s) {
                out.push(TheoryExpr::call(*s, Vec::new()));
            } else {
                out.push(TheoryExpr::var(*s));
            }
        }
        Expr::Unary { op, operand } => {
            let uop = match op {
                UnaryOp::Neg => TheoryUnOp::Neg,
                UnaryOp::Not => TheoryUnOp::Not,
            };
            stack.push(AstLowerStep::Unary(uop));
            stack.push(AstLowerStep::Visit(*operand));
        }
        Expr::Binary { op, lhs, rhs } => {
            stack.push(AstLowerStep::Binary(map_bin_op(*op)?));
            stack.push(AstLowerStep::Visit(*rhs));
            stack.push(AstLowerStep::Visit(*lhs));
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } if interner.resolve(*method) == Some("implies") && args.len() == 1 => {
            stack.push(AstLowerStep::Binary(TheoryBinOp::Implies));
            stack.push(AstLowerStep::Visit(args[0].value?));
            stack.push(AstLowerStep::Visit(*receiver));
        }
        Expr::Call { callee, args } => push_ast_call(ast, *callee, args, stack)?,
        Expr::Tuple(items) => {
            stack.push(AstLowerStep::Tuple(items.len()));
            items
                .iter()
                .rev()
                .for_each(|&i| stack.push(AstLowerStep::Visit(i)));
        }
        Expr::If {
            cond,
            then_branch,
            else_branch: Some(eb),
        } => {
            stack.extend([
                AstLowerStep::If,
                AstLowerStep::Visit(*eb),
                AstLowerStep::Visit(*then_branch),
                AstLowerStep::Visit(*cond),
            ]);
        }
        _ => return None,
    }
    Some(())
}

fn push_ast_call(
    ast: &AstArena,
    callee: ExprId,
    args: &[zed_syntax::ast::CallArg],
    stack: &mut Vec<AstLowerStep>,
) -> Option<()> {
    let Some(Expr::Name(fn_sym)) = ast.expr(callee) else {
        return None;
    };
    stack.push(AstLowerStep::Call(*fn_sym, args.len()));
    for arg in args.iter().rev() {
        stack.push(AstLowerStep::Visit(arg.value?));
    }
    Some(())
}

const fn map_bin_op(op: BinOp) -> Option<TheoryBinOp> {
    match op {
        BinOp::Add => Some(TheoryBinOp::Add),
        BinOp::Sub => Some(TheoryBinOp::Sub),
        BinOp::Mul => Some(TheoryBinOp::Mul),
        BinOp::IntDiv => Some(TheoryBinOp::DivEuclid),
        BinOp::Mod => Some(TheoryBinOp::ModEuclid),
        BinOp::Eq => Some(TheoryBinOp::Eq),
        BinOp::Ne => Some(TheoryBinOp::Ne),
        BinOp::Lt => Some(TheoryBinOp::Lt),
        BinOp::Le => Some(TheoryBinOp::Le),
        BinOp::Gt => Some(TheoryBinOp::Gt),
        BinOp::Ge => Some(TheoryBinOp::Ge),
        BinOp::And => Some(TheoryBinOp::And),
        BinOp::Or => Some(TheoryBinOp::Or),
        _ => None,
    }
}

/// Peels leading `P => Q` premises from a lowered law expression.
pub(crate) fn peel_implication_premises(mut expr: TheoryExpr) -> (Vec<TheoryExpr>, TheoryExpr) {
    let mut premises = Vec::new();
    while let TheoryExpr::Binary {
        op: TheoryBinOp::Implies,
        lhs,
        rhs,
    } = &mut expr
    {
        let l = std::mem::replace(lhs.as_mut(), TheoryExpr::bool_lit(false));
        let r = std::mem::replace(rhs.as_mut(), TheoryExpr::bool_lit(false));
        premises.push(l);
        expr = r;
    }
    (premises, expr)
}

/// Structurally classifies a theory law's [`TheoryLawKind`].
#[must_use]
pub(crate) fn classify_theory_law_kind(
    binders: &[SymId],
    premises: &[TheoryExpr],
    conclusion: &TheoryExpr,
) -> TheoryLawKind {
    if !premises.is_empty() {
        return TheoryLawKind::Custom;
    }
    let TheoryExpr::Binary {
        op: TheoryBinOp::Eq,
        lhs,
        rhs,
    } = conclusion
    else {
        return TheoryLawKind::Custom;
    };
    if let Some(op) = detect_assoc(lhs, rhs, binders).or_else(|| detect_assoc(rhs, lhs, binders)) {
        return TheoryLawKind::Associative(op);
    }
    if let Some(op) = detect_comm(lhs, rhs, binders) {
        return TheoryLawKind::Commutative(op);
    }
    if let Some((op, id)) =
        detect_identity(lhs, rhs, binders).or_else(|| detect_identity(rhs, lhs, binders))
    {
        return TheoryLawKind::Identity { op, identity: id };
    }
    if let Some(op) = detect_idemp(lhs, rhs, binders).or_else(|| detect_idemp(rhs, lhs, binders)) {
        return TheoryLawKind::Idempotent(op);
    }
    TheoryLawKind::Custom
}

fn as_bin_call(e: &TheoryExpr) -> Option<(SymId, &TheoryExpr, &TheoryExpr)> {
    match e {
        TheoryExpr::Call { func, args } if args.len() == 2 => Some((*func, &args[0], &args[1])),
        _ => None,
    }
}

fn as_bvar(e: &TheoryExpr, binders: &[SymId]) -> Option<SymId> {
    match e {
        TheoryExpr::Var(s) if binders.contains(s) => Some(*s),
        _ => None,
    }
}

fn as_const_op(e: &TheoryExpr) -> Option<SymId> {
    match e {
        TheoryExpr::Call { func, args } if args.is_empty() => Some(*func),
        _ => None,
    }
}

fn detect_assoc(l: &TheoryExpr, r: &TheoryExpr, binders: &[SymId]) -> Option<SymId> {
    let (op1, ll, c1) = as_bin_call(l)?;
    let (op2, a1, b1) = as_bin_call(ll)?;
    let (op3, a2, rr) = as_bin_call(r)?;
    let (op4, b2, c2) = as_bin_call(rr)?;
    if op1 != op2 || op1 != op3 || op1 != op4 {
        return None;
    }
    let (va, vb, vc) = (
        as_bvar(a1, binders)?,
        as_bvar(b1, binders)?,
        as_bvar(c1, binders)?,
    );
    (va != vb
        && vb != vc
        && va != vc
        && as_bvar(a2, binders) == Some(va)
        && as_bvar(b2, binders) == Some(vb)
        && as_bvar(c2, binders) == Some(vc))
    .then_some(op1)
}

fn detect_comm(l: &TheoryExpr, r: &TheoryExpr, binders: &[SymId]) -> Option<SymId> {
    let (op1, a1, b1) = as_bin_call(l)?;
    let (op2, b2, a2) = as_bin_call(r)?;
    if op1 != op2 {
        return None;
    }
    let (va, vb) = (as_bvar(a1, binders)?, as_bvar(b1, binders)?);
    (va != vb && as_bvar(b2, binders) == Some(vb) && as_bvar(a2, binders) == Some(va))
        .then_some(op1)
}

fn detect_identity(l: &TheoryExpr, r: &TheoryExpr, binders: &[SymId]) -> Option<(SymId, SymId)> {
    let va = as_bvar(r, binders)?;
    let (op, x, y) = as_bin_call(l)?;
    if let Some(id) = as_const_op(x)
        && as_bvar(y, binders) == Some(va)
    {
        return Some((op, id));
    }
    if let Some(id) = as_const_op(y)
        && as_bvar(x, binders) == Some(va)
    {
        return Some((op, id));
    }
    None
}

fn detect_idemp(l: &TheoryExpr, r: &TheoryExpr, binders: &[SymId]) -> Option<SymId> {
    let va = as_bvar(r, binders)?;
    let (op, x, y) = as_bin_call(l)?;
    (as_bvar(x, binders) == Some(va) && as_bvar(y, binders) == Some(va)).then_some(op)
}

enum InlineStep<'a> {
    Visit(&'a TheoryExpr),
    Unary(TheoryUnOp),
    Binary(TheoryBinOp),
    Call(SymId, usize),
    Tuple(usize),
    If,
}

/// Strictly iteratively expands calls to concrete model operations in `expr`.
///
/// Returns `None` fail-closed if capture-avoiding substitution rejects a binder
/// conflict while inlining a model operation or `let` expression.
#[must_use]
pub(crate) fn inline_model_ops(
    expr: &TheoryExpr,
    op_bodies: &FastHashMap<SymId, ModelOpBody>,
) -> Option<TheoryExpr> {
    let mut stack = vec![InlineStep::Visit(expr)];
    let mut out: Vec<TheoryExpr> = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            InlineStep::Visit(node) => push_inline_visit(node, op_bodies, &mut stack, &mut out)?,
            InlineStep::Unary(op) => {
                let a = pop_theory_expr(&mut out);
                out.push(TheoryExpr::unary(op, a));
            }
            InlineStep::Binary(op) => {
                let rhs = pop_theory_expr(&mut out);
                let lhs = pop_theory_expr(&mut out);
                out.push(TheoryExpr::binary(op, lhs, rhs));
            }
            InlineStep::Call(func, len) => {
                let args = pop_theory_many(&mut out, len);
                if let Some(body_def) = op_bodies.get(&func)
                    && body_def.params.len() == args.len()
                {
                    let mut subst = FastHashMap::default();
                    for (&p, a) in body_def.params.iter().zip(args) {
                        subst.insert(p, a);
                    }
                    let inlined = subst_expr(&body_def.body, &subst, Span::synthetic()).ok()?;
                    out.push(inlined);
                } else {
                    out.push(TheoryExpr::call(func, args));
                }
            }
            InlineStep::Tuple(len) => {
                let elems = pop_theory_many(&mut out, len);
                out.push(TheoryExpr::Tuple(elems));
            }
            InlineStep::If => {
                let e = pop_theory_expr(&mut out);
                let t = pop_theory_expr(&mut out);
                let c = pop_theory_expr(&mut out);
                out.push(TheoryExpr::If {
                    cond: Box::new(c),
                    then_branch: Box::new(t),
                    else_branch: Box::new(e),
                });
            }
        }
    }
    out.pop()
}

fn push_inline_visit<'a>(
    node: &'a TheoryExpr,
    op_bodies: &FastHashMap<SymId, ModelOpBody>,
    stack: &mut Vec<InlineStep<'a>>,
    out: &mut Vec<TheoryExpr>,
) -> Option<()> {
    match node {
        TheoryExpr::Val(v) => out.push(TheoryExpr::Val(v.clone())),
        TheoryExpr::Var(s) => match op_bodies.get(s) {
            Some(b) if b.params.is_empty() => out.push(b.body.clone()),
            _ => out.push(TheoryExpr::Var(*s)),
        },
        TheoryExpr::Unary { op, arg } => {
            stack.extend([InlineStep::Unary(*op), InlineStep::Visit(arg)]);
        }
        TheoryExpr::Binary { op, lhs, rhs } => {
            stack.extend([
                InlineStep::Binary(*op),
                InlineStep::Visit(rhs),
                InlineStep::Visit(lhs),
            ]);
        }
        TheoryExpr::Call { func, args } => {
            stack.push(InlineStep::Call(*func, args.len()));
            args.iter()
                .rev()
                .for_each(|a| stack.push(InlineStep::Visit(a)));
        }
        TheoryExpr::Tuple(xs) => {
            stack.push(InlineStep::Tuple(xs.len()));
            xs.iter()
                .rev()
                .for_each(|x| stack.push(InlineStep::Visit(x)));
        }
        TheoryExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.extend([
                InlineStep::If,
                InlineStep::Visit(else_branch),
                InlineStep::Visit(then_branch),
                InlineStep::Visit(cond),
            ]);
        }
        TheoryExpr::Let { name, value, body } => {
            let mut map = FastHashMap::default();
            map.insert(*name, inline_model_ops(value, op_bodies)?);
            let sub = subst_expr(body, &map, Span::synthetic()).ok()?;
            out.push(inline_model_ops(&sub, op_bodies)?);
        }
    }
    Some(())
}
