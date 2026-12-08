//! Dead-branch-aware iterative AST expression walkers and `Expr::If` pruning
//! helpers backing [`crate::elab::reach`] (`R9-04b/tree-shake-pipeline-cg`).

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BinOp, BoundaryItem, Decl, DeclId, DisplayExpr, ElseArm, Expr, ExprId, IndexKey,
    InitTarget, MatchArm, ParBoolOp, Stmt, StmtId,
};
use zed_zir::{ConstVal, EdgeFact, ValueId, ZirType};

use crate::elab::block_plan::BranchSpec;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer};
use crate::elab::unwrap_annotated;
use crate::env::TypedUnit;

/// Returns `true` iff `arm` has a statically dead body guarded by a syntactic
/// `false` guard (`where false`), matching `lower_expr_else.rs` pruning 1-to-1
/// while staying immune to pass-0 loop-widening dead-branch marks on guardless arms.
#[must_use]
pub(crate) fn is_pruned_match_arm(ast: &AstArena, typed: &TypedUnit, arm: &MatchArm) -> bool {
    typed.is_branch_dead(arm.body)
        && arm
            .guard
            .is_some_and(|g| matches!(ast.expr(g), Some(Expr::Bool(false))))
}

/// Returns `true` iff a short-circuit `&&`/`||` expression has an absorbing
/// syntactic boolean literal on `lhs` (`false && ...` or `true || ...`) and a
/// statically dead `rhs`, matching `lower_expr_enter.rs` pruning 1-to-1.
#[must_use]
pub(crate) fn is_pruned_short_circuit_rhs(
    ast: &AstArena,
    typed: &TypedUnit,
    op: BinOp,
    lhs: ExprId,
    rhs: ExprId,
) -> bool {
    let absorbs = matches!(
        (op, ast.expr(lhs)),
        (BinOp::And, Some(Expr::Bool(false))) | (BinOp::Or, Some(Expr::Bool(true)))
    );
    absorbs && typed.is_branch_dead(rhs)
}

/// Returns `true` iff `base` is a pure literal/arithmetic expression tree with
/// zero calls, bindings, indexing, loops, division, or failure-atom literals,
/// guaranteeing it cannot produce any runtime or ambient failure atom.
#[must_use]
fn base_is_pure_atom_free_expr(ast: &AstArena, root: ExprId) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            return false;
        };
        match expr {
            Expr::Int(_) | Expr::Float(_) | Expr::Bool(_) | Expr::String(_) => {}
            Expr::Unary { operand, .. } | Expr::Annotated { expr: operand, .. } => {
                stack.push(*operand);
            }
            Expr::Binary {
                op:
                    BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge,
                lhs,
                rhs,
            } => {
                stack.push(*lhs);
                stack.push(*rhs);
            }
            Expr::Tuple(xs) | Expr::Array(xs) => stack.extend_from_slice(xs),
            _ => return false,
        }
    }
    true
}

/// Returns `true` iff an `Expr::Else` handler `arm` is provably unreachable
/// (both statically dead in `typed` and guarded by a pure atom-free `base`),
/// preserving all runtime/ambient failure handlers (`#stackOverflow`,
/// `#outOfBounds`, `#skippedByBreak`, `#notFound`, `#fuelExhausted`).
#[must_use]
pub(crate) fn is_pruned_else_arm(
    ast: &AstArena,
    typed: &TypedUnit,
    base: ExprId,
    arm: &ElseArm,
) -> bool {
    typed.is_branch_dead(arm.body) && base_is_pure_atom_free_expr(ast, base)
}

/// Returns the unique live branch of a syntactic literal-boolean `Expr::If`
/// whose opposite arm is statically dead (`Some(Some(expr))` or `Some(None)`
/// for a 1-arm `if false`), keyed strictly on the boolean literal so nested
/// literal `if`s inside dead outer subtrees never invert branch selection.
#[must_use]
fn pruned_literal_if_live_branch(
    ast: &AstArena,
    typed: &TypedUnit,
    cond: ExprId,
    then_branch: ExprId,
    else_branch: Option<ExprId>,
) -> Option<Option<ExprId>> {
    match ast.expr(cond) {
        Some(Expr::Bool(true)) if else_branch.is_some_and(|eb| typed.is_branch_dead(eb)) => {
            Some(Some(then_branch))
        }
        Some(Expr::Bool(false)) if typed.is_branch_dead(then_branch) => Some(else_branch),
        _ => None,
    }
}

/// Returns `true` iff `Expr::ParBool` statically folds to its absorbing boolean
/// constant in `lower_par_bool.rs` (excluding `@cryptosafe` full-scan nodes).
#[must_use]
pub(crate) fn is_folded_par_bool(
    typed: &TypedUnit,
    eid: ExprId,
    op: ParBoolOp,
    operands: &[ExprId],
) -> bool {
    if typed.is_cryptosafe_full_scan_par_bool(eid)
        || !operands.iter().any(|&o| typed.is_branch_dead(o))
    {
        return false;
    }
    let absorb_ty = if op == ParBoolOp::Or {
        typed.arena.bool_true
    } else {
        typed.arena.bool_false
    };
    typed.expr_type(eid) == Some(absorb_ty)
}

/// Enters an `Expr::If`, short-circuiting statically dead literal-boolean arms
/// without traversing any dead arm and otherwise scheduling full `AfterIfCond`.
#[expect(
    clippy::too_many_arguments,
    reason = "if-lowering threads ctx, cond, branches, edge fact, span, and iterative work/value stacks"
)]
pub(crate) fn enter_if_expr(
    ctx: &mut ZirLowerer<'_>,
    cond: ExprId,
    then_branch: ExprId,
    else_branch: Option<ExprId>,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) {
    if try_enter_pruned_if(
        ctx,
        cond,
        then_branch,
        else_branch,
        fact.clone(),
        span,
        work,
        vals,
    ) {
        return;
    }
    work.push(LowerStep::AfterIfCond {
        then_br: BranchSpec::Expr(then_branch),
        else_br: else_branch.map_or(BranchSpec::Unit, BranchSpec::Expr),
        fact,
        span,
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(cond));
}

#[expect(
    clippy::too_many_arguments,
    reason = "pruned-if lowering threads ctx, cond, branches, fact, span, and iterative work/value stacks"
)]
fn try_enter_pruned_if(
    ctx: &mut ZirLowerer<'_>,
    cond: ExprId,
    then_branch: ExprId,
    else_branch: Option<ExprId>,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> bool {
    let Some(live_expr) =
        pruned_literal_if_live_branch(ctx.ast, ctx.typed, cond, then_branch, else_branch)
    else {
        return false;
    };
    if matches!(work.last(), Some(LowerStep::PopNonTail))
        && matches!(fact.ty, ZirType::Record(_) | ZirType::Unknown)
    {
        // Preserve fresh `Gamma` ValueId identity under `ReadFacet` without lowering the dead arm.
        let live_br = live_expr.map_or(BranchSpec::Unit, BranchSpec::Expr);
        work.push(LowerStep::AfterIfCond {
            then_br: live_br,
            else_br: live_br,
            fact,
            span,
        });
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(cond));
        return true;
    }
    if let Some(live) = live_expr {
        work.push(LowerStep::EnterExpr(live));
    } else {
        let u = ctx.emit_const(
            ctx.cur_region,
            ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit),
            span,
        );
        vals.push(u);
    }
    // Emit and discard the literal boolean condition node so `PreSpecZir` preserves
    // `DeadPruning` opportunities for `zed-opt` while never traversing the dead arm.
    work.push(LowerStep::PopDiscard);
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(cond));
    true
}

pub(super) fn push_live_expr_children(
    ast: &AstArena,
    typed: &TypedUnit,
    eid: ExprId,
    out: &mut Vec<ExprId>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    if push_live_ctrl_children(ast, typed, eid, expr, out) {
        return;
    }
    push_live_value_children(expr, out);
}

fn push_live_ctrl_children(
    ast: &AstArena,
    typed: &TypedUnit,
    eid: ExprId,
    expr: &Expr,
    out: &mut Vec<ExprId>,
) -> bool {
    match expr {
        Expr::Binary {
            op: op @ (BinOp::And | BinOp::Or),
            lhs,
            rhs,
        } => {
            out.push(*lhs);
            if !is_pruned_short_circuit_rhs(ast, typed, *op, *lhs, *rhs) {
                out.push(*rhs);
            }
        }
        Expr::ParBool { op, operands } => {
            if !is_folded_par_bool(typed, eid, *op, operands) {
                out.extend_from_slice(operands);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            out.push(*cond);
            if let Some(live) =
                pruned_literal_if_live_branch(ast, typed, *cond, *then_branch, *else_branch)
            {
                out.extend(live);
            } else {
                out.push(*then_branch);
                out.extend(*else_branch);
            }
        }
        Expr::Else { expr: base, arms } => {
            out.push(*base);
            for a in arms {
                if !is_pruned_else_arm(ast, typed, *base, a) {
                    out.push(a.body);
                }
            }
        }
        Expr::Match { scrutinee, arms } => {
            out.push(*scrutinee);
            let all_pruned = arms.iter().all(|a| is_pruned_match_arm(ast, typed, a));
            for a in arms {
                if !all_pruned && is_pruned_match_arm(ast, typed, a) {
                    continue;
                }
                out.extend(a.guard);
                out.push(a.body);
            }
        }
        Expr::Block { stmts, tail } => push_block_live_exprs(ast, stmts, *tail, out),
        _ => return false,
    }
    true
}

fn push_live_value_children(expr: &Expr, out: &mut Vec<ExprId>) {
    match expr {
        Expr::Unary { operand: e, .. }
        | Expr::Annotated { expr: e, .. }
        | Expr::Is { expr: e, .. }
        | Expr::Field { receiver: e, .. }
        | Expr::SafeField { receiver: e, .. }
        | Expr::ReadFacet { receiver: e, .. }
        | Expr::Loop { body: e, .. } => out.push(*e),
        Expr::Binary { lhs: a, rhs: b, .. }
        | Expr::InfixCall { lhs: a, rhs: b, .. }
        | Expr::Index {
            receiver: a,
            index: b,
        } => out.extend([*a, *b]),
        Expr::Range { start, end, .. } => {
            out.push(*start);
            out.extend(*end);
        }
        Expr::Tuple(xs) | Expr::Array(xs) | Expr::Display(DisplayExpr::Set(xs)) => {
            out.extend_from_slice(xs);
        }
        Expr::StringInterp { parts, .. } => {
            for p in parts {
                if let zed_syntax::ast::StringPart::Hole(h) = *p {
                    out.push(h);
                }
            }
        }
        Expr::Display(DisplayExpr::Map(ps)) => {
            for &(k, v) in ps {
                out.extend([k, v]);
            }
        }
        Expr::Record(fs) => out.extend(fs.iter().filter_map(|f| f.value)),
        Expr::Call { callee: c, args }
        | Expr::MethodCall {
            receiver: c, args, ..
        }
        | Expr::MutMethodCall {
            receiver: c, args, ..
        }
        | Expr::WithFacet { base: c, args, .. } => {
            out.push(*c);
            out.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::Lambda { params, body } => {
            out.extend(params.iter().filter_map(|p| p.default));
            out.push(*body);
        }
        Expr::With { base, updates } => {
            out.push(*base);
            out.extend(updates.iter().map(|u| u.value));
        }
        Expr::For { gens, guard, body } => {
            out.extend(gens.iter().map(|g| g.iter));
            out.extend(*guard);
            out.push(*body);
        }
        _ => {}
    }
}

fn push_block_live_exprs(
    ast: &AstArena,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    out: &mut Vec<ExprId>,
) {
    for &sid in stmts {
        let Some(stmt) = ast.stmt(sid) else {
            continue;
        };
        match stmt {
            Stmt::Bind { value: e, .. }
            | Stmt::While(e)
            | Stmt::Until(e)
            | Stmt::Emit {
                target: None,
                value: e,
            }
            | Stmt::Expr(e) => {
                out.push(*e);
            }
            Stmt::Push { target, value }
            | Stmt::Emit {
                target: Some(target),
                value,
            } => {
                out.push(*value);
                out.extend_from_slice(&target.keys);
            }
            Stmt::Initial { target, value, .. } => {
                out.push(*value);
                if let InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } =
                    target
                {
                    push_index_keys(keys, out);
                }
            }
            Stmt::IndexedDef {
                keys,
                value,
                boundaries,
                ..
            } => push_indexed_def_exprs(keys, *value, boundaries, out),
            Stmt::Return(es) => out.extend_from_slice(es),
            Stmt::Decl(raw) => push_local_decl_exprs(ast, *raw, out),
            Stmt::Break | Stmt::Error => {}
        }
    }
    out.extend(tail);
}

fn push_local_decl_exprs(ast: &AstArena, raw: DeclId, out: &mut Vec<ExprId>) {
    let did = unwrap_annotated(ast, raw);
    match ast.decl(did) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            out.extend(params.iter().filter_map(|p| p.default));
            out.push(*body);
        }
        Some(Decl::Bind { value: e, .. } | Decl::Expr(e)) => out.push(*e),
        Some(Decl::Push { target, value }) => {
            out.push(*value);
            out.extend_from_slice(&target.keys);
        }
        Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => push_indexed_def_exprs(keys, *value, boundaries, out),
        _ => {}
    }
}

pub(super) fn push_indexed_def_exprs(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    out: &mut Vec<ExprId>,
) {
    push_index_keys(keys, out);
    out.push(value);
    for b in boundaries {
        push_index_keys(&b.keys, out);
        out.push(b.value);
    }
}

fn push_index_keys(keys: &[IndexKey], out: &mut Vec<ExprId>) {
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => out.push(iter),
            IndexKey::Expr { expr, .. } => out.push(expr),
        }
    }
}
