//! Structured block planning and diverging-return analysis shared by
//! `ZirLowerer` and `KernelLowerer`.

use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, Stmt, StmtId};

/// Returns `true` when evaluating `root` is guaranteed to exit via `return`
/// on every control-flow path (checked iteratively without recursion).
#[must_use]
pub(crate) fn expr_always_returns(ast: &AstArena, root: ExprId) -> bool {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            return false;
        };
        match expr {
            Expr::Block { stmts, tail } => {
                let mut found_div = false;
                for &sid in stmts {
                    match ast.stmt(sid) {
                        Some(Stmt::Return(_)) => {
                            found_div = true;
                            break;
                        }
                        Some(Stmt::Expr(sub)) if expr_always_returns(ast, *sub) => {
                            found_div = true;
                            break;
                        }
                        _ => {}
                    }
                }
                if !found_div {
                    let Some(t) = tail else {
                        return false;
                    };
                    stack.push(*t);
                }
            }
            Expr::If {
                then_branch,
                else_branch: Some(eb),
                ..
            } => {
                stack.push(*then_branch);
                stack.push(*eb);
            }
            _ => return false,
        }
    }
    true
}

/// Branch body representation shared by regular `if` and guard-clause blocks.
#[derive(Clone, Debug)]
pub(crate) enum BranchSpec {
    /// A single AST expression.
    Expr(ExprId),
    /// Remaining block statements plus optional tail expression.
    Seq {
        stmts: Vec<StmtId>,
        tail: Option<ExprId>,
        prefix_discard: Option<ExprId>,
        span: Span,
    },
    /// Unit literal `()` (missing `else` branch).
    Unit,
}

/// Structured plan for lowering a block without discarding guard-clause
/// early returns or lowering dead statements after `return`.
pub(crate) struct BlockPlan {
    /// Prefix statements executed before the block's terminating construct.
    pub(crate) prefix_stmts: Vec<StmtId>,
    /// Terminating construct (optional tail expr, direct return, or guard `if`).
    pub(crate) ending: BlockEnding,
}

/// How a planned block terminates.
pub(crate) enum BlockEnding {
    /// Normal optional tail expression (or `()` when `None`).
    Tail(Option<ExprId>),
    /// Direct `Stmt::Return` statement (trailing dead statements omitted).
    DirectReturn(StmtId),
    /// Guard-clause `if` whose diverging branch returns and whose surviving
    /// branch continues with the remaining statements of the block.
    GuardIf {
        cond: ExprId,
        then_spec: BranchSpec,
        else_spec: BranchSpec,
        span: Span,
    },
}

/// Plans a block's statements in source order, lifting guard-clause diverging
/// `if` statements so the surviving branch runs the remaining statements and
/// stopping cleanly at `Stmt::Return` or any diverging statement.
#[must_use]
pub(crate) fn plan_block(
    ast: &AstArena,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    span: Span,
) -> BlockPlan {
    let mut prefix = Vec::with_capacity(stmts.len());
    for (i, &sid) in stmts.iter().enumerate() {
        let Some(stmt) = ast.stmt(sid) else {
            continue;
        };
        match stmt {
            Stmt::Return(_) => {
                return BlockPlan {
                    prefix_stmts: prefix,
                    ending: BlockEnding::DirectReturn(sid),
                };
            }
            Stmt::Expr(eid) => {
                if let Some(ending) =
                    try_plan_diverging_expr(ast, *eid, &stmts[i + 1..], tail, span)
                {
                    return BlockPlan {
                        prefix_stmts: prefix,
                        ending,
                    };
                }
                prefix.push(sid);
            }
            _ => prefix.push(sid),
        }
    }
    BlockPlan {
        prefix_stmts: prefix,
        ending: BlockEnding::Tail(tail),
    }
}

fn try_plan_diverging_expr(
    ast: &AstArena,
    eid: ExprId,
    rest_stmts: &[StmtId],
    tail: Option<ExprId>,
    span: Span,
) -> Option<BlockEnding> {
    if let Some(Expr::If {
        cond,
        then_branch,
        else_branch,
    }) = ast.expr(eid)
    {
        let then_ret = expr_always_returns(ast, *then_branch);
        let else_ret = else_branch.is_some_and(|eb| expr_always_returns(ast, eb));
        if then_ret && else_ret {
            return Some(BlockEnding::Tail(Some(eid)));
        }
        if then_ret {
            let rest = BranchSpec::Seq {
                stmts: rest_stmts.to_vec(),
                tail,
                prefix_discard: *else_branch,
                span,
            };
            return Some(BlockEnding::GuardIf {
                cond: *cond,
                then_spec: BranchSpec::Expr(*then_branch),
                else_spec: rest,
                span: ast.expr_span(eid).unwrap_or(span),
            });
        }
        if let Some(eb) = else_branch
            && else_ret
        {
            let rest = BranchSpec::Seq {
                stmts: rest_stmts.to_vec(),
                tail,
                prefix_discard: Some(*then_branch),
                span,
            };
            return Some(BlockEnding::GuardIf {
                cond: *cond,
                then_spec: rest,
                else_spec: BranchSpec::Expr(*eb),
                span: ast.expr_span(eid).unwrap_or(span),
            });
        }
    } else if expr_always_returns(ast, eid) {
        return Some(BlockEnding::Tail(Some(eid)));
    }
    None
}
