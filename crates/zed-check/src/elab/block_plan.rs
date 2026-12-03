//! Structured block planning and diverging-return analysis shared by
//! `ZirLowerer` and `KernelLowerer`.

use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, Expr, ExprId, Stmt, StmtId};
use zed_types::{TypeArena, TypeId, TypeNode};

use crate::elab::unwrap_annotated;
use crate::env::TypedUnit;
use crate::infer_ctrl::wild::has_explicit_loose_atoms;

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
    /// Fallible discarded statement (`_ = e;`, `a, _ = e;`, bare `e;`, or
    /// `prefix_discard`) whose discarded value(s) may evaluate to a loose atom.
    GuardDiscard {
        value_expr: ExprId,
        targets: Vec<BindTarget>,
        wild_tuple_slots: Option<Vec<usize>>,
        rest_stmts: Vec<StmtId>,
        tail: Option<ExprId>,
        stmt_span: Span,
    },
}

/// Returns `true` when `eid` has a statically inferred type containing explicit
/// loose failure atoms.
#[must_use]
pub(crate) fn expr_has_loose_atoms(typed: &TypedUnit, eid: ExprId) -> bool {
    typed
        .expr_type(eid)
        .is_some_and(|ty| has_explicit_loose_atoms(&typed.arena, ty))
}

/// Returns `true` when tuple slot `slot_idx` of `ty` (across any union of
/// `arity`-tuples) may contain explicit loose failure atoms.
#[must_use]
pub(crate) fn tuple_slot_has_loose_atoms(
    arena: &TypeArena,
    ty: TypeId,
    arity: usize,
    slot_idx: usize,
) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        let Some(node) = arena.get(cur) else {
            continue;
        };
        match node {
            TypeNode::Tuple(items) if items.len() == arity => {
                if has_explicit_loose_atoms(arena, items[slot_idx]) {
                    return true;
                }
            }
            TypeNode::Union(items) => stack.extend(items.iter().copied()),
            _ => {}
        }
    }
    false
}

/// Returns the left-to-right indices of `BindTarget::Wild` tuple slots in
/// `targets` whose projected types may carry explicit loose failure atoms.
#[must_use]
pub(crate) fn wild_tuple_atom_slots(
    typed: &TypedUnit,
    targets: &[BindTarget],
    value_expr: ExprId,
) -> Vec<usize> {
    if targets.len() <= 1 {
        return Vec::new();
    }
    let Some(ty) = typed.expr_type(value_expr) else {
        return Vec::new();
    };
    let arity = targets.len();
    targets
        .iter()
        .enumerate()
        .filter_map(|(idx, target)| {
            (matches!(target, BindTarget::Wild)
                && tuple_slot_has_loose_atoms(&typed.arena, ty, arity, idx))
            .then_some(idx)
        })
        .collect()
}

/// Plans a block for ZIR lowering, splitting at both guard-clause diverging
/// `if` statements and fallible discarded statements so loose atoms propagate
/// through RVSDG `Gamma` control flow.
#[must_use]
pub(crate) fn plan_block_with_types(
    ast: &AstArena,
    typed: &TypedUnit,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    prefix_discard: Option<ExprId>,
    span: Span,
) -> (Option<ExprId>, BlockPlan) {
    if let Some(pe) = prefix_discard
        && expr_has_loose_atoms(typed, pe)
    {
        return (
            None,
            BlockPlan {
                prefix_stmts: Vec::new(),
                ending: guard_single_discard(
                    pe,
                    Vec::new(),
                    stmts,
                    tail,
                    ast.expr_span(pe).unwrap_or(span),
                ),
            },
        );
    }
    let mut prefix = Vec::with_capacity(stmts.len());
    for (i, &sid) in stmts.iter().enumerate() {
        let Some(stmt) = ast.stmt(sid) else {
            continue;
        };
        let sspan = ast.stmt_span(sid).unwrap_or(span);
        let rest = &stmts[i + 1..];
        let ending = match stmt {
            Stmt::Return(_) => Some(BlockEnding::DirectReturn(sid)),
            Stmt::Expr(eid) => try_plan_diverging_expr(ast, *eid, rest, tail, span).or_else(|| {
                expr_has_loose_atoms(typed, *eid)
                    .then(|| guard_single_discard(*eid, Vec::new(), rest, tail, sspan))
            }),
            Stmt::Bind { targets, value, .. } => {
                try_plan_bind_discard(typed, targets, *value, rest, tail, sspan)
            }
            Stmt::Decl(raw_did) => {
                let inner_id = unwrap_annotated(ast, *raw_did);
                let dspan = ast.decl_span(inner_id).unwrap_or(sspan);
                match ast.decl(inner_id) {
                    Some(Decl::Expr(eid)) => try_plan_diverging_expr(ast, *eid, rest, tail, span)
                        .or_else(|| {
                            expr_has_loose_atoms(typed, *eid)
                                .then(|| guard_single_discard(*eid, Vec::new(), rest, tail, dspan))
                        }),
                    Some(Decl::Bind { targets, value, .. }) => {
                        try_plan_bind_discard(typed, targets, *value, rest, tail, dspan)
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(ending) = ending {
            return (
                prefix_discard,
                BlockPlan {
                    prefix_stmts: prefix,
                    ending,
                },
            );
        }
        prefix.push(sid);
    }
    (
        prefix_discard,
        BlockPlan {
            prefix_stmts: prefix,
            ending: BlockEnding::Tail(tail),
        },
    )
}

fn guard_single_discard(
    value_expr: ExprId,
    targets: Vec<BindTarget>,
    rest_stmts: &[StmtId],
    tail: Option<ExprId>,
    stmt_span: Span,
) -> BlockEnding {
    BlockEnding::GuardDiscard {
        value_expr,
        targets,
        wild_tuple_slots: None,
        rest_stmts: rest_stmts.to_vec(),
        tail,
        stmt_span,
    }
}

fn try_plan_bind_discard(
    typed: &TypedUnit,
    targets: &[BindTarget],
    value: ExprId,
    rest: &[StmtId],
    tail: Option<ExprId>,
    stmt_span: Span,
) -> Option<BlockEnding> {
    if targets.len() == 1
        && matches!(targets[0], BindTarget::Wild)
        && expr_has_loose_atoms(typed, value)
    {
        return Some(guard_single_discard(
            value,
            targets.to_vec(),
            rest,
            tail,
            stmt_span,
        ));
    }
    let wild_slots = wild_tuple_atom_slots(typed, targets, value);
    if !wild_slots.is_empty() {
        return Some(BlockEnding::GuardDiscard {
            value_expr: value,
            targets: targets.to_vec(),
            wild_tuple_slots: Some(wild_slots),
            rest_stmts: rest.to_vec(),
            tail,
            stmt_span,
        });
    }
    None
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
            Stmt::Decl(raw_did) => {
                let inner_id = unwrap_annotated(ast, *raw_did);
                if let Some(Decl::Expr(eid)) = ast.decl(inner_id)
                    && let Some(ending) =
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
