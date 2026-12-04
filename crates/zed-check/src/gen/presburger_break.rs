//! Iterative `O(V + E)` Presburger `break;` reach-condition extraction
//! (`design/03-04 §4.4`) backing [`super::synthesize_loop_step_count`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BinOp, Decl, Expr, ExprId, Stmt, StmtId, UnaryOp, is_primed_name, primed_base_name,
};

use super::{ClosedFormLen, InductionVar, extract_const_i64, match_presburger_stop_cmp};

#[derive(Clone, Copy)]
enum ReachClause {
    Pred { cond: ExprId, negated: bool },
    Opaque,
}

enum BreakWalk {
    Stmt(StmtId),
    Expr(ExprId),
    PushClause(ReachClause),
    PopClause,
}

/// Scans `body` iteratively (`O(V + E)`, zero recursion) to synthesize closed-form
/// Presburger step counts for every `break;` stop statement owned by the loop,
/// also reporting whether any `return` statement appears in the loop body.
pub(super) fn collect_break_step_forms(
    arena: &AstArena,
    interner: &Interner,
    body: ExprId,
    inductions: &FastHashMap<SymId, InductionVar>,
    non_invariant: &FastHashSet<SymId>,
) -> (FastHashMap<StmtId, Option<ClosedFormLen>>, bool) {
    let mut out: FastHashMap<StmtId, Option<ClosedFormLen>> = FastHashMap::default();
    let mut has_return = false;
    let mut clauses: Vec<ReachClause> = Vec::new();
    let mut work: Vec<BreakWalk> = Vec::new();
    seed_body_walk(arena, body, &mut work);

    while let Some(task) = work.pop() {
        match task {
            BreakWalk::PushClause(c) => clauses.push(c),
            BreakWalk::PopClause => {
                let _ = clauses.pop();
            }
            BreakWalk::Stmt(sid) => visit_break_stmt(
                arena,
                interner,
                sid,
                &clauses,
                inductions,
                non_invariant,
                &mut work,
                &mut out,
                &mut has_return,
            ),
            BreakWalk::Expr(eid) => visit_break_expr(arena, eid, &mut work),
        }
    }
    (out, has_return)
}

fn seed_body_walk(arena: &AstArena, body: ExprId, work: &mut Vec<BreakWalk>) {
    if let Some(Expr::Block { stmts, tail }) = arena.expr(body) {
        if let Some(t) = *tail {
            work.push(BreakWalk::Expr(t));
        }
        for &s in stmts.iter().rev() {
            work.push(BreakWalk::Stmt(s));
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative break-reach statement visitor threads clause stack, induction tables, worklist, and outputs"
)]
fn visit_break_stmt(
    arena: &AstArena,
    interner: &Interner,
    sid: StmtId,
    clauses: &[ReachClause],
    inductions: &FastHashMap<SymId, InductionVar>,
    non_invariant: &FastHashSet<SymId>,
    work: &mut Vec<BreakWalk>,
    out: &mut FastHashMap<StmtId, Option<ClosedFormLen>>,
    has_return: &mut bool,
) {
    let Some(stmt) = arena.stmt(sid) else {
        return;
    };
    match stmt {
        Stmt::Break => {
            let cf = eval_reach_clauses(arena, interner, clauses, inductions, non_invariant);
            out.insert(sid, cf);
        }
        Stmt::Return(vals) => {
            *has_return = true;
            for &v in vals.iter().rev() {
                work.push(BreakWalk::Expr(v));
            }
        }
        Stmt::Bind { value, .. } | Stmt::Push { value, .. } => {
            work.push(BreakWalk::Expr(*value));
        }
        Stmt::Expr(eid) => work.push(BreakWalk::Expr(*eid)),
        Stmt::Decl(raw_did) => {
            let mut did = *raw_did;
            while let Some(Decl::Annotated { decl, .. }) = arena.decl(did) {
                did = *decl;
            }
            if let Some(Decl::Bind { value, .. } | Decl::Push { value, .. } | Decl::Expr(value)) =
                arena.decl(did)
            {
                work.push(BreakWalk::Expr(*value));
            }
        }
        _ => {}
    }
}

fn visit_break_expr(arena: &AstArena, eid: ExprId, work: &mut Vec<BreakWalk>) {
    let Some(expr) = arena.expr(eid) else {
        return;
    };
    match expr {
        Expr::Loop { .. } | Expr::For { .. } | Expr::Lambda { .. } => {}
        Expr::Block { stmts, tail } => {
            if let Some(t) = *tail {
                work.push(BreakWalk::Expr(t));
            }
            for &s in stmts.iter().rev() {
                work.push(BreakWalk::Stmt(s));
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(eb) = *else_branch {
                work.push(BreakWalk::PopClause);
                work.push(BreakWalk::Expr(eb));
                work.push(BreakWalk::PushClause(ReachClause::Pred {
                    cond: *cond,
                    negated: true,
                }));
            }
            work.push(BreakWalk::PopClause);
            work.push(BreakWalk::Expr(*then_branch));
            work.push(BreakWalk::PushClause(ReachClause::Pred {
                cond: *cond,
                negated: false,
            }));
            work.push(BreakWalk::Expr(*cond));
        }
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                work.push(BreakWalk::PopClause);
                work.push(BreakWalk::Expr(arm.body));
                if let Some(g) = arm.guard {
                    work.push(BreakWalk::Expr(g));
                }
                work.push(BreakWalk::PushClause(ReachClause::Opaque));
            }
            work.push(BreakWalk::Expr(*scrutinee));
        }
        Expr::Else { expr: base, arms } => {
            for arm in arms.iter().rev() {
                work.push(BreakWalk::PopClause);
                work.push(BreakWalk::Expr(arm.body));
                work.push(BreakWalk::PushClause(ReachClause::Opaque));
            }
            work.push(BreakWalk::Expr(*base));
        }
        _ => {
            let mut kids = Vec::new();
            crate::gen_check::boundary_expr::push_expr_children(arena, expr, &mut kids);
            if !kids.is_empty() {
                work.push(BreakWalk::PopClause);
                for k in kids.into_iter().rev() {
                    work.push(BreakWalk::Expr(k));
                }
                work.push(BreakWalk::PushClause(ReachClause::Opaque));
            }
        }
    }
}

fn eval_reach_clauses(
    arena: &AstArena,
    interner: &Interner,
    clauses: &[ReachClause],
    inductions: &FastHashMap<SymId, InductionVar>,
    non_invariant: &FastHashSet<SymId>,
) -> Option<ClosedFormLen> {
    if clauses.is_empty() {
        return Some(ClosedFormLen::ExactConst(1));
    }
    if let [ReachClause::Pred { cond, negated }] = clauses {
        return eval_break_pred(arena, interner, *cond, *negated, inductions, non_invariant)
            .map(|(cf, _)| cf);
    }
    let mut max_const = 1u64;
    for clause in clauses {
        let ReachClause::Pred { cond, negated } = *clause else {
            return None;
        };
        let (cf, upward_closed) =
            eval_break_pred(arena, interner, cond, negated, inductions, non_invariant)?;
        if !upward_closed {
            return None;
        }
        max_const = max_const.max(cf.exact_const()?);
    }
    Some(ClosedFormLen::ExactConst(max_const))
}

enum PredStep {
    Eval { cond: ExprId, negated: bool },
    CombineOr,
    CombineAnd,
}

fn eval_break_pred(
    arena: &AstArena,
    interner: &Interner,
    root_cond: ExprId,
    root_negated: bool,
    inductions: &FastHashMap<SymId, InductionVar>,
    non_invariant: &FastHashSet<SymId>,
) -> Option<(ClosedFormLen, bool)> {
    let mut steps = vec![PredStep::Eval {
        cond: root_cond,
        negated: root_negated,
    }];
    let mut vals: Vec<(ClosedFormLen, bool)> = Vec::new();

    while let Some(step) = steps.pop() {
        match step {
            PredStep::CombineOr => {
                let (right_cf, r_up) = vals.pop()?;
                let (left_cf, l_up) = vals.pop()?;
                vals.push((ClosedFormLen::Min(vec![left_cf, right_cf]), l_up && r_up));
            }
            PredStep::CombineAnd => {
                let (right_cf, r_up) = vals.pop()?;
                let (left_cf, l_up) = vals.pop()?;
                if !l_up || !r_up {
                    return None;
                }
                let exact = left_cf.exact_const()?.max(right_cf.exact_const()?);
                vals.push((ClosedFormLen::ExactConst(exact), true));
            }
            PredStep::Eval {
                mut cond,
                mut negated,
            } => {
                while let Some(Expr::Unary {
                    op: UnaryOp::Not,
                    operand,
                }) = arena.expr(cond)
                {
                    cond = *operand;
                    negated = !negated;
                }
                let Expr::Binary { op, lhs, rhs } = arena.expr(cond)? else {
                    return None;
                };
                let comb = if (*op == BinOp::Or && !negated) || (*op == BinOp::And && negated) {
                    Some(PredStep::CombineOr)
                } else if (*op == BinOp::And && !negated) || (*op == BinOp::Or && negated) {
                    Some(PredStep::CombineAnd)
                } else {
                    None
                };
                if let Some(c_step) = comb {
                    steps.push(c_step);
                    steps.push(PredStep::Eval {
                        cond: *rhs,
                        negated,
                    });
                    steps.push(PredStep::Eval {
                        cond: *lhs,
                        negated,
                    });
                } else {
                    vals.push(eval_leaf_break_cmp(
                        arena,
                        interner,
                        (*op, *lhs, *rhs),
                        negated,
                        inductions,
                        non_invariant,
                    )?);
                }
            }
        }
    }
    vals.pop()
}

fn eval_leaf_break_cmp(
    arena: &AstArena,
    interner: &Interner,
    cmp: (BinOp, ExprId, ExprId),
    negated: bool,
    inductions: &FastHashMap<SymId, InductionVar>,
    non_invariant: &FastHashSet<SymId>,
) -> Option<(ClosedFormLen, bool)> {
    let (op, lhs, rhs) = cmp;
    let (var_sym, is_primed, bound_expr, raw_op) =
        match_cmp_var_bound(arena, interner, op, lhs, rhs, inductions, non_invariant)?;
    if is_primed {
        return None;
    }
    let pos_op = if negated {
        negate_cmp_op(raw_op)?
    } else {
        raw_op
    };
    let ind = *inductions.get(&var_sym)?;
    let bound_const = extract_const_i64(arena, interner, bound_expr);
    let cf = match_presburger_stop_cmp(ind, false, bound_expr, bound_const, pos_op, true)?;
    Some((cf, pos_op != BinOp::Eq))
}

const fn negate_cmp_op(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Lt => Some(BinOp::Ge),
        BinOp::Le => Some(BinOp::Gt),
        BinOp::Gt => Some(BinOp::Le),
        BinOp::Ge => Some(BinOp::Lt),
        BinOp::Ne => Some(BinOp::Eq),
        _ => None,
    }
}

pub(super) fn body_has_return(arena: &AstArena, body: ExprId) -> bool {
    let mut stack = vec![body];
    while let Some(eid) = stack.pop() {
        let Some(expr) = arena.expr(eid) else {
            continue;
        };
        if matches!(expr, Expr::Loop { .. } | Expr::Lambda { .. }) {
            continue;
        }
        if let Expr::Block { stmts, tail } = expr {
            stack.extend(*tail);
            for &sid in stmts {
                if matches!(arena.stmt(sid), Some(Stmt::Return(_))) {
                    return true;
                }
            }
        }
        crate::gen_check::boundary_expr::push_expr_children(arena, expr, &mut stack);
    }
    false
}

pub(super) fn match_cmp_var_bound(
    arena: &AstArena,
    interner: &Interner,
    op: BinOp,
    lhs: ExprId,
    rhs: ExprId,
    inductions: &FastHashMap<SymId, InductionVar>,
    non_invariant: &FastHashSet<SymId>,
) -> Option<(SymId, bool, ExprId, BinOp)> {
    let supported = matches!(
        op,
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne
    );
    if !supported {
        return None;
    }
    if let Some((sym, primed)) = match_induction_expr(arena, interner, lhs, inductions)
        && is_loop_invariant_bound(arena, interner, rhs, non_invariant)
    {
        return Some((sym, primed, rhs, op));
    }
    let flipped = match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        BinOp::Eq => BinOp::Eq,
        BinOp::Ne => BinOp::Ne,
        _ => return None,
    };
    if let Some((sym, primed)) = match_induction_expr(arena, interner, rhs, inductions)
        && is_loop_invariant_bound(arena, interner, lhs, non_invariant)
    {
        return Some((sym, primed, lhs, flipped));
    }
    None
}

fn match_induction_expr(
    arena: &AstArena,
    interner: &Interner,
    eid: ExprId,
    inductions: &FastHashMap<SymId, InductionVar>,
) -> Option<(SymId, bool)> {
    let Expr::Name(sym) = arena.expr(eid)? else {
        return None;
    };
    if inductions.contains_key(sym) {
        return Some((*sym, false));
    }
    let base = is_primed_name(interner, *sym)?;
    inductions.contains_key(&base).then_some((base, true))
}

fn is_loop_invariant_bound(
    arena: &AstArena,
    interner: &Interner,
    eid: ExprId,
    non_invariant: &FastHashSet<SymId>,
) -> bool {
    if extract_const_i64(arena, interner, eid).is_some() {
        return true;
    }
    matches!(
        arena.expr(eid),
        Some(Expr::Name(s)) if !non_invariant.contains(s) && primed_base_name(interner, *s).is_none()
    )
}
