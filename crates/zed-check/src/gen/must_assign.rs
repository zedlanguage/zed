//! Iterative non-breaking-path must-assign analysis for generation variables
//! (`design/03-04 §4.1`).

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, Expr, ExprId, ForGen, Stmt, StmtId, extract_mut_root_var,
    is_primed_name, primed_base_name,
};

use crate::gen_check::boundary_expr::extract_const_range_interval;

/// Result of iterative must-assign analysis over all non-breaking step paths (`§4.1`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MustAssignResult {
    /// Generation variables guaranteed updated on every non-breaking path through the step.
    pub definitely_updated: FastHashSet<SymId>,
    /// True when the entire body unconditionally terminates via `break;` or `return`.
    pub always_exits: bool,
}

#[derive(Clone, Debug, Default)]
struct MustState {
    definitely_updated: FastHashSet<SymId>,
    always_exits: bool,
    may_break_inner: bool,
}

enum MustTask {
    EvalExpr(ExprId),
    EvalStmt(StmtId),
    EvalDecl(DeclId),
    PushFixed(MustState),
    JoinSeq(usize),
    JoinArms { count: usize, has_else: bool },
    EnterFor,
    FinishFor,
}

/// Iteratively computes which generation variables are guaranteed updated on
/// every non-breaking path through `body` (paths ending in `break;` or `return`
/// are exempt per `design/03-04 §4.1`).
#[must_use]
pub fn analyze_must_assign(
    arena: &AstArena,
    interner: &Interner,
    body: ExprId,
) -> MustAssignResult {
    let mut tasks = vec![MustTask::EvalExpr(body)];
    let mut results: Vec<MustState> = Vec::new();
    let mut for_depth: u32 = 0;
    while let Some(task) = tasks.pop() {
        match task {
            MustTask::EnterFor => for_depth = for_depth.saturating_add(1),
            MustTask::FinishFor => {
                for_depth = for_depth.saturating_sub(1);
                let res = results.pop().unwrap_or_default();
                let out = if res.may_break_inner {
                    MustState::default()
                } else {
                    MustState {
                        definitely_updated: res.definitely_updated,
                        always_exits: res.always_exits,
                        may_break_inner: false,
                    }
                };
                results.push(out);
            }
            MustTask::EvalExpr(eid) => {
                step_must_expr(arena, interner, eid, &mut tasks, &mut results);
            }
            MustTask::EvalStmt(sid) => {
                step_must_stmt(
                    arena,
                    interner,
                    sid,
                    for_depth > 0,
                    &mut tasks,
                    &mut results,
                );
            }
            MustTask::EvalDecl(did) => {
                step_must_decl(arena, interner, did, &mut tasks, &mut results);
            }
            MustTask::PushFixed(res) => results.push(res),
            MustTask::JoinSeq(count) => {
                let start = results.len().saturating_sub(count);
                let items: Vec<MustState> = results.drain(start..).collect();
                results.push(merge_seq_must_assign(items));
            }
            MustTask::JoinArms { count, has_else } => {
                let start = results.len().saturating_sub(count);
                let arms: Vec<MustState> = results.drain(start..).collect();
                results.push(merge_arms_must_assign(arms, has_else));
            }
        }
    }
    let final_st = results.pop().unwrap_or_default();
    MustAssignResult {
        definitely_updated: final_st.definitely_updated,
        always_exits: final_st.always_exits,
    }
}

fn step_must_expr(
    arena: &AstArena,
    interner: &Interner,
    eid: ExprId,
    tasks: &mut Vec<MustTask>,
    results: &mut Vec<MustState>,
) {
    match arena.expr(eid) {
        Some(Expr::Block { stmts, tail }) => {
            tasks.push(MustTask::JoinSeq(stmts.len() + usize::from(tail.is_some())));
            if let Some(t) = *tail {
                tasks.push(MustTask::EvalExpr(t));
            }
            for &s in stmts.iter().rev() {
                tasks.push(MustTask::EvalStmt(s));
            }
        }
        Some(Expr::If {
            then_branch,
            else_branch,
            ..
        }) => {
            let has_else = else_branch.is_some();
            tasks.push(MustTask::JoinArms {
                count: 1 + usize::from(has_else),
                has_else,
            });
            if let Some(eb) = *else_branch {
                tasks.push(MustTask::EvalExpr(eb));
            }
            tasks.push(MustTask::EvalExpr(*then_branch));
        }
        Some(Expr::Match { arms, .. }) => {
            tasks.push(MustTask::JoinArms {
                count: arms.len(),
                has_else: !arms.is_empty(),
            });
            for arm in arms.iter().rev() {
                tasks.push(MustTask::EvalExpr(arm.body));
            }
        }
        Some(Expr::MutMethodCall { receiver, .. }) => {
            let mut set = FastHashSet::default();
            if let Some(root) = extract_mut_root_var(arena, *receiver) {
                set.insert(root);
            }
            results.push(MustState {
                definitely_updated: set,
                always_exits: false,
                may_break_inner: false,
            });
        }
        Some(Expr::For {
            gens,
            guard,
            body: fbody,
        }) => {
            if for_is_statically_non_empty(arena, interner, gens, *guard) {
                tasks.push(MustTask::FinishFor);
                tasks.push(MustTask::EvalExpr(*fbody));
                tasks.push(MustTask::EnterFor);
            } else {
                results.push(MustState::default());
            }
        }
        Some(Expr::Annotated { expr, .. }) => tasks.push(MustTask::EvalExpr(*expr)),
        _ => results.push(MustState::default()),
    }
}

fn for_is_statically_non_empty(
    arena: &AstArena,
    interner: &Interner,
    gens: &[ForGen],
    guard: Option<ExprId>,
) -> bool {
    if guard.is_some() || gens.is_empty() {
        return false;
    }
    gens.iter().all(|g| {
        if let Some((lo, hi)) = extract_const_range_interval(arena, interner, g.iter) {
            lo <= hi
        } else {
            matches!(arena.expr(g.iter), Some(Expr::Array(xs)) if !xs.is_empty())
        }
    })
}

fn step_must_stmt(
    arena: &AstArena,
    interner: &Interner,
    sid: StmtId,
    in_for: bool,
    tasks: &mut Vec<MustTask>,
    results: &mut Vec<MustState>,
) {
    match arena.stmt(sid) {
        Some(Stmt::Break) => results.push(MustState {
            definitely_updated: FastHashSet::default(),
            always_exits: true,
            may_break_inner: in_for,
        }),
        Some(Stmt::While(_) | Stmt::Until(_)) => results.push(MustState {
            definitely_updated: FastHashSet::default(),
            always_exits: false,
            may_break_inner: in_for,
        }),
        Some(Stmt::Return(_)) => results.push(MustState {
            definitely_updated: FastHashSet::default(),
            always_exits: true,
            may_break_inner: false,
        }),
        Some(Stmt::Bind { targets, value, .. }) => {
            let lhs = primed_bind_must_result(interner, targets);
            tasks.push(MustTask::JoinSeq(2));
            tasks.push(MustTask::PushFixed(lhs));
            tasks.push(MustTask::EvalExpr(*value));
        }
        Some(Stmt::IndexedDef { name, value, .. }) => {
            let lhs = primed_single_must_result(interner, *name);
            tasks.push(MustTask::JoinSeq(2));
            tasks.push(MustTask::PushFixed(lhs));
            tasks.push(MustTask::EvalExpr(*value));
        }
        Some(
            Stmt::Push { target, value }
            | Stmt::Emit {
                target: Some(target),
                value,
            },
        ) if target.path.len() == 1 && target.port.is_none() => {
            let lhs = primed_single_must_result(interner, target.path[0]);
            tasks.push(MustTask::JoinSeq(2));
            tasks.push(MustTask::PushFixed(lhs));
            tasks.push(MustTask::EvalExpr(*value));
        }
        Some(Stmt::Expr(e)) => tasks.push(MustTask::EvalExpr(*e)),
        Some(Stmt::Decl(did)) => tasks.push(MustTask::EvalDecl(*did)),
        _ => results.push(MustState::default()),
    }
}

fn step_must_decl(
    arena: &AstArena,
    interner: &Interner,
    did: DeclId,
    tasks: &mut Vec<MustTask>,
    results: &mut Vec<MustState>,
) {
    match arena.decl(did) {
        Some(Decl::Bind { targets, value, .. }) => {
            let lhs = primed_bind_must_result(interner, targets);
            tasks.push(MustTask::JoinSeq(2));
            tasks.push(MustTask::PushFixed(lhs));
            tasks.push(MustTask::EvalExpr(*value));
        }
        Some(Decl::IndexedDef { name, value, .. }) => {
            let lhs = primed_single_must_result(interner, *name);
            tasks.push(MustTask::JoinSeq(2));
            tasks.push(MustTask::PushFixed(lhs));
            tasks.push(MustTask::EvalExpr(*value));
        }
        Some(Decl::Push { target, value }) if target.path.len() == 1 && target.port.is_none() => {
            let lhs = primed_single_must_result(interner, target.path[0]);
            tasks.push(MustTask::JoinSeq(2));
            tasks.push(MustTask::PushFixed(lhs));
            tasks.push(MustTask::EvalExpr(*value));
        }
        Some(Decl::Expr(e)) => tasks.push(MustTask::EvalExpr(*e)),
        Some(Decl::Annotated { decl, .. }) => tasks.push(MustTask::EvalDecl(*decl)),
        _ => results.push(MustState::default()),
    }
}

fn primed_bind_must_result(interner: &Interner, targets: &[BindTarget]) -> MustState {
    let mut set = FastHashSet::default();
    for t in targets {
        if let BindTarget::Name(sym) = *t {
            if let Some(base) = is_primed_name(interner, sym) {
                set.insert(base);
            } else if primed_base_name(interner, sym).is_some() {
                set.insert(sym);
            }
        }
    }
    MustState {
        definitely_updated: set,
        always_exits: false,
        may_break_inner: false,
    }
}

fn primed_single_must_result(interner: &Interner, sym: SymId) -> MustState {
    let mut set = FastHashSet::default();
    if let Some(base) = is_primed_name(interner, sym) {
        set.insert(base);
    } else if primed_base_name(interner, sym).is_some() {
        set.insert(sym);
    }
    MustState {
        definitely_updated: set,
        always_exits: false,
        may_break_inner: false,
    }
}

fn merge_seq_must_assign(items: Vec<MustState>) -> MustState {
    let mut merged = MustState::default();
    for item in items {
        merged.may_break_inner |= item.may_break_inner;
        merged.definitely_updated.extend(item.definitely_updated);
        if item.always_exits {
            merged.always_exits = true;
            break;
        }
    }
    merged
}

fn merge_arms_must_assign(arms: Vec<MustState>, has_else: bool) -> MustState {
    let may_break_inner = arms.iter().any(|a| a.may_break_inner);
    if !has_else {
        return MustState {
            may_break_inner,
            ..MustState::default()
        };
    }
    let non_exiting: Vec<&FastHashSet<SymId>> = arms
        .iter()
        .filter(|a| !a.always_exits)
        .map(|a| &a.definitely_updated)
        .collect();
    if non_exiting.is_empty() {
        return MustState {
            definitely_updated: FastHashSet::default(),
            always_exits: true,
            may_break_inner,
        };
    }
    let mut inter = non_exiting[0].clone();
    for other in non_exiting.iter().skip(1) {
        inter.retain(|sym| other.contains(sym));
    }
    MustState {
        definitely_updated: inter,
        always_exits: false,
        may_break_inner,
    }
}
