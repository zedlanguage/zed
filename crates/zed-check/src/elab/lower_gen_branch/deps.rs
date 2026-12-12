//! `O(|subtree|)` memoized activity & backward data-dependency analysis for
//! [`super::GenTreeState`].
//!
//! Ensures every AST node in a conditional break or primed-update tree is
//! inspected `O(1)` times total and that nested block statements unrelated to
//! active breaks or the target primed variable never execute.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Stmt, StmtId};

use super::TreeMode;
use crate::elab::block_elab::destruct::{stmt_bind_parts, stmt_expr_part};
use crate::elab::lower_gen_break::collect_expr_ident_syms;
use crate::elab::lower_mut_method::gen_wire::mut_call_target_slot;

/// Memoized activity and free-variable dependency tables for one [`super::GenTreeState`].
#[derive(Default)]
pub(crate) struct TreeDepCache {
    active: FastHashMap<ExprId, bool>,
    needed_syms: FastHashMap<ExprId, Vec<SymId>>,
    block_plans: FastHashMap<ExprId, BlockDepPlan>,
}

#[derive(Clone)]
pub(crate) struct BlockDepPlan {
    pub(crate) needed_stmt: Vec<bool>,
    pub(crate) bind_needed: Vec<bool>,
    pub(crate) rhs_active: Vec<bool>,
    pub(crate) suffix_active: Vec<bool>,
    pub(crate) tail_active: bool,
}

enum SymWork {
    VisitActive(ExprId),
    FinishExpr { eid: ExprId, base_syms: Vec<SymId> },
    FinishBlock { eid: ExprId },
}

pub(crate) fn matches_break_stmt(
    mode: &TreeMode,
    break_levels: &FastHashMap<StmtId, u32>,
    sid: StmtId,
) -> bool {
    let TreeMode::Break { target_level } = mode else {
        return false;
    };
    target_level.is_none_or(|l| break_levels.get(&sid) == Some(&l))
}

impl TreeDepCache {
    /// Returns `true` iff `root` contains an active break or target primed update,
    /// memoizing every visited [`ExprId`] so repeated queries cost `O(1)`.
    pub(crate) fn is_active(
        &mut self,
        ast: &AstArena,
        interner: &Interner,
        mode: &TreeMode,
        break_levels: &FastHashMap<StmtId, u32>,
        root: ExprId,
    ) -> bool {
        if let Some(&cached) = self.active.get(&root) {
            return cached;
        }
        let mut stack: Vec<(ExprId, bool)> = vec![(root, false)];
        while let Some((eid, done)) = stack.pop() {
            if self.active.contains_key(&eid) {
                continue;
            }
            if !done {
                stack.push((eid, true));
                push_active_children(ast, eid, &mut stack, &self.active);
                continue;
            }
            let act = compute_node_active(ast, interner, mode, break_levels, eid, &self.active);
            self.active.insert(eid, act);
        }
        self.active.get(&root).copied().unwrap_or(false)
    }

    /// Computes (or fetches from cache) the exact [`BlockDepPlan`] for `block_eid`
    /// in `O(|newly_visited_subtree|)`.
    pub(crate) fn block_plan(
        &mut self,
        ast: &AstArena,
        interner: &Interner,
        mode: &TreeMode,
        break_levels: &FastHashMap<StmtId, u32>,
        block_eid: ExprId,
    ) -> BlockDepPlan {
        self.ensure_deps(ast, interner, mode, break_levels, block_eid);
        self.block_plans
            .get(&block_eid)
            .cloned()
            .unwrap_or(BlockDepPlan {
                needed_stmt: Vec::new(),
                bind_needed: Vec::new(),
                rhs_active: Vec::new(),
                suffix_active: Vec::new(),
                tail_active: false,
            })
    }

    fn ensure_deps(
        &mut self,
        ast: &AstArena,
        interner: &Interner,
        mode: &TreeMode,
        break_levels: &FastHashMap<StmtId, u32>,
        root: ExprId,
    ) {
        if self.needed_syms.contains_key(&root) {
            return;
        }
        let mut work = vec![SymWork::VisitActive(root)];
        while let Some(task) = work.pop() {
            match task {
                SymWork::VisitActive(eid) => {
                    if self.needed_syms.contains_key(&eid) {
                        continue;
                    }
                    self.expand_active_expr(ast, interner, mode, break_levels, eid, &mut work);
                }
                SymWork::FinishExpr { eid, mut base_syms } => {
                    let mut seen: FastHashSet<SymId> = base_syms.iter().copied().collect();
                    append_child_syms(ast, eid, &self.needed_syms, &mut base_syms, &mut seen);
                    self.needed_syms.insert(eid, base_syms);
                }
                SymWork::FinishBlock { eid } => {
                    self.finish_block_deps(ast, interner, mode, break_levels, eid);
                }
            }
        }
    }

    fn expand_active_expr(
        &mut self,
        ast: &AstArena,
        interner: &Interner,
        mode: &TreeMode,
        break_levels: &FastHashMap<StmtId, u32>,
        eid: ExprId,
        work: &mut Vec<SymWork>,
    ) {
        let Some(expr) = ast.expr(eid) else {
            self.needed_syms.insert(eid, Vec::new());
            return;
        };
        match expr {
            Expr::Block { stmts, tail } => {
                let tail_opt = *tail;
                let stmts_vec = stmts.clone();
                work.push(SymWork::FinishBlock { eid });
                if let Some(t) = tail_opt
                    && self.is_active(ast, interner, mode, break_levels, t)
                {
                    work.push(SymWork::VisitActive(t));
                }
                for sid in stmts_vec {
                    if let Some(sub) = stmt_sub_expr(ast, sid)
                        && self.is_active(ast, interner, mode, break_levels, sub)
                    {
                        work.push(SymWork::VisitActive(sub));
                    }
                }
            }
            Expr::Annotated { expr: inner, .. } => {
                let inner_id = *inner;
                work.push(SymWork::FinishExpr {
                    eid,
                    base_syms: Vec::new(),
                });
                if self.is_active(ast, interner, mode, break_levels, inner_id) {
                    work.push(SymWork::VisitActive(inner_id));
                }
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let (c, tb, eb_opt) = (*cond, *then_branch, *else_branch);
                self.push_finish_expr_roots(ast, eid, &[c], work);
                if let Some(eb) = eb_opt
                    && self.is_active(ast, interner, mode, break_levels, eb)
                {
                    work.push(SymWork::VisitActive(eb));
                }
                if self.is_active(ast, interner, mode, break_levels, tb) {
                    work.push(SymWork::VisitActive(tb));
                }
            }
            Expr::Match { scrutinee, arms } => {
                let arms_vec = arms.clone();
                let mut roots = vec![*scrutinee];
                roots.extend(arms_vec.iter().filter_map(|a| a.guard));
                self.push_finish_expr_roots(ast, eid, &roots, work);
                for arm in arms_vec.into_iter().rev() {
                    if self.is_active(ast, interner, mode, break_levels, arm.body) {
                        work.push(SymWork::VisitActive(arm.body));
                    }
                }
            }
            Expr::MutMethodCall { .. } => {
                self.push_finish_expr_roots(ast, eid, &[eid], work);
            }
            _ => {
                self.needed_syms.insert(eid, Vec::new());
            }
        }
    }

    fn push_finish_expr_roots(
        &self,
        ast: &AstArena,
        eid: ExprId,
        roots: &[ExprId],
        work: &mut Vec<SymWork>,
    ) {
        let mut base = Vec::new();
        let mut seen = FastHashSet::default();
        collect_expr_ident_syms(ast, roots, &mut base, &mut seen);
        work.push(SymWork::FinishExpr {
            eid,
            base_syms: base,
        });
    }

    fn finish_block_deps(
        &mut self,
        ast: &AstArena,
        interner: &Interner,
        mode: &TreeMode,
        break_levels: &FastHashMap<StmtId, u32>,
        block_eid: ExprId,
    ) {
        let Some(Expr::Block { stmts, tail }) = ast.expr(block_eid) else {
            self.needed_syms.insert(block_eid, Vec::new());
            return;
        };
        let stmts_vec = stmts.clone();
        let tail_opt = *tail;
        let tail_active =
            tail_opt.is_some_and(|t| self.is_active(ast, interner, mode, break_levels, t));
        let mut needed: FastHashSet<SymId> = FastHashSet::default();
        if let Some(t) = tail_opt
            && tail_active
            && let Some(ts) = self.needed_syms.get(&t)
        {
            needed.extend(ts.iter().copied());
        }
        let mut needed_stmt = vec![false; stmts_vec.len()];
        let mut bind_needed = vec![false; stmts_vec.len()];
        let mut rhs_active = vec![false; stmts_vec.len()];
        let mut suffix_active = vec![false; stmts_vec.len()];
        let mut any_active_after = tail_active;

        for (idx, &sid) in stmts_vec.iter().enumerate().rev() {
            suffix_active[idx] = any_active_after;
            let (used, bneed, ract, is_act) =
                step_backward_stmt(ast, mode, break_levels, sid, &self.needed_syms, &mut needed);
            needed_stmt[idx] = used;
            bind_needed[idx] = bneed;
            rhs_active[idx] = ract;
            if is_act {
                any_active_after = true;
            }
        }
        self.block_plans.insert(
            block_eid,
            BlockDepPlan {
                needed_stmt,
                bind_needed,
                rhs_active,
                suffix_active,
                tail_active,
            },
        );
        self.needed_syms
            .insert(block_eid, needed.into_iter().collect());
    }
}

fn stmt_sub_expr(ast: &AstArena, sid: StmtId) -> Option<ExprId> {
    if let Some((_, val, _, _)) = stmt_bind_parts(ast, sid) {
        return Some(val);
    }
    stmt_expr_part(ast, sid)
}

fn targets_write_primed(mode: &TreeMode, targets: &[BindTarget]) -> bool {
    let TreeMode::Primed { targets: ptargets } = mode else {
        return false;
    };
    targets.iter().any(
        |t| matches!(t, BindTarget::Name(s) if ptargets.iter().any(|pt| pt.primed_sym == Some(*s))),
    )
}

fn step_backward_stmt(
    ast: &AstArena,
    mode: &TreeMode,
    break_levels: &FastHashMap<StmtId, u32>,
    sid: StmtId,
    child_syms: &FastHashMap<ExprId, Vec<SymId>>,
    needed: &mut FastHashSet<SymId>,
) -> (bool, bool, bool, bool) {
    if matches!(ast.stmt(sid), Some(Stmt::Break)) && matches_break_stmt(mode, break_levels, sid) {
        return (true, false, false, true);
    }
    if let Some((targets, value, _, _)) = stmt_bind_parts(ast, sid) {
        let hit = targets
            .iter()
            .any(|t| matches!(t, BindTarget::Name(s) if needed.contains(s)));
        let primed = targets_write_primed(mode, targets);
        if primed || hit {
            for t in targets {
                if let BindTarget::Name(s) = *t {
                    needed.remove(&s);
                }
            }
            add_full_expr_syms(ast, value, needed);
        }
        let rhs_syms = child_syms.get(&value);
        if let Some(syms) = rhs_syms {
            needed.extend(syms.iter().copied());
        }
        let ract = rhs_syms.is_some();
        return (primed || hit || ract, hit, ract, primed || ract);
    }
    if let Some(e) = stmt_expr_part(ast, sid) {
        return if let Some(syms) = child_syms.get(&e) {
            needed.extend(syms.iter().copied());
            (true, false, true, true)
        } else {
            (false, false, false, false)
        };
    }
    if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
        let hit = step_backward_local_fn(ast, *did, needed);
        return (hit, hit, false, false);
    }
    (false, false, false, false)
}

fn step_backward_local_fn(
    ast: &AstArena,
    mut did: DeclId,
    needed: &mut FastHashSet<SymId>,
) -> bool {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
        did = *decl;
    }
    if let Some(Decl::Function {
        name, params, body, ..
    }) = ast.decl(did)
    {
        if !needed.contains(name) {
            return false;
        }
        for p in params {
            if let Some(def_e) = p.default {
                add_full_expr_syms(ast, def_e, needed);
            }
        }
        add_full_expr_syms(ast, *body, needed);
        return true;
    }
    false
}

fn add_full_expr_syms(ast: &AstArena, expr: ExprId, needed: &mut FastHashSet<SymId>) {
    let mut tmp = Vec::new();
    let mut seen = FastHashSet::default();
    collect_expr_ident_syms(ast, &[expr], &mut tmp, &mut seen);
    needed.extend(tmp);
}

fn append_child_syms(
    ast: &AstArena,
    eid: ExprId,
    map: &FastHashMap<ExprId, Vec<SymId>>,
    out: &mut Vec<SymId>,
    seen: &mut FastHashSet<SymId>,
) {
    let mut push_from = |child: ExprId| {
        if let Some(list) = map.get(&child) {
            for &s in list {
                if seen.insert(s) {
                    out.push(s);
                }
            }
        }
    };
    match ast.expr(eid) {
        Some(Expr::If {
            then_branch,
            else_branch,
            ..
        }) => {
            push_from(*then_branch);
            if let Some(eb) = *else_branch {
                push_from(eb);
            }
        }
        Some(Expr::Match { arms, .. }) => {
            for arm in arms {
                push_from(arm.body);
            }
        }
        Some(Expr::Annotated { expr, .. }) => push_from(*expr),
        _ => {}
    }
}

fn push_active_children(
    ast: &AstArena,
    eid: ExprId,
    stack: &mut Vec<(ExprId, bool)>,
    memo: &FastHashMap<ExprId, bool>,
) {
    let mut push_kid = |k: ExprId| {
        if !memo.contains_key(&k) {
            stack.push((k, false));
        }
    };
    match ast.expr(eid) {
        Some(Expr::Block { stmts, tail }) => {
            if let Some(t) = *tail {
                push_kid(t);
            }
            for &sid in stmts {
                if let Some(e) = stmt_sub_expr(ast, sid) {
                    push_kid(e);
                }
            }
        }
        Some(Expr::If {
            then_branch,
            else_branch,
            ..
        }) => {
            if let Some(eb) = *else_branch {
                push_kid(eb);
            }
            push_kid(*then_branch);
        }
        Some(Expr::Match { arms, .. }) => {
            for arm in arms {
                push_kid(arm.body);
            }
        }
        Some(Expr::Annotated { expr, .. }) => push_kid(*expr),
        _ => {}
    }
}

fn compute_node_active(
    ast: &AstArena,
    _interner: &Interner,
    mode: &TreeMode,
    break_levels: &FastHashMap<StmtId, u32>,
    eid: ExprId,
    memo: &FastHashMap<ExprId, bool>,
) -> bool {
    match ast.expr(eid) {
        Some(Expr::Block { stmts, tail }) => {
            let any_stmt = stmts.iter().any(|&sid| {
                if matches!(ast.stmt(sid), Some(Stmt::Break)) {
                    return matches_break_stmt(mode, break_levels, sid);
                }
                if let Some((targets, val, _, _)) = stmt_bind_parts(ast, sid) {
                    return targets_write_primed(mode, targets)
                        || memo.get(&val).copied().unwrap_or(false);
                }
                stmt_expr_part(ast, sid).is_some_and(|e| memo.get(&e).copied().unwrap_or(false))
            });
            any_stmt || tail.is_some_and(|t| memo.get(&t).copied().unwrap_or(false))
        }
        Some(Expr::If {
            then_branch,
            else_branch,
            ..
        }) => {
            memo.get(then_branch).copied().unwrap_or(false)
                || else_branch.is_some_and(|eb| memo.get(&eb).copied().unwrap_or(false))
        }
        Some(Expr::Match { arms, .. }) => arms
            .iter()
            .any(|arm| memo.get(&arm.body).copied().unwrap_or(false)),
        Some(Expr::Annotated { expr, .. }) => memo.get(expr).copied().unwrap_or(false),
        Some(Expr::MutMethodCall { .. }) => mut_call_target_slot(ast, mode, eid).is_some(),
        _ => false,
    }
}
