//! Path-sensitive statically dead-branch table (`DeadBranchTable`) and dead
//! branch/handler helpers (`design/05-02 §2.5`).
//!
//! All passes are strictly iterative and `O(|AST|)` in time and space.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Pat, PatId, Stmt};
use zed_types::{TypeId, atom_tags, extract_atoms, is_subtype, without_atoms};

use crate::env::TypeEnv;
use crate::failure::{ElsePatKind, classify_else_pat};

use super::cryptosafe::unprune_cryptosafe_secret_branches;
use super::walk::{push_non_block_children, push_stmt_body_exprs};

/// Static reason why a branch, handler, or short-circuit operand was proved
/// unreachable during path-sensitive checking or staged `GuardSelect` pruning
/// (`design/05-02 §2.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeadBranchReason {
    /// An `if`/`else` branch proved dead by a constant boolean condition,
    /// singleton boolean type, occurrence narrowing, domain preimage
    /// contradiction, or staged `GuardSelect` specialization.
    IfConditionPruned,
    /// A `match` arm proved unreachable by prior covering patterns, uninhabited
    /// scrutinee intersection, or a statically false `where` guard.
    MatchArmUnreachable,
    /// An `else` failure-atom handler whose pattern is disjoint from the base
    /// expression's remaining failure-atom domain (including infallible bases).
    ElseHandlerDisjoint,
    /// The right-hand operand of `&&` or `||` proved never-evaluated because
    /// the left-hand operand statically short-circuits or makes it unreachable.
    ShortCircuitPruned,
}

/// Recorded statically dead branch root and its controlling guard expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeadBranchEntry {
    /// Root AST expression of the statically dead branch, handler, or operand.
    pub branch: ExprId,
    /// Static reason why this branch was proved dead.
    pub reason: DeadBranchReason,
    /// Controlling condition, scrutinee, or base expression (used to preserve
    /// secret-conditioned branches inside `@cryptosafe` scopes).
    pub guard_expr: Option<ExprId>,
}

/// Unit-wide table of statically dead branches (`design/05-02 §2.5`), populated
/// during type-checking and staged `GuardSelect` pruning and finalized against
/// `@cryptosafe` secret-condition rules prior to effect and fact inference.
#[derive(Clone, Debug, Default)]
pub struct DeadBranchTable {
    pub(super) entries: FastHashMap<ExprId, DeadBranchEntry>,
    dead_subtrees: FastHashSet<ExprId>,
    /// Expressions/blocks that syntactically contain a pruned effectful branch
    /// (`writesExternal` or pruned-write callee), preventing false
    /// `E_DEAD_EFFECTLESS_BLOCK` on `GuardSelect`-pruned Form 0 conditionals.
    pub(crate) pruned_effectful_exprs: FastHashSet<ExprId>,
    /// Expressions inside `@cryptosafe` scopes or operating on `#secret` values
    /// that require branchless constant-time lowering (`design/05-04 §5c.2`).
    pub(crate) cryptosafe_exprs: FastHashSet<ExprId>,
    /// Match patterns inside `@cryptosafe` scopes or matching a `#secret`
    /// scrutinee that require branchless constant-time lowering.
    pub(crate) cryptosafe_pats: FastHashSet<PatId>,
}

impl DeadBranchTable {
    /// Creates an empty dead-branch table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns `true` when `expr` requires constant-time lowering (`@cryptosafe` or `#secret`).
    #[must_use]
    pub fn requires_constant_time(&self, expr: ExprId) -> bool {
        self.cryptosafe_exprs.contains(&expr)
    }

    /// Returns `true` when `pat` requires constant-time lowering (`@cryptosafe` or `#secret`).
    #[must_use]
    pub fn pat_requires_constant_time(&self, pat: PatId) -> bool {
        self.cryptosafe_pats.contains(&pat)
    }

    pub(super) fn mark_constant_time_site(&mut self, ast: &AstArena, site: ExprId) {
        self.cryptosafe_exprs.insert(site);
        if let Some(Expr::Match { arms, .. }) = ast.expr(site) {
            let mut pat_stack: Vec<PatId> = arms.iter().map(|a| a.pat).collect();
            while let Some(pid) = pat_stack.pop() {
                if self.cryptosafe_pats.insert(pid) {
                    match ast.pat(pid) {
                        Some(Pat::Or(sub) | Pat::Tuple(sub) | Pat::List { items: sub, .. }) => {
                            pat_stack.extend_from_slice(sub);
                        }
                        Some(Pat::Record(fields) | Pat::Ctor { fields, .. }) => {
                            pat_stack.extend(fields.iter().filter_map(|f| f.pat));
                        }
                        Some(Pat::Atom {
                            positional, fields, ..
                        }) => {
                            pat_stack.extend_from_slice(positional);
                            pat_stack.extend(fields.iter().filter_map(|f| f.pat));
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    /// Records a statically dead branch root with its reason and controlling guard.
    pub(crate) fn record_dead_branch(
        &mut self,
        branch: ExprId,
        reason: DeadBranchReason,
        guard_expr: Option<ExprId>,
    ) {
        let _ = self.record_dead_branch_tracked(branch, reason, guard_expr);
    }

    /// Records a statically dead branch root and returns `true` iff it was freshly
    /// inserted (not previously marked dead), for undo-log transaction tracking.
    pub(crate) fn record_dead_branch_tracked(
        &mut self,
        branch: ExprId,
        reason: DeadBranchReason,
        guard_expr: Option<ExprId>,
    ) -> bool {
        if self.entries.contains_key(&branch) {
            return false;
        }
        self.entries.insert(
            branch,
            DeadBranchEntry {
                branch,
                reason,
                guard_expr,
            },
        );
        true
    }

    /// Removes a previously recorded dead branch root and returns its prior entry
    /// for undo-log restoration when a speculative branch becomes live on re-eval.
    pub(crate) fn clear_dead_branch_tracked(&mut self, branch: ExprId) -> Option<DeadBranchEntry> {
        self.entries.remove(&branch)
    }

    /// Restores a dead branch root entry during speculative transaction rollback.
    pub(crate) fn restore_root(&mut self, branch: ExprId, prev: Option<DeadBranchEntry>) {
        match prev {
            Some(entry) => {
                self.entries.insert(branch, entry);
            }
            None => {
                self.entries.remove(&branch);
            }
        }
    }

    /// Returns `true` in `O(1)` iff `expr` is a statically dead branch root or
    /// lies strictly inside a statically dead branch subtree.
    #[must_use]
    pub fn is_branch_dead(&self, expr: ExprId) -> bool {
        self.entries.contains_key(&expr) || self.dead_subtrees.contains(&expr)
    }

    /// Returns `true` in `O(1)` iff `expr` is a directly recorded dead branch root.
    #[must_use]
    pub fn is_dead_branch_root(&self, expr: ExprId) -> bool {
        self.entries.contains_key(&expr)
    }

    /// Returns the recorded [`DeadBranchReason`] for dead branch root `expr`.
    #[must_use]
    pub fn dead_reason(&self, expr: ExprId) -> Option<DeadBranchReason> {
        self.entries.get(&expr).map(|e| e.reason)
    }

    /// Returns the full [`DeadBranchEntry`] for dead branch root `expr`.
    #[must_use]
    pub fn entry(&self, expr: ExprId) -> Option<DeadBranchEntry> {
        self.entries.get(&expr).copied()
    }

    /// Returns the number of recorded statically dead branch roots.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` iff no statically dead branches were recorded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns the underlying map of dead branch root entries.
    #[must_use]
    pub fn entries(&self) -> &FastHashMap<ExprId, DeadBranchEntry> {
        &self.entries
    }

    /// Returns `true` in `O(1)` iff `expr` is or encloses a pruned effectful
    /// branch (`design/05-02 §2.5(4)`).
    #[must_use]
    pub(crate) fn has_pruned_effectful_branch(&self, expr: ExprId) -> bool {
        self.pruned_effectful_exprs.contains(&expr)
    }
}

/// Evaluates whether an `else` handler arm pattern is statically disjoint from
/// `remaining_atoms` (including when `remaining_atoms == never`).
pub(crate) fn is_else_arm_dead(
    env: &mut TypeEnv,
    ast: &AstArena,
    remaining_atoms: TypeId,
    pat: Option<PatId>,
) -> bool {
    match classify_else_pat(ast, pat) {
        ElsePatKind::CatchAll { .. } => remaining_atoms == env.arena.never,
        ElsePatKind::Invalid { .. } => false,
        ElsePatKind::Tags { tags, .. } => {
            if remaining_atoms == env.arena.never {
                return true;
            }
            if remaining_atoms == env.arena.any_atom {
                return false;
            }
            let present = atom_tags(&env.arena, remaining_atoms);
            for tag in tags {
                if present.contains(&tag) {
                    return false;
                }
                let tag_ty = env.arena.atom(tag);
                if is_subtype(&env.arena, tag_ty, remaining_atoms).unwrap_or(true) {
                    return false;
                }
            }
            true
        }
    }
}

/// Marks a pruned `if` `then` branch dead and marks the current branch
/// transaction unreachable when either narrowing or static singleton polarity
/// proves the branch unreachable.
pub(crate) fn record_pruned_if_branch(
    env: &mut TypeEnv,
    branch: ExprId,
    cond: ExprId,
    prev_unreach: bool,
    pure_cond: TypeId,
    cond_atoms: TypeId,
) -> bool {
    let static_false = pure_cond == env.arena.bool_false
        || (pure_cond == env.arena.never && cond_atoms != env.arena.never);
    let dead = (env.unreachable && !prev_unreach) || static_false;
    if dead {
        env.mark_unreachable();
        env.record_dead_branch(branch, DeadBranchReason::IfConditionPruned, Some(cond));
    } else if !env.unreachable {
        env.clear_dead_branch(branch);
    }
    dead
}

/// Returns `true` when `expr_id`'s already-synthesized type statically
/// contradicts boolean polarity `pol` (singleton `false`/`true` or pure failure atom).
pub(crate) fn expr_type_contradicts_pol(env: &mut TypeEnv, expr_id: ExprId, pol: bool) -> bool {
    let Some(&ty) = env.expr_types.get(expr_id.0) else {
        return false;
    };
    if ty == env.arena.bool_ty {
        return false;
    }
    let pure = if ty == env.arena.bool_false || ty == env.arena.bool_true {
        ty
    } else {
        without_atoms(&mut env.arena, ty)
    };
    (pol && pure == env.arena.bool_false)
        || (!pol && pure == env.arena.bool_true)
        || (pure == env.arena.never
            && ty != env.arena.never
            && extract_atoms(&mut env.arena, ty) != env.arena.never)
}

/// Evaluates whether the `else` branch of `if (cond)` is statically dead (via
/// narrowing or singleton `true` / always-failing atom `cond`) and records it.
pub(crate) fn record_pruned_if_else_branch(
    env: &mut TypeEnv,
    else_br: Option<ExprId>,
    cond: ExprId,
    prev_unreach: bool,
) -> bool {
    let cond_ty = env
        .expr_types
        .get(cond.0)
        .copied()
        .unwrap_or(env.arena.bool_ty);
    let static_true = cond_ty == env.arena.bool_true
        || (cond_ty != env.arena.bool_ty && {
            let pure = without_atoms(&mut env.arena, cond_ty);
            pure == env.arena.bool_true
                || (pure == env.arena.never
                    && cond_ty != env.arena.never
                    && extract_atoms(&mut env.arena, cond_ty) != env.arena.never)
        });
    let dead = (env.unreachable && !prev_unreach) || static_true;
    if dead {
        env.mark_unreachable();
        if let Some(eb) = else_br {
            env.record_dead_branch(eb, DeadBranchReason::IfConditionPruned, Some(cond));
        }
    } else if !env.unreachable
        && let Some(eb) = else_br
    {
        env.clear_dead_branch(eb);
    }
    dead
}

/// Resolves `@cryptosafe` secret-condition exceptions (`design/05-02 §2.5(4)`,
/// `design/04-04 §7.2`) and expands surviving dead roots into `dead_subtrees`
/// in strictly `O(|AST|)` iterative passes.
pub(super) fn finalize_dead_branches(
    env: &TypeEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &Interner,
    dead: &mut DeadBranchTable,
) -> FastHashSet<ExprId> {
    dead.dead_subtrees.clear();
    dead.pruned_effectful_exprs.clear();
    let full_scan =
        unprune_cryptosafe_secret_branches(env, ast, top_decls, resolved, interner, dead);
    if !dead.entries.is_empty() {
        populate_dead_subtrees(ast, top_decls, dead);
    }
    full_scan
}

fn populate_dead_subtrees(ast: &AstArena, top_decls: &[DeclId], dead: &mut DeadBranchTable) {
    let mut stack: Vec<(ExprId, bool)> = Vec::new();
    let mut decl_work: Vec<(DeclId, bool)> = top_decls.iter().rev().map(|&d| (d, false)).collect();
    let mut kids = Vec::new();
    while !decl_work.is_empty() || !stack.is_empty() {
        while let Some((did, in_dead)) = decl_work.pop() {
            push_decl_exprs_flagged(ast, did, in_dead, &mut stack);
        }
        while let Some((eid, parent_dead)) = stack.pop() {
            let now_dead = parent_dead || dead.entries.contains_key(&eid);
            if parent_dead {
                dead.dead_subtrees.insert(eid);
            }
            push_expr_children_flagged(ast, eid, now_dead, &mut decl_work, &mut stack, &mut kids);
        }
    }
}

fn push_decl_exprs_flagged(
    ast: &AstArena,
    mut did: DeclId,
    in_dead: bool,
    stack: &mut Vec<(ExprId, bool)>,
) {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
        did = *decl;
    }
    match ast.decl(did) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            for p in params {
                if let Some(d) = p.default {
                    stack.push((d, in_dead));
                }
            }
            stack.push((*body, in_dead));
        }
        Some(Decl::Bind { value, .. } | Decl::Expr(value) | Decl::IndexedDef { value, .. }) => {
            stack.push((*value, in_dead));
        }
        Some(Decl::Push { target, value }) => {
            stack.push((*value, in_dead));
            for &k in &target.keys {
                stack.push((k, in_dead));
            }
        }
        _ => {}
    }
}

fn push_expr_children_flagged(
    ast: &AstArena,
    eid: ExprId,
    now_dead: bool,
    decl_work: &mut Vec<(DeclId, bool)>,
    stack: &mut Vec<(ExprId, bool)>,
    kids: &mut Vec<ExprId>,
) {
    let Some(expr) = ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Lambda { params, body } => {
            for p in params {
                if let Some(d) = p.default {
                    stack.push((d, now_dead));
                }
            }
            stack.push((*body, now_dead));
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                stack.push((*t, now_dead));
            }
            for &sid in stmts {
                if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
                    decl_work.push((*did, now_dead));
                } else {
                    kids.clear();
                    push_stmt_body_exprs(ast, sid, kids);
                    for &k in kids.iter() {
                        stack.push((k, now_dead));
                    }
                }
            }
        }
        _ => {
            kids.clear();
            push_non_block_children(expr, kids);
            for &k in kids.iter() {
                stack.push((k, now_dead));
            }
        }
    }
}
