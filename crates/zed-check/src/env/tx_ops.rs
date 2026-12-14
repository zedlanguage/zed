//! Undo-tracked transactional state operations on [`TypeEnv`].

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::ScalarDomain;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_syntax::ast::{ExprId, PatId};
use zed_types::TypeId;

use crate::atom_bubble::AtomBubblePolicy;
use crate::coll_ops::CollectionOp;
use crate::effects::DeadBranchReason;
use crate::infer_step::PunSite;
use crate::match_sound::PatGuardPlan;
use crate::ops_num::type_to_scalar_domain;
use crate::tx::{TxMark, TxTables, UndoEntry};

use super::{TypeEnv, TypedUnit};

impl TypedUnit {
    pub(crate) fn coll_op(&self, eid: ExprId) -> Option<CollectionOp> {
        self.coll_ops.get(&eid).copied()
    }

    pub(crate) fn is_test_type(&self, eid: ExprId) -> Option<TypeId> {
        self.is_test_types.get(&eid).copied()
    }

    pub(crate) fn pat_is_type(&self, pid: PatId) -> Option<TypeId> {
        self.pat_is_types.get(&pid).copied()
    }

    pub(crate) fn unit_rewrite(&self, eid: ExprId) -> Option<&crate::unit_rewrite::UnitRewrite> {
        self.unit_rewrites.get(&eid)
    }

    pub(crate) fn pat_guard_plan(&self, pid: PatId) -> Option<&PatGuardPlan> {
        self.pat_guard_plans.get(&pid)
    }

    pub(crate) fn ctor_arg_bubble(&self, call_id: ExprId, field: SymId) -> AtomBubblePolicy {
        self.ctor_arg_bubbles
            .get(&(call_id, field))
            .cloned()
            .unwrap_or(AtomBubblePolicy::None)
    }

    pub(crate) fn selected_pun_entry(&self, site: PunSite) -> Option<Option<DefId>> {
        self.selected_puns.get(&site).copied()
    }
}

impl TypeEnv {
    /// Begins a nested undo-log transaction covering all mutable tables and diagnostics.
    #[must_use]
    pub fn begin_tx(&mut self) -> TxMark {
        let (n, r) = (self.narrowed_stack.len(), self.refined_local_stack.len());
        let (l, h) = (self.holes.local_scope_stack.len(), self.holes.records.len());
        self.tx.begin(self.diags.len()).with_stack_lens(n, r, l, h)
    }

    /// Commits changes made since `mark`.
    pub fn commit_tx(&mut self, mark: TxMark) {
        self.tx.commit(mark);
    }

    /// Rolls back every table edit and diagnostic emitted since `mark`.
    pub fn rollback_tx(&mut self, mark: TxMark) {
        self.run_tx_rollback(mark, true);
    }

    /// Reverts branch-local narrowings since `mark` while keeping `expr_types`,
    /// `selected_calls`, `dead_branches`, and `diags`.
    pub fn rollback_branch_narrowings(&mut self, mark: TxMark) {
        self.run_tx_rollback(mark, false);
    }

    fn run_tx_rollback(&mut self, mark: TxMark, full: bool) {
        let mut tables = TxTables {
            def_types: &mut self.def_types,
            narrowed: &mut self.narrowed,
            domains: &mut self.domains,
            expr_types: &mut self.expr_types,
            selected_calls: &mut self.selected_calls,
            scope_syms: &mut self.scope_syms,
            unreachable: &mut self.unreachable,
            dead_branches: &mut self.effects.dead_branches,
        };
        if full {
            self.diags.truncate(self.tx.rollback(mark, &mut tables));
            self.holes.records.truncate(mark.holes_len());
        } else {
            self.tx.rollback_narrowings(mark, &mut tables);
        }
        self.narrowed_stack.truncate(mark.narrowed_stack_len());
        self.refined_local_stack.truncate(mark.refined_stack_len());
        self.holes
            .local_scope_stack
            .truncate(mark.local_scope_len());
    }

    /// Returns `true` when inside a speculative transaction.
    #[must_use]
    pub const fn in_tx(&self) -> bool {
        self.tx.is_active()
    }

    /// Sets a base definition type (undo-tracked).
    pub fn set_def_type(&mut self, def: DefId, ty: TypeId) {
        let prev = self.def_types.insert(def, ty);
        self.tx.record(UndoEntry::DefType { def, prev });
    }

    /// Applies a branch-local occurrence narrowing override on `def` (undo-tracked).
    pub fn set_narrowed(&mut self, def: DefId, ty: TypeId) {
        let prev = self.narrowed.insert(def, ty);
        self.tx.record(UndoEntry::NarrowedType { def, prev });
        if prev.is_none() {
            self.narrowed_stack.push(def);
        }
        self.set_scalar_domain(def, type_to_scalar_domain(&self.arena, ty));
    }

    /// Sets the active scalar domain refinement on `def` (undo-tracked).
    pub fn set_scalar_domain(&mut self, def: DefId, dom: ScalarDomain) {
        let prev = self.domains.insert(def, dom);
        self.tx.record(UndoEntry::ScalarDom { def, prev });
    }

    /// Records the synthesized/checked type of `expr` (undo-tracked).
    pub fn set_expr_type(&mut self, expr: ExprId, ty: TypeId) {
        let prev = self.expr_types.insert(expr.0, ty);
        self.tx.record(UndoEntry::ExprType { expr: expr.0, prev });
    }

    /// Records the uniquely selected callee for call/UFCS expression `expr` (undo-tracked).
    pub fn set_selected_call(&mut self, expr: ExprId, def: DefId) {
        let prev = self.selected_calls.insert(expr.0, def);
        self.tx
            .record(UndoEntry::SelectedCall { expr: expr.0, prev });
    }

    /// Marks the active branch as statically unreachable (undo-tracked).
    pub fn mark_unreachable(&mut self) {
        if !self.unreachable {
            self.tx.record(UndoEntry::UnreachableFlag { prev: false });
            self.unreachable = true;
        }
    }

    /// Records a statically dead branch root (undo-tracked for full speculative rollbacks).
    pub(crate) fn record_dead_branch(
        &mut self,
        branch: ExprId,
        reason: DeadBranchReason,
        guard_expr: Option<ExprId>,
    ) {
        if self
            .effects
            .dead_branches
            .record_dead_branch_tracked(branch, reason, guard_expr)
        {
            self.tx.record(UndoEntry::DeadBranch {
                expr: branch,
                prev: None,
            });
        }
    }

    /// Clears a previously recorded dead branch root when a branch becomes reachable
    /// during iterative re-evaluation (undo-tracked for full speculative rollbacks).
    pub(crate) fn clear_dead_branch(&mut self, branch: ExprId) {
        if !self.effects.dead_branches.is_empty()
            && let Some(prev) = self.effects.dead_branches.clear_dead_branch_tracked(branch)
        {
            self.tx.record(UndoEntry::DeadBranch {
                expr: branch,
                prev: Some(prev),
            });
        }
    }

    /// Pushes a structured diagnostic into the bag.
    pub fn push_diag(&mut self, diag: DiagDoc) {
        self.diags.push(diag);
    }

    pub(crate) fn set_call_arg_bubbles(&mut self, call_id: ExprId, bubbles: Vec<AtomBubblePolicy>) {
        if bubbles.iter().any(|b| !b.is_none()) {
            self.call_arg_bubbles.insert(call_id, bubbles);
        } else {
            self.call_arg_bubbles.remove(&call_id);
        }
    }

    /// Sets the active enclosing callable `DefId` for staged return-refinement checking.
    pub fn set_active_fn_def(&mut self, def: Option<DefId>) {
        self.active_fn_def = def;
    }
}
