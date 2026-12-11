//! Undo-log transactional checkpointing ([`TrialTx`], [`TxMark`]) for
//! speculative branch narrowings and overload trials.
//!
//! Reversible mutations are split across two flat trails:
//! - `narrow_entries`: branch-local narrowing & lexical scope edits
//!   (`NarrowedType`, `ScalarDom`, `UnreachableFlag`, `ScopeSym`), reverted in
//!   strict `O(edits_in_branch)` by [`TrialTx::rollback_narrowings`] without
//!   touching expression or call tables.
//! - `spec_entries`: full-state edits (`DefType`, `ExprType`, `SelectedCall`),
//!   reverted in `O(edits_in_tx)` by [`TrialTx::rollback`].
//!
//! Zero environment cloning, zero quadratic re-pushing on deeply nested blocks.

#![forbid(unsafe_code)]

use zed_domains::ScalarDomain;
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_syntax::ast::ExprId;
use zed_types::TypeId;

use crate::effects::{DeadBranchEntry, DeadBranchTable};

/// Snapshot handle returned by [`TrialTx::begin`] and consumed by
/// [`TrialTx::commit`], [`TrialTx::rollback`], or [`TrialTx::rollback_narrowings`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TxMark {
    narrow_len: usize,
    spec_len: usize,
    diag_len: usize,
    narrowed_stack_len: usize,
    refined_stack_len: usize,
    local_scope_len: usize,
    holes_len: usize,
    depth_before: u32,
}

impl TxMark {
    /// Returns the number of diagnostics recorded prior to this checkpoint.
    #[must_use]
    pub const fn diag_len(self) -> usize {
        self.diag_len
    }

    /// Returns the transaction nesting depth prior to this checkpoint.
    #[must_use]
    pub const fn depth_before(self) -> u32 {
        self.depth_before
    }

    pub(crate) const fn with_stack_lens(
        mut self,
        narrowed_stack_len: usize,
        refined_stack_len: usize,
        local_scope_len: usize,
        holes_len: usize,
    ) -> Self {
        self.narrowed_stack_len = narrowed_stack_len;
        self.refined_stack_len = refined_stack_len;
        self.local_scope_len = local_scope_len;
        self.holes_len = holes_len;
        self
    }

    pub(crate) const fn narrowed_stack_len(self) -> usize {
        self.narrowed_stack_len
    }

    pub(crate) const fn refined_stack_len(self) -> usize {
        self.refined_stack_len
    }

    pub(crate) const fn local_scope_len(self) -> usize {
        self.local_scope_len
    }

    pub(crate) const fn holes_len(self) -> usize {
        self.holes_len
    }
}

/// Single reversible mutation recorded in [`TrialTx`].
#[derive(Clone, Debug)]
pub enum UndoEntry {
    /// Restores `def_types[def]` to `prev`.
    DefType {
        /// Definition whose base type changed.
        def: DefId,
        /// Previous entry (`None` if previously absent).
        prev: Option<TypeId>,
    },
    /// Restores `narrowed[def]` to `prev`.
    NarrowedType {
        /// Definition whose branch-narrowed type changed.
        def: DefId,
        /// Previous narrowed override (`None` if previously absent).
        prev: Option<TypeId>,
    },
    /// Restores `domains[def]` to `prev`.
    ScalarDom {
        /// Definition whose active scalar refinement changed.
        def: DefId,
        /// Previous domain (`None` if previously absent).
        prev: Option<ScalarDomain>,
    },
    /// Restores `expr_types[expr]` to `prev`.
    ExprType {
        /// Raw `ExprId.0` index whose synthesized type changed.
        expr: u32,
        /// Previous expression type (`None` if previously absent).
        prev: Option<TypeId>,
    },
    /// Restores `selected_calls[expr]` to `prev`.
    SelectedCall {
        /// Raw `ExprId.0` index whose resolved callee changed.
        expr: u32,
        /// Previous selected target (`None` if previously absent).
        prev: Option<DefId>,
    },
    /// Restores `unreachable_branch` flag to `prev`.
    UnreachableFlag {
        /// Previous branch reachability flag.
        prev: bool,
    },
    /// Restores `scope_syms[sym]` to `prev`.
    ScopeSym {
        /// Interned symbol whose lexical binding changed.
        sym: SymId,
        /// Previous visible [`DefId`] (`None` if previously unbound).
        prev: Option<DefId>,
    },
    /// Restores a speculatively recorded or cleared dead branch root on full rollback.
    DeadBranch {
        /// Dead branch root modified inside the rolled-back transaction.
        expr: ExprId,
        /// Previous recorded entry (`None` if freshly inserted, `Some` if cleared).
        prev: Option<DeadBranchEntry>,
    },
}

/// Mutable state tables governed by [`TrialTx`] rollback.
pub struct TxTables<'a> {
    /// Base definition types.
    pub def_types: &'a mut DenseMap<DefId, TypeId>,
    /// Active occurrence-narrowed overrides.
    pub narrowed: &'a mut DenseMap<DefId, TypeId>,
    /// Active scalar refinement domains.
    pub domains: &'a mut DenseMap<DefId, ScalarDomain>,
    /// Synthesized expression types keyed by `ExprId.0`.
    pub expr_types: &'a mut DenseMap<u32, TypeId>,
    /// Selected overload/UFCS targets keyed by `ExprId.0`.
    pub selected_calls: &'a mut DenseMap<u32, DefId>,
    /// Active lexical `SymId -> DefId` bindings (for punned call arguments).
    pub scope_syms: &'a mut FastHashMap<SymId, DefId>,
    /// Whether the current narrowed branch is statically unreachable (`never`).
    pub unreachable: &'a mut bool,
    /// Statically dead branch roots recorded during speculative checking.
    pub dead_branches: &'a mut DeadBranchTable,
}

#[derive(Clone, Copy, Debug)]
enum SpecUndo {
    DefType {
        def: DefId,
        prev: Option<TypeId>,
    },
    ExprType {
        expr: u32,
        prev: Option<TypeId>,
    },
    SelectedCall {
        expr: u32,
        prev: Option<DefId>,
    },
    DeadBranch {
        expr: ExprId,
        prev: Option<DeadBranchEntry>,
    },
}

#[derive(Clone, Debug)]
enum NarrowUndo {
    NarrowedType {
        def: DefId,
        prev: Option<TypeId>,
    },
    ScalarDom {
        def: DefId,
        prev: Option<Box<ScalarDomain>>,
    },
    UnreachableFlag {
        prev: bool,
    },
    ScopeSym {
        sym: SymId,
        prev: Option<DefId>,
    },
}

/// Flat dual-trail undo transaction log supporting arbitrary nesting in `O(edits)`.
#[derive(Clone, Debug, Default)]
pub struct TrialTx {
    narrow_entries: Vec<NarrowUndo>,
    spec_entries: Vec<SpecUndo>,
    depth: u32,
}

impl TrialTx {
    /// Creates an empty transaction log at nesting depth `0`.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            narrow_entries: Vec::new(),
            spec_entries: Vec::new(),
            depth: 0,
        }
    }

    /// Returns `true` when at least one transaction or speculative scope is active.
    #[must_use]
    pub const fn is_active(&self) -> bool {
        self.depth > 0
    }

    /// Returns the current nesting depth (`0` outside any transaction).
    #[must_use]
    pub const fn depth(&self) -> u32 {
        self.depth
    }

    /// Returns the total number of queued undo entries across active transactions.
    #[must_use]
    pub fn undo_len(&self) -> usize {
        self.narrow_entries.len() + self.spec_entries.len()
    }

    /// Opens a new checkpoint capturing `diag_len`.
    #[must_use]
    pub fn begin(&mut self, diag_len: usize) -> TxMark {
        let mark = TxMark {
            narrow_len: self.narrow_entries.len(),
            spec_len: self.spec_entries.len(),
            diag_len,
            narrowed_stack_len: 0,
            refined_stack_len: 0,
            local_scope_len: 0,
            holes_len: 0,
            depth_before: self.depth,
        };
        self.depth = self.depth.saturating_add(1);
        mark
    }

    /// Records a single reversible undo entry if a transaction is currently active.
    #[inline]
    pub fn record(&mut self, entry: UndoEntry) {
        if self.depth == 0 {
            return;
        }
        match entry {
            UndoEntry::NarrowedType { def, prev } => {
                self.narrow_entries
                    .push(NarrowUndo::NarrowedType { def, prev });
            }
            UndoEntry::ScalarDom { def, prev } => {
                self.narrow_entries.push(NarrowUndo::ScalarDom {
                    def,
                    prev: prev.map(Box::new),
                });
            }
            UndoEntry::UnreachableFlag { prev } => {
                self.narrow_entries
                    .push(NarrowUndo::UnreachableFlag { prev });
            }
            UndoEntry::ScopeSym { sym, prev } => {
                self.narrow_entries.push(NarrowUndo::ScopeSym { sym, prev });
            }
            UndoEntry::DefType { def, prev } => {
                self.spec_entries.push(SpecUndo::DefType { def, prev });
            }
            UndoEntry::ExprType { expr, prev } => {
                self.spec_entries.push(SpecUndo::ExprType { expr, prev });
            }
            UndoEntry::SelectedCall { expr, prev } => {
                self.spec_entries
                    .push(SpecUndo::SelectedCall { expr, prev });
            }
            UndoEntry::DeadBranch { expr, prev } => {
                self.spec_entries.push(SpecUndo::DeadBranch { expr, prev });
            }
        }
    }

    /// Commits changes since `mark` into the enclosing transaction (or drops the
    /// trails when returning to top-level depth `0`).
    pub fn commit(&mut self, mark: TxMark) {
        self.depth = mark.depth_before;
        if self.depth == 0 {
            self.narrow_entries.clear();
            self.spec_entries.clear();
        }
    }

    /// Reverts every mutation recorded since `mark` in exact LIFO order and
    /// returns the diagnostic length to truncate back to.
    pub fn rollback(&mut self, mark: TxMark, tables: &mut TxTables<'_>) -> usize {
        while self.narrow_entries.len() > mark.narrow_len {
            if let Some(entry) = self.narrow_entries.pop() {
                apply_narrow_undo(entry, tables);
            }
        }
        while self.spec_entries.len() > mark.spec_len {
            if let Some(entry) = self.spec_entries.pop() {
                apply_spec_undo(entry, tables);
            }
        }
        self.depth = mark.depth_before;
        mark.diag_len
    }

    /// Reverts ONLY branch-local occurrence narrowings and lexical scope bindings
    /// recorded since `mark` in strict `O(narrowings_in_branch)`, leaving
    /// `expr_types`, `selected_calls`, `def_types`, and diagnostics untouched.
    pub fn rollback_narrowings(&mut self, mark: TxMark, tables: &mut TxTables<'_>) {
        while self.narrow_entries.len() > mark.narrow_len {
            if let Some(entry) = self.narrow_entries.pop() {
                apply_narrow_undo(entry, tables);
            }
        }
        self.depth = mark.depth_before;
        if self.depth == 0 {
            self.spec_entries.clear();
        }
    }
}

fn apply_spec_undo(entry: SpecUndo, tables: &mut TxTables<'_>) {
    match entry {
        SpecUndo::DefType { def, prev } => restore_dense(tables.def_types, def, prev),
        SpecUndo::ExprType { expr, prev } => restore_dense(tables.expr_types, expr, prev),
        SpecUndo::SelectedCall { expr, prev } => restore_dense(tables.selected_calls, expr, prev),
        SpecUndo::DeadBranch { expr, prev } => tables.dead_branches.restore_root(expr, prev),
    }
}

fn apply_narrow_undo(entry: NarrowUndo, tables: &mut TxTables<'_>) {
    match entry {
        NarrowUndo::NarrowedType { def, prev } => restore_dense(tables.narrowed, def, prev),
        NarrowUndo::ScalarDom { def, prev } => {
            restore_dense(tables.domains, def, prev.map(|b| *b));
        }
        NarrowUndo::UnreachableFlag { prev } => *tables.unreachable = prev,
        NarrowUndo::ScopeSym { sym, prev } => match prev {
            Some(d) => {
                tables.scope_syms.insert(sym, d);
            }
            None => {
                tables.scope_syms.remove(&sym);
            }
        },
    }
}

fn restore_dense<K: zed_ds::Id, V>(map: &mut DenseMap<K, V>, key: K, prev: Option<V>) {
    match prev {
        Some(v) => {
            let _ = map.insert(key, v);
        }
        None => {
            let _ = map.remove(key);
        }
    }
}
