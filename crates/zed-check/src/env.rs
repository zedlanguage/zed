//! Flat `DenseMap`-backed typing environment ([`TypeEnv`]), callable signature
//! metadata, failure-atom provenance, and immutable [`TypedUnit`] output.

use zed_diag::{DiagBag, DiagDoc};
use zed_domains::ScalarDomain;
use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{DeclId, ExprId, PatId, TypeId as AstTypeId};
use zed_types::{TypeArena, TypeId};

use crate::atom_bubble::AtomBubblePolicy;
use crate::coll_ops::CollectionOp;
use crate::match_sound::PatGuardPlan;
pub use crate::ops_num::type_to_scalar_domain;
use crate::record::StructInfo;
use crate::remap::{RemapPlan, RemapTable};
use crate::repairs::DivZeroOrigin;
use crate::tx::{TrialTx, TxMark, TxTables, UndoEntry};
use crate::ufcs_buckets::{BucketCacheKey, OverloadBuckets};

/// Single parameter signature metadata stored on a callable definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParamSig {
    /// Interned parameter name.
    pub name: SymId,
    /// True when declared `positional`.
    pub positional: bool,
    /// Lowered semantic parameter type.
    pub ty: TypeId,
    /// True when a default value expression was supplied on the parameter.
    pub has_default: bool,
    /// Source span of the parameter declaration.
    pub span: Span,
}

/// Lowered callable signature metadata for functions, methods, and prelude funcs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnSig {
    /// Definition handle of this callable.
    pub def_id: DefId,
    /// Interned function or method name.
    pub name: SymId,
    /// Ordered parameter signatures (for methods, `params[0]` is the receiver).
    pub params: Vec<ParamSig>,
    /// Declared or inferred return type (`None` only before body inference finishes).
    pub ret_ty: TypeId,
    /// True when declared as `Type.method(...)`.
    pub is_method: bool,
    /// True only when defined by the compiler standard prelude (`DefKind::Prelude`).
    pub is_prelude: bool,
    /// Declaration source span.
    pub span: Span,
    /// Return-type annotation span when explicitly written.
    pub ret_span: Option<Span>,
}

/// Immutable checking result produced by [`crate::check_unit`] and consumed
/// directly by downstream elaboration and diagnostics.
#[derive(Clone, Debug)]
pub struct TypedUnit {
    /// Interned semantic type arena.
    pub arena: TypeArena,
    /// Synthesized/checked expression types keyed by `ExprId.0`.
    pub expr_types: DenseMap<u32, TypeId>,
    /// Definition types keyed by [`DefId`].
    pub def_types: DenseMap<DefId, TypeId>,
    /// Selected overload/UFCS callee handles keyed by `ExprId.0`.
    pub selected_calls: DenseMap<u32, DefId>,
    /// Lowered `struct` definitions keyed by their [`DefId`].
    pub structs: FastHashMap<DefId, StructInfo>,
    /// Per-constructor-call runtime atom-bubbling policy keyed by `(call_expr, field)`.
    pub(crate) ctor_arg_bubbles: FastHashMap<(ExprId, SymId), AtomBubblePolicy>,
    /// Per-call runtime atom-bubbling policies in formal parameter slot order.
    pub(crate) call_arg_bubbles: FastHashMap<ExprId, Vec<AtomBubblePolicy>>,
    /// Per-pattern runtime guard and field-ordering plans shared by ZIR and kernel lowering.
    pub(crate) pat_guard_plans: FastHashMap<PatId, PatGuardPlan>,
    /// Resolved built-in collection operations keyed by expression id.
    pub(crate) coll_ops: FastHashMap<ExprId, CollectionOp>,
    /// Checked remap, grouping, and filter plans keyed by expression id.
    pub(crate) remaps: FastHashMap<ExprId, RemapPlan>,
    /// Source spans of built-in collection types/constructors/methods accepted by `zed-check`.
    pub(crate) resolved_builtin_spans: FastHashSet<Span>,
    /// Structured diagnostics and verified repair options.
    pub diags: DiagBag,
}

impl TypedUnit {
    /// Returns the lowered [`StructInfo`] for struct definition `def`, if any.
    #[must_use]
    pub fn struct_info(&self, def: DefId) -> Option<&StructInfo> {
        self.structs.get(&def)
    }

    /// Returns the resolved built-in [`CollectionOp`] for expression `eid`, if any.
    #[must_use]
    pub(crate) fn coll_op(&self, eid: ExprId) -> Option<CollectionOp> {
        self.coll_ops.get(&eid).copied()
    }

    /// Returns the checked [`RemapPlan`] for expression `eid`, if any.
    #[must_use]
    pub fn remap_plan(&self, eid: ExprId) -> Option<&RemapPlan> {
        self.remaps.get(&eid)
    }

    /// Returns the runtime guard/field-ordering plan for match pattern `pid`, if any.
    #[must_use]
    pub(crate) fn pat_guard_plan(&self, pid: PatId) -> Option<&PatGuardPlan> {
        self.pat_guard_plans.get(&pid)
    }

    /// Returns the runtime atom-bubbling policy for a struct constructor field argument.
    #[must_use]
    pub(crate) fn ctor_arg_bubble(&self, call_id: ExprId, field: SymId) -> AtomBubblePolicy {
        self.ctor_arg_bubbles
            .get(&(call_id, field))
            .cloned()
            .unwrap_or(AtomBubblePolicy::None)
    }

    /// Returns per-parameter-slot runtime atom-bubbling policies for call `call_id`, if any.
    #[must_use]
    pub fn call_arg_bubbles(&self, call_id: ExprId) -> Option<&[AtomBubblePolicy]> {
        self.call_arg_bubbles.get(&call_id).map(Vec::as_slice)
    }

    /// Returns the semantic [`TypeId`] assigned to `expr`, if any.
    #[must_use]
    pub fn expr_type(&self, expr: ExprId) -> Option<TypeId> {
        self.expr_types.get(expr.0).copied()
    }

    /// Returns the semantic [`TypeId`] assigned to `def`, if any.
    #[must_use]
    pub fn def_type(&self, def: DefId) -> Option<TypeId> {
        self.def_types.get(def).copied()
    }

    /// Returns the uniquely selected callable [`DefId`] for call/UFCS expression `expr`.
    #[must_use]
    pub fn selected_call(&self, expr: ExprId) -> Option<DefId> {
        self.selected_calls.get(expr.0).copied()
    }

    /// Returns `true` when checking emitted at least one error-severity diagnostic.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diags.has_errors()
    }
}

/// Explicit mutable checking environment backed by flat `DenseMap` tables and an
/// undo-log [`TrialTx`] (zero cloning, zero global caches).
pub struct TypeEnv {
    /// Hash-consed semantic type arena.
    pub arena: TypeArena,
    /// Base definition types (`DefId -> TypeId`).
    pub def_types: DenseMap<DefId, TypeId>,
    /// Active branch-narrowed type overrides (`DefId -> TypeId`).
    pub narrowed: DenseMap<DefId, TypeId>,
    /// Active scalar refinement domains (`DefId -> ScalarDomain`).
    pub domains: DenseMap<DefId, ScalarDomain>,
    /// Synthesized/checked expression types keyed by `ExprId.0`.
    pub expr_types: DenseMap<u32, TypeId>,
    /// Selected overload/UFCS targets keyed by `ExprId.0`.
    pub selected_calls: DenseMap<u32, DefId>,
    /// Lowered callable signatures keyed by [`DefId`].
    pub fn_sigs: FastHashMap<DefId, FnSig>,
    /// `O(1)` lookup from method/function name to all visible UFCS/overload candidates.
    pub ufcs_by_name: FastHashMap<SymId, Vec<DefId>>,
    /// Cached intersection types for `OverloadSetId`s (avoids `O(N^2)` rebuild per call).
    pub(crate) overload_set_tys: FastHashMap<u32, TypeId>,
    /// Cached first-parameter dispatch buckets per overload/UFCS set (`O(1)` call dispatch).
    pub(crate) overload_buckets: FastHashMap<BucketCacheKey, OverloadBuckets>,
    /// AST `struct` declaration handles (`DefId -> DeclId`) for lazy/ordered lowering.
    pub struct_ast_decls: FastHashMap<DefId, DeclId>,
    /// `O(1)` lookup from struct name symbol to its `DefId`.
    pub struct_by_name: FastHashMap<SymId, DefId>,
    /// Lowered structural `struct` metadata (`DefId -> StructInfo`).
    pub struct_defs: FastHashMap<DefId, StructInfo>,
    /// Per-constructor-call runtime atom-bubbling policy keyed by `(call_expr, field)`.
    pub(crate) ctor_arg_bubbles: FastHashMap<(ExprId, SymId), AtomBubblePolicy>,
    /// Per-call runtime atom-bubbling policies in formal parameter slot order.
    pub(crate) call_arg_bubbles: FastHashMap<ExprId, Vec<AtomBubblePolicy>>,
    /// Per-pattern runtime guard and field-ordering plans.
    pub(crate) pat_guard_plans: FastHashMap<PatId, PatGuardPlan>,
    /// Resolved built-in collection operations keyed by expression id.
    pub(crate) coll_ops: FastHashMap<ExprId, CollectionOp>,
    /// Checked remap plans, `@injective`/`unique` annotations, and pre-interned remap atoms.
    pub(crate) remaps: RemapTable,
    /// Source spans of built-in collection types/constructors/methods accepted by `zed-check`.
    pub(crate) resolved_builtin_spans: FastHashSet<Span>,
    /// Cycle guard while lowering mutually importing `struct` declarations.
    pub active_structs: FastHashSet<DefId>,
    /// AST type-alias definitions (`DefId -> AstTypeId`) for lazy alias expansion.
    pub type_aliases: FastHashMap<DefId, AstTypeId>,
    /// `O(1)` lookup from type-alias name symbol to its `DefId` (for method receivers).
    pub type_alias_by_name: FastHashMap<SymId, DefId>,
    /// Cached lowered type-alias bodies (`DefId -> TypeId`).
    pub lowered_aliases: FastHashMap<DefId, TypeId>,
    /// `O(1)` lookup from `(name, span)` to resolver-allocated `Param`/`Local` `DefId`.
    pub binder_defs: FastHashMap<(SymId, Span), DefId>,
    /// Active lexical `SymId -> DefId` table (undo-tracked for punned args).
    pub scope_syms: FastHashMap<SymId, DefId>,
    /// `O(1)` lookup from [`DefId`] to its resolved [`SymId`] name.
    pub(crate) def_names: DenseMap<DefId, SymId>,
    /// Undo-tracked stack of unique actively branch-narrowed [`DefId`]s (`O(1)` rollback).
    pub(crate) narrowed_stack: Vec<DefId>,
    /// Undo-tracked stack of function-local refined `(SymId, DefId)` bindings (`O(1)` rollback).
    pub(crate) refined_local_stack: Vec<(SymId, DefId)>,
    /// `O(1)` lookup for division-by-zero origin spans (feeds verified repairs).
    pub div_origins: FastHashMap<u32, DivZeroOrigin>,
    /// Pre-interned `#divByZero` symbol.
    pub div_by_zero_sym: SymId,
    /// Pre-interned `#divByZero` atom type.
    pub div_by_zero_ty: TypeId,
    /// Pre-interned `#outOfBounds` symbol.
    pub out_of_bounds_sym: SymId,
    /// Pre-interned `#outOfBounds` atom type.
    pub out_of_bounds_ty: TypeId,
    /// Pre-interned `#notFound` symbol.
    pub not_found_sym: SymId,
    /// Pre-interned `#notFound` atom type.
    pub not_found_ty: TypeId,
    /// Pre-interned `#empty` symbol.
    pub empty_sym: SymId,
    /// Pre-interned `#empty` atom type.
    pub empty_ty: TypeId,
    /// True when the active narrowed branch is statically unreachable.
    pub unreachable: bool,
    /// Collected structured diagnostics (stored as flat `Vec` for `O(1)` tx truncation).
    pub diags: Vec<DiagDoc>,
    /// Undo-trail transaction log.
    tx: TrialTx,
}

impl TypeEnv {
    /// Creates a checking environment seeded from `resolved` and standard prelude signatures.
    #[must_use]
    pub fn new(resolved: &ResolvedUnit, interner: &mut Interner) -> Self {
        let mut arena = TypeArena::new();
        let (div_by_zero_sym, out_of_bounds_sym) =
            (interner.intern("divByZero"), interner.intern("outOfBounds"));
        let (not_found_sym, empty_sym) = (interner.intern("notFound"), interner.intern("empty"));
        let (div_by_zero_ty, out_of_bounds_ty) =
            (arena.atom(div_by_zero_sym), arena.atom(out_of_bounds_sym));
        let (not_found_ty, empty_ty) = (arena.atom(not_found_sym), arena.atom(empty_sym));
        let remaps = RemapTable::new(&mut arena, interner);

        let mut env = Self {
            arena,
            def_types: DenseMap::new(),
            narrowed: DenseMap::new(),
            domains: DenseMap::new(),
            expr_types: DenseMap::new(),
            selected_calls: DenseMap::new(),
            fn_sigs: FastHashMap::default(),
            ufcs_by_name: FastHashMap::default(),
            overload_set_tys: FastHashMap::default(),
            overload_buckets: FastHashMap::default(),
            struct_ast_decls: FastHashMap::default(),
            struct_by_name: FastHashMap::default(),
            struct_defs: FastHashMap::default(),
            ctor_arg_bubbles: FastHashMap::default(),
            call_arg_bubbles: FastHashMap::default(),
            pat_guard_plans: FastHashMap::default(),
            coll_ops: FastHashMap::default(),
            remaps,
            resolved_builtin_spans: FastHashSet::default(),
            active_structs: FastHashSet::default(),
            type_aliases: FastHashMap::default(),
            type_alias_by_name: FastHashMap::default(),
            lowered_aliases: FastHashMap::default(),
            binder_defs: FastHashMap::default(),
            scope_syms: FastHashMap::default(),
            def_names: DenseMap::new(),
            narrowed_stack: Vec::new(),
            refined_local_stack: Vec::new(),
            div_origins: FastHashMap::default(),
            div_by_zero_sym,
            div_by_zero_ty,
            out_of_bounds_sym,
            out_of_bounds_ty,
            not_found_sym,
            not_found_ty,
            empty_sym,
            empty_ty,
            unreachable: false,
            diags: Vec::new(),
            tx: TrialTx::new(),
        };
        env.index_resolved_defs(resolved, interner);
        env
    }

    fn index_resolved_defs(&mut self, resolved: &ResolvedUnit, interner: &Interner) {
        for (def_id, info) in resolved.defs.iter_enumerated() {
            let _ = self.def_names.insert(def_id, info.name);
            match info.kind {
                DefKind::Param | DefKind::Local | DefKind::Value => {
                    self.binder_defs.insert((info.name, info.span), def_id);
                }
                DefKind::Prelude { is_func: true } => {
                    if let Some(name) = interner.resolve(info.name) {
                        crate::seed_prelude_func(self, def_id, info.name, name, info.span);
                    }
                }
                _ => {}
            }
        }
    }

    /// Looks up the resolver [`DefId`] for a parameter or local binder by `(name, span)`.
    #[must_use]
    pub fn binder_def(&self, name: SymId, span: Span) -> Option<DefId> {
        self.binder_defs.get(&(name, span)).copied()
    }

    /// Binds `sym -> def` in the active lexical scope (undo-tracked by `TrialTx`).
    pub fn bind_scope_sym(&mut self, sym: SymId, def: DefId) {
        let prev = self.scope_syms.insert(sym, def);
        self.tx.record(UndoEntry::ScopeSym { sym, prev });
        if self.tx.is_active()
            && self
                .def_types
                .get(def)
                .is_some_and(|&ty| crate::diag_constraints::is_refined_domain_type(&self.arena, ty))
        {
            self.refined_local_stack.push((sym, def));
        }
    }

    /// Resolves the innermost lexically visible [`DefId`] for `sym`, if any.
    #[must_use]
    pub fn lookup_scope_sym(&self, sym: SymId) -> Option<DefId> {
        self.scope_syms.get(&sym).copied()
    }

    /// Returns the effective type of `def` (branch narrowing if active, else base type).
    #[must_use]
    pub fn effective_type(&self, def: DefId) -> Option<TypeId> {
        self.narrowed
            .get(def)
            .copied()
            .or_else(|| self.def_types.get(def).copied())
    }

    /// Returns the active [`ScalarDomain`] for `def`, derived from its type when absent.
    #[must_use]
    pub fn scalar_domain(&self, def: DefId) -> ScalarDomain {
        if let Some(dom) = self.domains.get(def) {
            return dom.clone();
        }
        self.effective_type(def).map_or(ScalarDomain::Top, |ty| {
            type_to_scalar_domain(&self.arena, ty)
        })
    }

    /// Begins a nested undo-log transaction covering all mutable tables and diagnostics.
    #[must_use]
    pub fn begin_tx(&mut self) -> TxMark {
        self.tx
            .begin(self.diags.len())
            .with_stack_lens(self.narrowed_stack.len(), self.refined_local_stack.len())
    }

    /// Commits changes made since `mark`.
    pub fn commit_tx(&mut self, mark: TxMark) {
        self.tx.commit(mark);
    }

    /// Rolls back every table edit and diagnostic emitted since `mark`.
    pub fn rollback_tx(&mut self, mark: TxMark) {
        self.run_tx_rollback(mark, true);
    }

    /// Reverts only branch-local narrowings since `mark` in `O(branch_edits)`,
    /// keeping `expr_types`, `selected_calls`, and `diags` produced in the branch.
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
        };
        if full {
            let diag_len = self.tx.rollback(mark, &mut tables);
            self.diags.truncate(diag_len);
        } else {
            self.tx.rollback_narrowings(mark, &mut tables);
        }
        self.narrowed_stack.truncate(mark.narrowed_stack_len());
        self.refined_local_stack.truncate(mark.refined_stack_len());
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
        let dom = type_to_scalar_domain(&self.arena, ty);
        let prev_dom = self.domains.insert(def, dom);
        self.tx.record(UndoEntry::ScalarDom {
            def,
            prev: prev_dom,
        });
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

    /// Pushes a structured diagnostic into the bag.
    pub fn push_diag(&mut self, diag: DiagDoc) {
        self.diags.push(diag);
    }

    /// Records per-parameter-slot runtime atom-bubbling policies for `call_id`.
    pub(crate) fn set_call_arg_bubbles(&mut self, call_id: ExprId, bubbles: Vec<AtomBubblePolicy>) {
        if bubbles.iter().any(|b| !b.is_none()) {
            self.call_arg_bubbles.insert(call_id, bubbles);
        } else if !self.call_arg_bubbles.is_empty() {
            self.call_arg_bubbles.remove(&call_id);
        }
    }

    /// Consumes this session and returns the immutable [`TypedUnit`].
    #[must_use]
    pub fn into_typed_unit(self) -> TypedUnit {
        let mut bag = DiagBag::new();
        for d in self.diags {
            bag.push(d);
        }
        TypedUnit {
            arena: self.arena,
            expr_types: self.expr_types,
            def_types: self.def_types,
            selected_calls: self.selected_calls,
            structs: self.struct_defs,
            ctor_arg_bubbles: self.ctor_arg_bubbles,
            call_arg_bubbles: self.call_arg_bubbles,
            pat_guard_plans: self.pat_guard_plans,
            coll_ops: self.coll_ops,
            remaps: self.remaps.plans,
            resolved_builtin_spans: self.resolved_builtin_spans,
            diags: bag,
        }
    }
}
