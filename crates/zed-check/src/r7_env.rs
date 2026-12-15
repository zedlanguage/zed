//! Grouped `R7` state containers (`rt-compile`, `user-grammar`, `persist-store`)
//! embedded in [`crate::TypeEnv`] and [`crate::TypedUnit`] as a single field to
//! keep `crates/zed-check/src/env.rs` compact and conflict-free.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_syntax::ast::ExprId;
use zed_types::{TypeArena, TypeId};

use crate::persist_store_wire::StoreOpCall;
use crate::rt_compile_wire::RtCompileSitePlan;
use crate::store_schema::VersionedStoreSchema;
use crate::user_grammar_wire::{GrammarOpCall, UnitGrammarTable};

/// Mutable `R7` checking state embedded in [`crate::TypeEnv`].
#[derive(Clone, Debug)]
pub struct R7EnvState {
    /// Checked `compile(...)` call sites.
    pub(crate) rt_compile_sites: FastHashMap<ExprId, RtCompileSitePlan>,
    /// Compiled unit-wide embedded PEG user-grammar table.
    pub(crate) user_grammars: UnitGrammarTable,
    /// Checked per-expression grammar ops.
    pub(crate) grammar_ops: FastHashMap<ExprId, GrammarOpCall>,
    /// Checked per-expression persistent store ops.
    pub(crate) store_ops: FastHashMap<ExprId, StoreOpCall>,
    /// Inferred row types for literal `store_open` expressions.
    pub(crate) store_expr_row_tys: FastHashMap<ExprId, TypeId>,
    /// Active row types for bound store/txn handles.
    pub(crate) store_def_row_tys: FastHashMap<DefId, TypeId>,
    /// Literal schemas parsed on `store_open` / `store_migrate`.
    pub(crate) store_open_schemas: FastHashMap<ExprId, VersionedStoreSchema>,
    /// Pre-interned `#syntaxError` symbol.
    pub syntax_error_sym: SymId,
    /// Pre-interned `pos` field symbol.
    pub pos_sym: SymId,
    /// Pre-interned `expected` field symbol.
    pub expected_sym: SymId,
    /// Pre-interned `#none` symbol.
    pub none_sym: SymId,
    /// Pre-interned `#none` atom type.
    pub none_ty: TypeId,
    /// Pre-interned `#ok` atom type.
    pub ok_ty: TypeId,
    /// Pre-interned `#invalid` atom type.
    pub invalid_ty: TypeId,
    /// Pre-interned `#collision` atom type.
    pub collision_ty: TypeId,
    /// Pre-interned `#ioError` atom type.
    pub io_error_ty: TypeId,
    /// Pre-interned `#permissionDenied` atom type.
    pub permission_denied_ty: TypeId,
    /// Pre-interned `#contractMismatch` atom type.
    pub contract_mismatch_ty: TypeId,
}

impl R7EnvState {
    /// Initializes pre-interned `R7` symbols and atom types.
    #[must_use]
    pub fn init(arena: &mut TypeArena, interner: &mut Interner) -> Self {
        let syntax_error_sym = interner.intern("syntaxError");
        let pos_sym = interner.intern("pos");
        let expected_sym = interner.intern("expected");
        let none_sym = interner.intern("none");
        let ok_sym = interner.intern("ok");
        let invalid_sym = interner.intern("invalid");
        let collision_sym = interner.intern("collision");
        let io_error_sym = interner.intern("ioError");
        let pd_sym = interner.intern("permissionDenied");
        let cm_sym = interner.intern("contractMismatch");
        Self {
            rt_compile_sites: FastHashMap::default(),
            user_grammars: UnitGrammarTable::default(),
            grammar_ops: FastHashMap::default(),
            store_ops: FastHashMap::default(),
            store_expr_row_tys: FastHashMap::default(),
            store_def_row_tys: FastHashMap::default(),
            store_open_schemas: FastHashMap::default(),
            syntax_error_sym,
            pos_sym,
            expected_sym,
            none_sym,
            none_ty: arena.atom(none_sym),
            ok_ty: arena.atom(ok_sym),
            invalid_ty: arena.atom(invalid_sym),
            collision_ty: arena.atom(collision_sym),
            io_error_ty: arena.atom(io_error_sym),
            permission_denied_ty: arena.atom(pd_sym),
            contract_mismatch_ty: arena.atom(cm_sym),
        }
    }

    /// Consumes mutable checking state into immutable [`R7TypedState`].
    #[must_use]
    pub fn into_typed(self) -> R7TypedState {
        R7TypedState {
            rt_compile_sites: self.rt_compile_sites,
            user_grammars: self.user_grammars,
            grammar_ops: self.grammar_ops,
            store_ops: self.store_ops,
            store_open_schemas: self.store_open_schemas,
            store_sym_blob: Vec::new(),
        }
    }
}

/// Returns `true` when `span` was resolved by a built-in/grammar/store checker.
#[must_use]
pub fn is_resolved_builtin_span(typed: &crate::TypedUnit, span: zed_span::Span) -> bool {
    typed.resolved_builtin_spans.contains(&span)
}

/// Immutable `R7` checking outputs embedded in [`crate::TypedUnit`].
#[derive(Clone, Debug, Default)]
pub struct R7TypedState {
    /// Checked in-language `compile(...)` call sites (`R7-01/rt-compile`).
    pub(crate) rt_compile_sites: FastHashMap<ExprId, RtCompileSitePlan>,
    /// Compiled unit-wide embedded PEG user-grammar table (`R7-03b/user-grammar`).
    pub user_grammars: UnitGrammarTable,
    /// Checked per-expression grammar operations.
    pub(crate) grammar_ops: FastHashMap<ExprId, GrammarOpCall>,
    /// Checked per-expression persistent store operations (`R7-03b/persist-store`).
    pub(crate) store_ops: FastHashMap<ExprId, StoreOpCall>,
    /// Literal schemas parsed on `store_open` / `store_migrate`.
    pub(crate) store_open_schemas: FastHashMap<ExprId, VersionedStoreSchema>,
    /// Encoded `ZST1` column-symbol map for persistent store runtime conversion.
    pub(crate) store_sym_blob: Vec<u8>,
}
