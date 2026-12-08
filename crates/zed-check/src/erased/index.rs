//! Read-only pass-1 index of `@erased` declarations, flattened struct fields,
//! lexical `DeclId`-keyed type aliases, and purity summaries (`R6-R9-U2`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{DeclId, ExprId, TypeId};

use crate::struct_import::FlattenedStructField;

use super::is_builtin_impure_name;
use super::recv::RecvKind;
use super::type_scope::TypeTarget;

/// Read-only index of `@erased` declarations, struct fields, return shapes,
/// lexical `DeclId`-keyed type aliases, and transitively impure callables.
#[derive(Default)]
pub(super) struct ErasedIndex {
    pub(super) erased_struct_decls: FastHashSet<DeclId>,
    pub(super) erased_fields: FastHashSet<(DeclId, SymId)>,
    pub(super) report_erased_fields: FastHashSet<(SymId, SymId)>,
    pub(super) erased_field_any_owner: FastHashMap<SymId, SymId>,
    pub(super) erased_items: FastHashSet<SymId>,
    pub(super) top_structs: FastHashMap<SymId, DeclId>,
    pub(super) top_type_targets: FastHashMap<SymId, TypeTarget>,
    pub(super) type_alias_rhs: FastHashMap<DeclId, TypeId>,
    pub(super) type_owner_refs: FastHashMap<(DeclId, SymId), TypeTarget>,
    pub(super) top_fn_decls: FastHashMap<SymId, Option<DeclId>>,
    pub(super) top_method_decls: FastHashMap<(DeclId, SymId), Option<DeclId>>,
    pub(super) struct_decl_names: FastHashMap<DeclId, SymId>,
    pub(super) struct_field_owner: FastHashMap<(DeclId, SymId), DeclId>,
    pub(super) field_kinds: FastHashMap<(DeclId, SymId), RecvKind>,
    pub(super) fn_return_kinds: FastHashMap<SymId, Option<RecvKind>>,
    pub(super) method_return_kinds: FastHashMap<(DeclId, SymId), Option<RecvKind>>,
    pub(super) arrow_alias_decls: FastHashSet<DeclId>,
    pub(super) arrow_struct_decls: FastHashSet<DeclId>,
    pub(super) user_top_free_names: FastHashSet<SymId>,
    pub(super) impure_callables: FastHashSet<SymId>,
    pub(super) impure_exprs: FastHashSet<ExprId>,
    pub(super) impure_nested_decls: FastHashSet<DeclId>,
    pub(super) expr_captured_vars: FastHashMap<ExprId, Vec<SymId>>,
    pub(super) decl_captured_vars: FastHashMap<DeclId, Vec<SymId>>,
    pub(super) struct_field_order: FastHashMap<DeclId, Vec<SymId>>,
    pub(super) struct_flat_fields: FastHashMap<DeclId, Vec<FlattenedStructField>>,
    pub(super) impure_struct_defaults: FastHashMap<DeclId, FastHashSet<SymId>>,
    pub(super) struct_default_captured_vars: FastHashMap<(DeclId, SymId), Vec<SymId>>,
    pub(super) struct_default_has_call: FastHashSet<(DeclId, SymId)>,
    pub(super) struct_declared_fields: FastHashSet<(DeclId, SymId)>,
    pub(super) arrow_fields: FastHashSet<(DeclId, SymId)>,
}

impl ErasedIndex {
    pub(super) fn struct_name(&self, decl_id: DeclId) -> SymId {
        self.struct_decl_names
            .get(&decl_id)
            .copied()
            .unwrap_or(SymId(0))
    }

    pub(super) fn field_owner_decl(&self, struct_decl: DeclId, field: SymId) -> DeclId {
        self.struct_field_owner
            .get(&(struct_decl, field))
            .copied()
            .unwrap_or(struct_decl)
    }

    pub(super) fn owner_for_erased_field(
        &self,
        receiver_kind: Option<RecvKind>,
        field: SymId,
    ) -> Option<SymId> {
        match receiver_kind {
            Some(RecvKind::Struct(struct_decl)) => self
                .erased_fields
                .contains(&(struct_decl, field))
                .then(|| self.struct_name(struct_decl)),
            Some(RecvKind::LiteralRecord) => None,
            Some(RecvKind::AnonRecord | RecvKind::ArrayOf(_)) | None => {
                self.erased_field_any_owner.get(&field).copied()
            }
        }
    }

    /// Returns `true` iff `target_struct` is known and explicitly marks `field`
    /// as `@erased`. Anonymous/untyped records NEVER receive `@erased` privilege.
    pub(super) fn is_erased_record_field(
        &self,
        target_struct: Option<DeclId>,
        field: SymId,
    ) -> bool {
        target_struct.is_some_and(|d| self.erased_fields.contains(&(d, field)))
    }

    /// Returns `true` iff unshadowed top-level / built-in symbol `sym` directly
    /// or transitively performs an external effect (`readsExternal || writesExternal`).
    pub(super) fn is_top_impure_sym(&self, interner: &Interner, sym: SymId) -> bool {
        if self.impure_callables.contains(&sym) {
            return true;
        }
        !self.user_top_free_names.contains(&sym) && is_builtin_impure_name(interner, sym)
    }
}
