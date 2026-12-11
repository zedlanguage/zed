//! Side-tables on [`AstArena`] for specification clauses (`struct` laws per
//! `syntax.peg:90` and `proof { ... }` trailers on callables per `syntax.peg:117`).

#![forbid(unsafe_code)]

use zed_intern::{SymId, SymMap, SymSet};
use zed_span::Span;

use super::{AstArena, Decl, DeclId, ExprId, InterfaceMember, Param, TypeId, insert_sorted_kv};

/// Algebraic law entry nested inside a `struct` declaration (`syntax.peg:90`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructLaw {
    /// Index into `Decl::Struct::fields` before which this law appeared in source order.
    pub insert_before: usize,
    /// Law name.
    pub name: SymId,
    /// Quantified law parameters.
    pub params: Vec<Param>,
    /// Boolean law predicate expression.
    pub body: ExprId,
    /// Span covering the law entry.
    pub span: Span,
}

/// Compact side-tables owned by [`AstArena`] for callable proof trailers and struct laws.
#[derive(Clone, Debug, Default)]
pub(super) struct SpecMetaTables {
    erased_params: std::collections::BTreeSet<Span>,
    decl_proofs: Vec<(DeclId, Vec<ExprId>)>,
    struct_laws: Vec<(DeclId, Vec<StructLaw>)>,
}

impl SpecMetaTables {
    pub(super) const fn new() -> Self {
        Self {
            erased_params: std::collections::BTreeSet::new(),
            decl_proofs: Vec::new(),
            struct_laws: Vec::new(),
        }
    }
}

impl AstArena {
    pub(crate) fn mark_erased_param(&mut self, span: Span) {
        self.spec_meta.erased_params.insert(span);
    }

    /// Whether this parameter is restricted to specification expressions.
    #[must_use]
    pub fn is_erased_param(&self, p: &Param) -> bool {
        self.spec_meta.erased_params.contains(&p.span)
    }

    /// Attaches one or more `proof { ... }` trailer blocks to a callable declaration.
    pub fn set_decl_proofs(&mut self, id: DeclId, proofs: Vec<ExprId>) {
        if !proofs.is_empty() {
            insert_sorted_kv(&mut self.spec_meta.decl_proofs, id, proofs);
        }
    }

    /// Returns `proof { ... }` trailer blocks attached to `id`, if any.
    #[must_use]
    pub fn decl_proofs(&self, id: DeclId) -> &[ExprId] {
        self.spec_meta
            .decl_proofs
            .binary_search_by_key(&id, |&(decl_id, _)| decl_id)
            .ok()
            .map_or(&[], |idx| self.spec_meta.decl_proofs[idx].1.as_slice())
    }

    /// Attaches `law` entries declared inside a `struct` body (`syntax.peg:90`).
    pub fn set_struct_laws(&mut self, id: DeclId, laws: Vec<StructLaw>) {
        if !laws.is_empty() {
            insert_sorted_kv(&mut self.spec_meta.struct_laws, id, laws);
        }
    }

    /// Returns `law` entries attached to a `struct` declaration, if any.
    #[must_use]
    pub fn struct_laws(&self, id: DeclId) -> &[StructLaw] {
        self.spec_meta
            .struct_laws
            .binary_search_by_key(&id, |&(decl_id, _)| decl_id)
            .ok()
            .map_or(&[], |idx| self.spec_meta.struct_laws[idx].1.as_slice())
    }

    fn build_interface_map(&self) -> SymMap<DeclId> {
        let mut by_name = SymMap::new();
        for raw in 0..self.decl_count() {
            let mut id = DeclId(raw as u32);
            while let Some(Decl::Annotated { decl, .. }) = self.decl(id) {
                id = *decl;
            }
            if let Some(Decl::Interface { name, .. }) = self.decl(id)
                && !by_name.contains_key(*name)
            {
                by_name.insert(*name, id);
            }
        }
        by_name
    }

    fn collect_inherited_interface_fields(
        &self,
        by_name: &SymMap<DeclId>,
        root_iface: SymId,
        visited: &mut SymSet,
        seen_fields: &mut SymSet,
        out: &mut Vec<(SymId, TypeId)>,
    ) {
        let mut work = vec![root_iface];
        while let Some(cur) = work.pop() {
            if !visited.insert(cur) {
                continue;
            }
            let Some(&did) = by_name.get(cur) else {
                continue;
            };
            let Some(Decl::Interface { members, .. }) = self.decl(did) else {
                continue;
            };
            for m in members {
                match m {
                    InterfaceMember::Field { name, ty, .. } => {
                        if seen_fields.insert(*name) {
                            out.push((*name, *ty));
                        }
                    }
                    InterfaceMember::Import { path, .. } => {
                        if let [target] = path.as_slice() {
                            work.push(*target);
                        }
                    }
                    InterfaceMember::Law { .. } => {}
                }
            }
        }
    }

    /// Collects all `(field_name, field_ty)` pairs declared directly or
    /// transitively via same-unit `import` clauses on `interface root_iface`,
    /// strictly iteratively and cycle-safely.
    #[must_use]
    pub fn inherited_interface_fields(&self, root_iface: SymId) -> Vec<(SymId, TypeId)> {
        let by_name = self.build_interface_map();
        let mut visited = SymSet::new();
        let mut seen_fields = SymSet::new();
        let mut out = Vec::new();
        self.collect_inherited_interface_fields(
            &by_name,
            root_iface,
            &mut visited,
            &mut seen_fields,
            &mut out,
        );
        out
    }

    /// Returns deduplicated `(field_name, field_ty, import_span)` entries inherited
    /// through `InterfaceMember::Import` clauses in `members` whose names are not
    /// already declared directly as `InterfaceMember::Field` entries in `members`.
    #[must_use]
    pub fn interface_imported_field_bindings(
        &self,
        members: &[InterfaceMember],
    ) -> Vec<(SymId, TypeId, Span)> {
        let mut seen = SymSet::new();
        for m in members {
            if let InterfaceMember::Field { name, .. } = m {
                seen.insert(*name);
            }
        }
        let has_imports = members
            .iter()
            .any(|m| matches!(m, InterfaceMember::Import { path, .. } if path.len() == 1));
        if !has_imports {
            return Vec::new();
        }
        let by_name = self.build_interface_map();
        let mut visited = SymSet::new();
        let mut out = Vec::new();
        let mut inherited = Vec::new();
        for m in members {
            if let InterfaceMember::Import { path, span, .. } = m
                && let [target] = path.as_slice()
            {
                inherited.clear();
                self.collect_inherited_interface_fields(
                    &by_name,
                    *target,
                    &mut visited,
                    &mut seen,
                    &mut inherited,
                );
                for (fname, fty) in inherited.drain(..) {
                    out.push((fname, fty, *span));
                }
            }
        }
        out
    }
}
