//! Side-tables on [`AstArena`] for specification clauses (`struct` laws per
//! `syntax.peg:90` and `proof { ... }` trailers on callables per `syntax.peg:117`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;

use super::{AstArena, DeclId, ExprId, Param, insert_sorted_kv};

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
}
