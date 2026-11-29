//! Unit-qualifier binding, UFCS lookup, and lazy `O(L)` [`SpellingIndex`]
//! typo suggestion helpers for [`LexicalEnv`].

use zed_intern::{SpellingIndex, StringInterner, SymId, SymSet};
use zed_span::Span;

use crate::model::{DefId, Namespace, ResolveError, TypoSuggestion, UnitId};
use crate::scopes::{LexicalEnv, TrailEntry, UnitAliasEntry};

impl LexicalEnv {
    /// Binds a unit qualifier alias (`import a.b [as alias]`) in the current scope.
    pub fn define_unit_alias(
        &mut self,
        alias: SymId,
        unit: UnitId,
        span: Span,
    ) -> Result<(), ResolveError> {
        let scope = self.current_scope();
        if let Some(defs) = self.same_scope_value_defs(alias, scope) {
            return Err(ResolveError::AmbiguousName {
                name: alias,
                span,
                candidates: defs.to_vec(),
            });
        }
        let stack = self.unit_stacks.get_or_insert_with(alias.0, Vec::new);
        if let Some(&top) = stack.last()
            && top.scope == scope
        {
            if top.unit == unit {
                return Ok(());
            }
            return Err(ResolveError::DuplicateDef {
                name: alias,
                namespace: Namespace::Unit,
                first: top.span,
                second: span,
            });
        }
        stack.push(UnitAliasEntry { scope, unit, span });
        self.trail.push(TrailEntry::Unit(alias));
        Ok(())
    }

    /// Resolves a unit qualifier alias in `O(1)` time.
    #[must_use]
    pub fn lookup_unit_alias(&self, name: SymId) -> Option<UnitId> {
        self.unit_stacks.get(name.0)?.last().map(|e| e.unit)
    }

    /// Collects all visible UFCS candidates for `method_name` (methods + overloadable
    /// free/prelude/imported functions) in deterministic sorted [`DefId`] order.
    #[must_use]
    pub fn lookup_ufcs(&self, method_name: SymId) -> Vec<DefId> {
        let mut candidates = Vec::new();
        if let Some(methods) = self.methods_by_name.get(method_name.0) {
            candidates.extend_from_slice(methods);
        }
        if let Some(defs) = self.overloadable_value_defs(method_name) {
            candidates.extend_from_slice(defs);
        }
        candidates.sort_unstable();
        candidates.dedup();
        candidates
    }

    /// Lazily builds/updates the value [`SpellingIndex`] and suggests up to
    /// `max_results` visible typos in `O(L)` amortized time.
    pub fn suggest_value_typos(
        &mut self,
        interner: &StringInterner,
        query: SymId,
        max_results: usize,
    ) -> Vec<TypoSuggestion> {
        let Some(text) = interner.resolve(query) else {
            return Vec::new();
        };
        let index = ensure_spelling_index(
            &mut self.val_spelling,
            &self.visible_val_syms,
            &mut self.pending_val_spelling,
            interner,
        );
        collect_scoped_suggestions(index, interner, text, &self.visible_val_syms, max_results)
    }

    /// Lazily builds/updates the type [`SpellingIndex`] and suggests up to
    /// `max_results` visible type typos in `O(L)` amortized time.
    pub fn suggest_type_typos(
        &mut self,
        interner: &StringInterner,
        query: SymId,
        max_results: usize,
    ) -> Vec<TypoSuggestion> {
        let Some(text) = interner.resolve(query) else {
            return Vec::new();
        };
        let index = ensure_spelling_index(
            &mut self.ty_spelling,
            &self.visible_ty_syms,
            &mut self.pending_ty_spelling,
            interner,
        );
        collect_scoped_suggestions(index, interner, text, &self.visible_ty_syms, max_results)
    }
}

fn ensure_spelling_index<'a>(
    slot: &'a mut Option<SpellingIndex>,
    visible: &SymSet,
    pending: &mut Vec<SymId>,
    interner: &StringInterner,
) -> &'a SpellingIndex {
    let index = slot.get_or_insert_with(|| {
        let mut idx = SpellingIndex::new();
        for sym in visible.iter() {
            let _ = idx.insert(interner, sym);
        }
        pending.clear();
        idx
    });
    for sym in pending.drain(..) {
        let _ = index.insert(interner, sym);
    }
    index
}

fn collect_scoped_suggestions(
    index: &SpellingIndex,
    interner: &StringInterner,
    query: &str,
    visible: &SymSet,
    max_results: usize,
) -> Vec<TypoSuggestion> {
    if max_results == 0 || visible.is_empty() {
        return Vec::new();
    }
    index
        .suggest_typos(interner, query, usize::MAX)
        .into_iter()
        .filter(|s| visible.contains(s.sym))
        .take(max_results)
        .map(|s| TypoSuggestion {
            name: s.sym,
            distance: s.distance,
        })
        .collect()
}
