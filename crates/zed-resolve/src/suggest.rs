//! Unit-qualifier binding, selective-import tiering, cached UFCS overload-set
//! lookup, and lazy `O(L)` [`SpellingIndex`] typo suggestions for [`LexicalEnv`].

use zed_intern::{SpellingIndex, StringInterner, SymId, SymSet};
use zed_span::Span;

use crate::model::{
    DefId, DefKind, Namespace, OverloadSetId, Resolution, ResolveError, ScopeId, ScopeKind,
    TypoSuggestion, UnitId,
};
use crate::scopes::{
    LexicalEnv, TrailEntry, TyEntry, UnitAliasEntry, ValEntry, is_unit_prelude_scope,
};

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

    /// Binds a selectively imported value into the current scope tier, merging
    /// overloadable functions and deferring non-function conflicts to use sites.
    pub(crate) fn bind_selective_value(
        &mut self,
        name: SymId,
        def_id: DefId,
        span: Span,
        overloadable: bool,
    ) -> Result<(), ResolveError> {
        let scope = self.current_scope();
        if let Some(unit_top) = self.unit_stacks.get(name.0).and_then(|v| v.last())
            && unit_top.scope == scope
        {
            return Err(ResolveError::AmbiguousName {
                name,
                span,
                candidates: vec![def_id],
            });
        }
        let _ = self.cached_ufcs.remove(name.0);
        let stack = self.val_stacks.get_or_insert_with(name.0, Vec::new);
        if let Some(top) = stack.last_mut() {
            if top.scope == scope {
                if top.defs.contains(&def_id) {
                    return Ok(());
                }
                top.defs.push(def_id);
                top.cached_overload = None;
                if !(overloadable && top.overloadable && !top.ambiguous) {
                    top.overloadable = false;
                    top.ambiguous = true;
                }
                return Ok(());
            }
            if overloadable
                && top.overloadable
                && !top.ambiguous
                && !is_unit_prelude_scope(&self.scopes, top.scope)
            {
                let mut merged = top.defs.clone();
                if !merged.contains(&def_id) {
                    merged.push(def_id);
                }
                stack.push(ValEntry {
                    scope,
                    defs: merged,
                    overloadable: true,
                    ambiguous: false,
                    cached_overload: None,
                });
                self.trail.push(TrailEntry::Value(name));
                return Ok(());
            }
        }
        let was_empty = stack.is_empty();
        stack.push(ValEntry {
            scope,
            defs: vec![def_id],
            overloadable,
            ambiguous: false,
            cached_overload: None,
        });
        self.trail.push(TrailEntry::Value(name));
        if was_empty {
            let _ = self.visible_val_syms.insert(name);
            if self.val_spelling.is_some() {
                self.pending_val_spelling.push(name);
            }
        }
        Ok(())
    }

    /// Binds a selectively imported type into the current scope tier, deferring
    /// conflicting distinct types to use sites as [`ResolveError::AmbiguousName`].
    pub(crate) fn bind_selective_type(&mut self, name: SymId, def_id: DefId) {
        let scope = self.current_scope();
        let stack = self.ty_stacks.get_or_insert_with(name.0, Vec::new);
        if let Some(top) = stack.last_mut()
            && top.scope == scope
        {
            if top.def == def_id || top.ambiguous_defs.contains(&def_id) {
                return;
            }
            if top.ambiguous_defs.is_empty() {
                top.ambiguous_defs.push(top.def);
            }
            top.ambiguous_defs.push(def_id);
            return;
        }
        let was_empty = stack.is_empty();
        stack.push(TyEntry {
            scope,
            def: def_id,
            ambiguous_defs: Vec::new(),
        });
        self.trail.push(TrailEntry::Type(name));
        if was_empty {
            let _ = self.visible_ty_syms.insert(name);
            if self.ty_spelling.is_some() {
                self.pending_ty_spelling.push(name);
            }
        }
    }

    /// Resolves `name` in the value namespace, returning `Err(candidates)` when
    /// the innermost matching tier carries deferred selective-import ambiguity.
    pub(crate) fn lookup_value_checked(
        &mut self,
        name: SymId,
    ) -> Result<Option<Resolution>, Vec<DefId>> {
        if let Some(entry) = self.val_stacks.get(name.0).and_then(|s| s.last())
            && entry.ambiguous
        {
            let mut candidates = entry.defs.clone();
            candidates.sort_unstable();
            candidates.dedup();
            return Err(candidates);
        }
        Ok(self.lookup_value(name))
    }

    /// Resolves `name` in the type namespace, returning `Err(candidates)` when
    /// the innermost matching tier carries deferred selective-import ambiguity.
    pub(crate) fn lookup_type_checked(&self, name: SymId) -> Result<Option<DefId>, Vec<DefId>> {
        let Some(entry) = self.ty_stacks.get(name.0).and_then(|s| s.last()) else {
            return Ok(None);
        };
        if !entry.ambiguous_defs.is_empty() {
            let mut candidates = entry.ambiguous_defs.clone();
            candidates.sort_unstable();
            candidates.dedup();
            return Err(candidates);
        }
        Ok(Some(entry.def))
    }

    /// Returns `true` if `name` is currently bound as a non-prelude value/local/param.
    #[must_use]
    pub fn has_non_prelude_value(&self, name: SymId) -> bool {
        self.val_stacks
            .get(name.0)
            .and_then(|s| s.last())
            .is_some_and(|e| {
                self.scopes
                    .get(e.scope)
                    .is_some_and(|s| s.kind != ScopeKind::Prelude)
                    && e.defs.iter().any(|&d| {
                        !matches!(
                            self.defs.get(d).map(|info| info.kind),
                            Some(DefKind::Prelude { .. })
                        )
                    })
            })
    }

    pub(crate) fn same_scope_value_defs(&self, name: SymId, scope: ScopeId) -> Option<&[DefId]> {
        let top = self.val_stacks.get(name.0)?.last()?;
        (top.scope == scope).then_some(top.defs.as_slice())
    }

    pub(crate) fn overloadable_value_defs(&self, name: SymId) -> Option<&[DefId]> {
        self.val_stacks
            .get(name.0)?
            .iter()
            .rev()
            .find(|e| e.overloadable && !e.ambiguous)
            .map(|e| e.defs.as_slice())
    }

    /// Interns and caches the canonical UFCS candidate set for `method_name`
    /// (`O(K log K)` once per name, `O(1)` and zero-allocation on cache hit).
    pub fn lookup_ufcs_set(&mut self, method_name: SymId) -> Option<OverloadSetId> {
        if let Some(&cached) = self.cached_ufcs.get(method_name.0) {
            return cached;
        }
        let candidates = self.collect_ufcs_candidates(method_name);
        let set_id = if candidates.is_empty() {
            None
        } else {
            Some(self.overloads.intern(method_name, candidates))
        };
        let _ = self.cached_ufcs.insert(method_name.0, set_id);
        set_id
    }

    /// Collects all visible UFCS candidates for `method_name` (methods + overloadable
    /// free/prelude/imported functions) in deterministic sorted [`DefId`] order.
    #[must_use]
    pub fn lookup_ufcs(&self, method_name: SymId) -> Vec<DefId> {
        if let Some(&cached) = self.cached_ufcs.get(method_name.0) {
            return cached
                .and_then(|id| self.overloads.get(id))
                .map_or_else(Vec::new, |set| set.candidates.clone());
        }
        self.collect_ufcs_candidates(method_name)
    }

    fn collect_ufcs_candidates(&self, method_name: SymId) -> Vec<DefId> {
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
        let mut idx = SpellingIndex::with_capacity(visible.len(), visible.len().saturating_mul(8));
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
    text: &str,
    visible: &SymSet,
    max_results: usize,
) -> Vec<TypoSuggestion> {
    if max_results == 0 {
        return Vec::new();
    }
    if max_results == 1 {
        return index
            .nearest_in_scope(interner, text, visible)
            .map(|s| TypoSuggestion {
                name: s.sym,
                distance: s.distance,
            })
            .into_iter()
            .collect();
    }
    index
        .suggest(interner, text, max_results.saturating_mul(4))
        .into_iter()
        .filter(|s| visible.contains(s.sym))
        .take(max_results)
        .map(|s| TypoSuggestion {
            name: s.sym,
            distance: s.distance,
        })
        .collect()
}
