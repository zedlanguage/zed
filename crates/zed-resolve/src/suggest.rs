//! Unit-qualifier binding, selective-import tiering, cached UFCS overload-set
//! lookup, and lazy `O(L)` [`SpellingIndex`] typo suggestions for [`LexicalEnv`].

use zed_ds::Arena;
use zed_intern::{SpellingIndex, StringInterner, SymId, SymSet};
use zed_span::Span;

use crate::model::{
    DefId, DefInfo, DefKind, Namespace, OverloadSetId, Resolution, ResolveError, Scope, ScopeId,
    ScopeKind, TypoSuggestion, UnitId,
};
use crate::overload::{CandidateView, OverloadInterner};
use crate::scopes::{LexicalEnv, TrailEntry, TyEntry, UnitAliasEntry, ValEntry};

const fn is_synthetic_prelude_stub(info: &DefInfo) -> bool {
    matches!(info.kind, DefKind::Prelude { .. }) && info.scope.0 != 0
}

/// Returns `true` when cross-scope function overload merging applies (`design/04-03 §5.2`):
/// Tiers (2)-(3) (`ScopeKind::Unit`) and explicit manifest Tier-4 preludes
/// (non-root `ScopeKind::Prelude` without synthetic `DefKind::Prelude` stubs)
/// merge with outer Tiers (2)-(4) (`ScopeKind::Unit`, root built-in `ScopeId(0)`,
/// or explicit manifest `ScopeKind::Prelude` unit exports), while synthetic
/// embedded-prelude config stubs (`DefKind::Prelude` in non-root
/// `ScopeKind::Prelude`) and Tier-1 block scopes shadow cleanly in `O(1)`.
pub(crate) fn can_merge_cross_scope_overloads(
    scopes: &Arena<ScopeId, Scope>,
    defs: &Arena<DefId, DefInfo>,
    overloads: &OverloadInterner,
    outer: ValEntry,
    inner: ScopeId,
) -> bool {
    let inner_allows = match scopes.get(inner) {
        Some(s) if s.kind == ScopeKind::Unit => true,
        Some(s) if s.kind == ScopeKind::Prelude && inner != ScopeId(0) => !s
            .defs
            .last()
            .and_then(|&d| defs.get(d))
            .is_some_and(is_synthetic_prelude_stub),
        _ => false,
    };
    if !inner_allows {
        return false;
    }
    match scopes.get(outer.scope).map(|s| s.kind) {
        Some(ScopeKind::Unit) => true,
        Some(ScopeKind::Prelude) if outer.scope == ScopeId(0) => true,
        Some(ScopeKind::Prelude) => {
            let slice = overloads.list_slice(outer.list_id, outer.len);
            !slice.is_empty()
                && slice.iter().all(|&d| {
                    defs.get(d)
                        .is_some_and(|info| !is_synthetic_prelude_stub(info))
                })
        }
        _ => false,
    }
}

/// Cached UFCS candidate-set state for one method name, enabling `O(1)`
/// amortized prefix and lazy two-chain interning across chain switches.
#[derive(Clone, Copy, Debug)]
pub(crate) struct UfcsCacheEntry {
    method_chain: Option<(u32, u32)>,
    val_chain: Option<(u32, u32)>,
    set_id: Option<OverloadSetId>,
}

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
        self.sg_log.record_unit_alias(scope, alias, unit);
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
        let edge = if self
            .scopes
            .get(scope)
            .is_some_and(|s| s.kind == ScopeKind::Prelude)
        {
            crate::scope_graph::ScopeEdgeKind::Wildcard
        } else {
            crate::scope_graph::ScopeEdgeKind::Import
        };
        if let Some(unit_top) = self.unit_stacks.get(name.0).and_then(|v| v.last())
            && unit_top.scope == scope
        {
            return Err(ResolveError::AmbiguousName {
                name,
                span,
                candidates: vec![def_id],
            });
        }
        self.sg_log
            .record_import(scope, edge, Namespace::Value, name, def_id);
        let stack = self.val_stacks.get_or_insert_with(name.0, Vec::new);
        if let Some(top) = stack.last_mut() {
            if top.scope == scope {
                if self
                    .overloads
                    .list_slice(top.list_id, top.len)
                    .binary_search(&def_id)
                    .is_ok()
                {
                    return Ok(());
                }
                let (list_id, len) = self.overloads.append_or_fork(top.list_id, top.len, def_id);
                top.list_id = list_id;
                top.len = len;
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
                && can_merge_cross_scope_overloads(
                    &self.scopes,
                    &self.defs,
                    &self.overloads,
                    *top,
                    scope,
                )
            {
                let (list_id, len) = self.overloads.append_or_fork(top.list_id, top.len, def_id);
                stack.push(ValEntry::new(scope, list_id, len, true));
                self.trail.push(TrailEntry::Value(name));
                return Ok(());
            }
        }
        let was_empty = stack.is_empty();
        let (list_id, len) = self.overloads.new_list(def_id);
        stack.push(ValEntry::new(scope, list_id, len, overloadable));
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
        let edge = if self
            .scopes
            .get(scope)
            .is_some_and(|s| s.kind == ScopeKind::Prelude)
        {
            crate::scope_graph::ScopeEdgeKind::Wildcard
        } else {
            crate::scope_graph::ScopeEdgeKind::Import
        };
        self.sg_log
            .record_import(scope, edge, Namespace::Type, name, def_id);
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
            return Err(self.overloads.list_slice(entry.list_id, entry.len).to_vec());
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
                    && self
                        .overloads
                        .list_slice(e.list_id, e.len)
                        .iter()
                        .rev()
                        .any(|&d| {
                            !matches!(
                                self.defs.get(d).map(|info| info.kind),
                                Some(DefKind::Prelude { .. })
                            )
                        })
            })
    }

    pub(crate) fn same_scope_value_defs(&self, name: SymId, scope: ScopeId) -> Option<&[DefId]> {
        let top = self.val_stacks.get(name.0)?.last()?;
        (top.scope == scope).then(|| self.overloads.list_slice(top.list_id, top.len))
    }

    fn overloadable_value_chain(&self, name: SymId) -> Option<(u32, u32)> {
        self.val_stacks
            .get(name.0)?
            .iter()
            .rev()
            .find(|e| e.overloadable && !e.ambiguous)
            .map(|e| (e.list_id, e.len))
    }

    fn method_chain(&self, method_name: SymId) -> Option<(u32, u32)> {
        self.methods_by_name.get(method_name.0)?.last().copied()
    }

    /// Interns and caches the canonical UFCS candidate set for `method_name`
    /// in `O(1)` amortized time and `O(1)` heap bytes via lazy two-chain sharing
    /// without ever copying method or value candidate chains across scope switches.
    pub fn lookup_ufcs_set(&mut self, method_name: SymId) -> Option<OverloadSetId> {
        let cur_m = self.method_chain(method_name);
        let cur_v = self.overloadable_value_chain(method_name);
        if let Some(c) = self.cached_ufcs.get(method_name.0)
            && c.method_chain == cur_m
            && c.val_chain == cur_v
        {
            return c.set_id;
        }
        let set_id = match (cur_m, cur_v) {
            (None, None) => None,
            (None, Some((vl, vn))) => Some(self.overloads.intern_prefix(method_name, vl, vn)),
            (Some((ml, mn)), None) => Some(self.overloads.intern_prefix(method_name, ml, mn)),
            (Some(m_ch), Some(v_ch)) => Some(self.overloads.intern_pair(method_name, m_ch, v_ch)),
        };
        let _ = self.cached_ufcs.insert(
            method_name.0,
            UfcsCacheEntry {
                method_chain: cur_m,
                val_chain: cur_v,
                set_id,
            },
        );
        set_id
    }

    /// Collects all visible UFCS candidates for `method_name` (methods + overloadable
    /// free/prelude/imported functions) in deterministic sorted [`DefId`] order.
    #[must_use]
    pub fn lookup_ufcs(&self, method_name: SymId) -> Vec<DefId> {
        let cur_m = self.method_chain(method_name);
        let cur_v = self.overloadable_value_chain(method_name);
        if let Some(c) = self.cached_ufcs.get(method_name.0)
            && c.method_chain == cur_m
            && c.val_chain == cur_v
        {
            return c
                .set_id
                .and_then(|id| self.overloads.candidates_of(id))
                .map_or_else(Vec::new, CandidateView::to_vec);
        }
        let m_slice = cur_m.map_or(&[][..], |(ml, mn)| self.overloads.list_slice(ml, mn));
        let v_slice = cur_v.map_or(&[][..], |(vl, vn)| self.overloads.list_slice(vl, vn));
        CandidateView::new(m_slice, v_slice).to_vec()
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
