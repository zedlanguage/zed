//! Unit-qualifier binding, selective-import tiering, cached UFCS overload-set
//! lookup, and lazy `O(L)` [`SpellingIndex`] typo suggestions for [`LexicalEnv`].

use zed_ds::Arena;
use zed_intern::{SpellingIndex, StringInterner, SymId, SymSet};
use zed_span::Span;

use crate::model::{
    DefId, DefKind, Namespace, OverloadSetId, Resolution, ResolveError, Scope, ScopeId, ScopeKind,
    TypoSuggestion, UnitId,
};
use crate::scopes::{LexicalEnv, TrailEntry, TyEntry, UnitAliasEntry, ValEntry};

/// Returns `true` when cross-scope function overload merging applies (`design/04-03 §5.2`):
/// Tiers (2)-(4) merge (`Unit`/`Prelude` except per-unit Tier-4 preludes), while Tier-1
/// block scopes shadow outer chains in `O(1)`.
pub(crate) fn can_merge_cross_scope_overloads(
    scopes: &Arena<ScopeId, Scope>,
    outer: ScopeId,
    inner: ScopeId,
) -> bool {
    let inner_tier_2_4 = scopes
        .get(inner)
        .is_some_and(|s| matches!(s.kind, ScopeKind::Unit | ScopeKind::Prelude));
    let outer_unit_prelude = outer != ScopeId(0)
        && scopes
            .get(outer)
            .is_some_and(|s| s.kind == ScopeKind::Prelude);
    inner_tier_2_4 && !outer_unit_prelude
}

/// Cached UFCS candidate-set state for one method name, enabling `O(1)`
/// amortized prefix interning and incremental updates across interleaved decls.
#[derive(Clone, Copy, Debug)]
pub(crate) struct UfcsCacheEntry {
    method_chain: Option<(u32, u32)>,
    val_chain: Option<(u32, u32)>,
    merged: Option<(u32, u32)>,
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
                && can_merge_cross_scope_overloads(&self.scopes, top.scope, scope)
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
    /// in `O(1)` amortized time by sharing frozen append-only chains and
    /// applying incremental delta appends when methods and values coexist.
    pub fn lookup_ufcs_set(&mut self, method_name: SymId) -> Option<OverloadSetId> {
        let cur_m = self.method_chain(method_name);
        let cur_v = self.overloadable_value_chain(method_name);
        let prev = self.cached_ufcs.get(method_name.0).copied();
        if let Some(c) = prev
            && c.method_chain == cur_m
            && c.val_chain == cur_v
        {
            return c.set_id;
        }
        let (merged, set_id) = match (cur_m, cur_v) {
            (None, None) => (None, None),
            (None, Some((vl, vn))) => (
                None,
                Some(self.overloads.intern_prefix(method_name, vl, vn)),
            ),
            (Some((ml, mn)), None) => (
                None,
                Some(self.overloads.intern_prefix(method_name, ml, mn)),
            ),
            (Some(m_ch), Some(v_ch)) => {
                let chain = self.merge_ufcs_chains(prev, m_ch, v_ch);
                let id = self.overloads.intern_prefix(method_name, chain.0, chain.1);
                (Some(chain), Some(id))
            }
        };
        let _ = self.cached_ufcs.insert(
            method_name.0,
            UfcsCacheEntry {
                method_chain: cur_m,
                val_chain: cur_v,
                merged,
                set_id,
            },
        );
        set_id
    }

    fn merge_ufcs_chains(
        &mut self,
        prev: Option<UfcsCacheEntry>,
        m_ch: (u32, u32),
        v_ch: (u32, u32),
    ) -> (u32, u32) {
        if let Some(c) = prev
            && let Some((mut u_list, mut u_len)) = c.merged
            && let Some((pm_list, pm_len)) = c.method_chain
            && let Some((pv_list, pv_len)) = c.val_chain
            && pm_list == m_ch.0
            && pm_len <= m_ch.1
            && pv_list == v_ch.0
            && pv_len <= v_ch.1
        {
            let m_delta: Vec<DefId> = self
                .overloads
                .list_slice(m_ch.0, m_ch.1)
                .get(pm_len as usize..)
                .unwrap_or(&[])
                .to_vec();
            let v_delta: Vec<DefId> = self
                .overloads
                .list_slice(v_ch.0, v_ch.1)
                .get(pv_len as usize..)
                .unwrap_or(&[])
                .to_vec();
            for d in m_delta.into_iter().chain(v_delta) {
                (u_list, u_len) = self.overloads.append_or_fork(u_list, u_len, d);
            }
            return (u_list, u_len);
        }
        let m_slice = self.overloads.list_slice(m_ch.0, m_ch.1);
        let v_slice = self.overloads.list_slice(v_ch.0, v_ch.1);
        let merged = merge_sorted_dedup_defs(m_slice, v_slice);
        self.overloads.push_sorted_chain(merged)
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
                .map_or_else(Vec::new, <[DefId]>::to_vec);
        }
        match (cur_m, cur_v) {
            (None, None) => Vec::new(),
            (None, Some((vl, vn))) => self.overloads.list_slice(vl, vn).to_vec(),
            (Some((ml, mn)), None) => self.overloads.list_slice(ml, mn).to_vec(),
            (Some((ml, mn)), Some((vl, vn))) => merge_sorted_dedup_defs(
                self.overloads.list_slice(ml, mn),
                self.overloads.list_slice(vl, vn),
            ),
        }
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

fn merge_sorted_dedup_defs(a: &[DefId], b: &[DefId]) -> Vec<DefId> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        let next = match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                i += 1;
                a[i - 1]
            }
            std::cmp::Ordering::Greater => {
                j += 1;
                b[j - 1]
            }
            std::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
                a[i - 1]
            }
        };
        if out.last().copied() != Some(next) {
            out.push(next);
        }
    }
    for &d in &a[i..] {
        if out.last().copied() != Some(d) {
            out.push(d);
        }
    }
    for &d in &b[j..] {
        if out.last().copied() != Some(d) {
            out.push(d);
        }
    }
    out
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
