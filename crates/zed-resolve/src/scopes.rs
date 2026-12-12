//! `O(1)`-lookup lexical environment backed by per-symbol undo-trail stacks,
//! prelude/import/local overload merging, and UFCS method tracking.

use zed_ds::{Arena, DenseMap};
use zed_intern::{SpellingIndex, SymId, SymSet};
use zed_span::Span;

use crate::model::{
    DefId, DefInfo, DefKind, Namespace, OverloadSetId, Resolution, ResolveError, Scope, ScopeId,
    ScopeKind, UnitId, Visibility,
};
use crate::prelude::{OverloadInterner, PreludeConfig};
use crate::suggest::{UfcsCacheEntry, can_merge_cross_scope_overloads};

#[derive(Clone, Copy, Debug)]
pub(crate) struct ValEntry {
    pub(crate) scope: ScopeId,
    pub(crate) list_id: u32,
    pub(crate) len: u32,
    pub(crate) overloadable: bool,
    pub(crate) ambiguous: bool,
    pub(crate) cached_overload: Option<OverloadSetId>,
}

impl ValEntry {
    pub(crate) const fn new(scope: ScopeId, list_id: u32, len: u32, overloadable: bool) -> Self {
        Self {
            scope,
            list_id,
            len,
            overloadable,
            ambiguous: false,
            cached_overload: None,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct TyEntry {
    pub(crate) scope: ScopeId,
    pub(crate) def: DefId,
    pub(crate) ambiguous_defs: Vec<DefId>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct UnitAliasEntry {
    pub(crate) scope: ScopeId,
    pub(crate) unit: UnitId,
    pub(crate) span: Span,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum TrailEntry {
    Value(SymId),
    Type(SymId),
    Unit(SymId),
    Method(SymId),
}

#[derive(Clone, Copy, Debug)]
struct ActiveScope {
    scope: ScopeId,
    kind: ScopeKind,
    unit: UnitId,
    trail_mark: usize,
}

/// `O(1)`-lookup lexical environment backed by per-symbol undo-trail stacks.
///
/// Lookup cost is independent of nesting depth, enabling `O(N)` resolution even
/// under arbitrarily deep nested blocks and shadowing chains.
#[derive(Clone, Debug)]
pub struct LexicalEnv {
    /// All definitions allocated during resolution.
    pub defs: Arena<DefId, DefInfo>,
    /// All lexical scopes created during resolution.
    pub scopes: Arena<ScopeId, Scope>,
    /// Canonical deduplicated overload-set arena.
    pub overloads: OverloadInterner,
    pub(crate) val_stacks: DenseMap<u32, Vec<ValEntry>>,
    pub(crate) ty_stacks: DenseMap<u32, Vec<TyEntry>>,
    pub(crate) unit_stacks: DenseMap<u32, Vec<UnitAliasEntry>>,
    pub(crate) methods_by_name: DenseMap<u32, Vec<(u32, u32)>>,
    pub(crate) cached_ufcs: DenseMap<u32, UfcsCacheEntry>,
    pub(crate) visible_val_syms: SymSet,
    pub(crate) visible_ty_syms: SymSet,
    pub(crate) trail: Vec<TrailEntry>,
    active_scopes: Vec<ActiveScope>,
    method_depth: usize,
    pub(crate) val_spelling: Option<SpellingIndex>,
    pub(crate) ty_spelling: Option<SpellingIndex>,
    pub(crate) pending_val_spelling: Vec<SymId>,
    pub(crate) pending_ty_spelling: Vec<SymId>,
    pub(crate) sg_log: crate::scope_graph::ScopeGraphLog,
}

impl LexicalEnv {
    /// Creates a lexical environment seeded with `prelude` in its root scope.
    #[must_use]
    pub fn with_prelude(prelude: &PreludeConfig) -> Self {
        let mut env = Self {
            defs: Arena::new(),
            scopes: Arena::new(),
            overloads: OverloadInterner::new(),
            val_stacks: DenseMap::new(),
            ty_stacks: DenseMap::new(),
            unit_stacks: DenseMap::new(),
            methods_by_name: DenseMap::new(),
            cached_ufcs: DenseMap::new(),
            visible_val_syms: SymSet::new(),
            visible_ty_syms: SymSet::new(),
            trail: Vec::new(),
            active_scopes: Vec::new(),
            method_depth: 0,
            val_spelling: None,
            ty_spelling: None,
            pending_val_spelling: Vec::new(),
            pending_ty_spelling: Vec::new(),
            sg_log: crate::scope_graph::ScopeGraphLog::default(),
        };
        let sp = Span::synthetic();
        let _ = env.enter_scope(ScopeKind::Prelude, UnitId(0), sp);
        for &ty_name in &prelude.types {
            let _ = env.define_type(
                ty_name,
                DefKind::Prelude { is_func: false },
                Visibility::Public,
                sp,
                true,
            );
        }
        for &fn_name in &prelude.funcs {
            let _ = env.define_value(
                fn_name,
                DefKind::Prelude { is_func: true },
                Visibility::Public,
                sp,
                true,
                true,
            );
        }
        env
    }

    /// Returns the innermost active [`ScopeId`].
    #[must_use]
    pub fn current_scope(&self) -> ScopeId {
        self.active_scopes
            .last()
            .map_or(ScopeId(0), |active| active.scope)
    }

    /// Returns the active [`UnitId`].
    #[must_use]
    pub fn current_unit(&self) -> UnitId {
        self.active_scopes
            .last()
            .map_or(UnitId(0), |active| active.unit)
    }

    /// Returns `true` when currently inside a method declaration body (`this` is valid).
    #[must_use]
    pub const fn in_method(&self) -> bool {
        self.method_depth > 0
    }

    /// Pushes a fresh lexical scope as a child of the current scope in `O(1)`.
    pub fn enter_scope(&mut self, kind: ScopeKind, unit: UnitId, span: Span) -> ScopeId {
        let parent = self.active_scopes.last().map(|a| a.scope);
        let scope = self.scopes.push(Scope {
            parent,
            kind,
            unit,
            span,
            defs: Vec::new(),
        });
        let trail_mark = self.trail.len();
        self.active_scopes.push(ActiveScope {
            scope,
            kind,
            unit,
            trail_mark,
        });
        if kind == ScopeKind::Method {
            self.method_depth += 1;
        }
        scope
    }

    /// Pops the innermost lexical scope (preserving the root prelude scope) and
    /// unwinds its undo trail in `O(defs_in_scope)`.
    pub fn exit_scope(&mut self) {
        if self.active_scopes.len() <= 1 {
            return;
        }
        let Some(popped) = self.active_scopes.pop() else {
            return;
        };
        if popped.kind == ScopeKind::Method {
            self.method_depth = self.method_depth.saturating_sub(1);
        }
        while self.trail.len() > popped.trail_mark {
            let Some(entry) = self.trail.pop() else {
                break;
            };
            self.unwind_trail_entry(entry);
        }
    }

    fn unwind_trail_entry(&mut self, entry: TrailEntry) {
        match entry {
            TrailEntry::Value(sym) => {
                if let Some(stack) = self.val_stacks.get_mut(sym.0) {
                    let _ = stack.pop();
                    if stack.is_empty() {
                        let _ = self.visible_val_syms.remove(sym);
                    }
                }
            }
            TrailEntry::Type(sym) => {
                if let Some(stack) = self.ty_stacks.get_mut(sym.0) {
                    let _ = stack.pop();
                    if stack.is_empty() {
                        let _ = self.visible_ty_syms.remove(sym);
                    }
                }
            }
            TrailEntry::Unit(sym) => {
                if let Some(stack) = self.unit_stacks.get_mut(sym.0) {
                    let _ = stack.pop();
                }
            }
            TrailEntry::Method(sym) => {
                if let Some(stack) = self.methods_by_name.get_mut(sym.0) {
                    let _ = stack.pop();
                }
            }
        }
    }

    /// Defines a value/function/method/local symbol in the current scope.
    ///
    /// When `overloadable` is `true`, merges within the same scope and across
    /// Tiers (2)-(4) (`Unit`/`Prelude`), while inner Tier-1 block scopes shadow
    /// outer overload chains in `O(1)` (`design/04-03 §5.2`).
    pub fn define_value(
        &mut self,
        name: SymId,
        kind: DefKind,
        visibility: Visibility,
        span: Span,
        is_top: bool,
        overloadable: bool,
    ) -> Result<DefId, ResolveError> {
        let scope = self.current_scope();
        let unit = self.current_unit();
        if let Some(unit_top) = self.unit_stacks.get(name.0).and_then(|v| v.last())
            && unit_top.scope == scope
        {
            return Err(ResolveError::AmbiguousName {
                name,
                span,
                candidates: Vec::new(),
            });
        }

        let def_id = self.alloc_def(DefInfo {
            name,
            kind,
            visibility,
            unit,
            scope,
            span,
            is_top,
        });
        self.bind_existing_value(name, def_id, span, overloadable)?;
        if matches!(kind, DefKind::Method { .. }) {
            self.register_method(name, def_id);
        }
        Ok(def_id)
    }

    /// Binds an already-allocated [`DefId`] in the current value scope, merging
    /// overloadable candidates cleanly.
    pub fn bind_existing_value(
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
                if overloadable && top.overloadable && !top.ambiguous {
                    let (list_id, len) =
                        self.overloads.append_or_fork(top.list_id, top.len, def_id);
                    top.list_id = list_id;
                    top.len = len;
                    top.cached_overload = None;
                    return Ok(());
                }
                let first = self
                    .overloads
                    .list_slice(top.list_id, top.len)
                    .first()
                    .and_then(|&d| self.defs.get(d))
                    .map_or(Span::synthetic(), |info| info.span);
                return Err(ResolveError::DuplicateDef {
                    name,
                    namespace: Namespace::Value,
                    first,
                    second: span,
                });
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

    /// Registers a method [`DefId`] under `method_name` for UFCS lookup in this scope.
    pub fn register_method(&mut self, method_name: SymId, def_id: DefId) {
        let stack = self
            .methods_by_name
            .get_or_insert_with(method_name.0, Vec::new);
        let next = match stack.last().copied() {
            Some((list_id, len)) => self.overloads.append_or_fork(list_id, len, def_id),
            None => self.overloads.new_list(def_id),
        };
        stack.push(next);
        self.trail.push(TrailEntry::Method(method_name));
    }

    /// Defines a type, struct, or type parameter in the current scope.
    pub fn define_type(
        &mut self,
        name: SymId,
        kind: DefKind,
        visibility: Visibility,
        span: Span,
        is_top: bool,
    ) -> Result<DefId, ResolveError> {
        let scope = self.current_scope();
        let unit = self.current_unit();
        let def_id = self.alloc_def(DefInfo {
            name,
            kind,
            visibility,
            unit,
            scope,
            span,
            is_top,
        });
        self.bind_existing_type(name, def_id, span)?;
        Ok(def_id)
    }

    /// Binds an already-allocated type [`DefId`] in the current type scope.
    pub fn bind_existing_type(
        &mut self,
        name: SymId,
        def_id: DefId,
        span: Span,
    ) -> Result<(), ResolveError> {
        let scope = self.current_scope();
        let stack = self.ty_stacks.get_or_insert_with(name.0, Vec::new);
        if let Some(top) = stack.last()
            && top.scope == scope
        {
            let first = self
                .defs
                .get(top.def)
                .map_or(Span::synthetic(), |info| info.span);
            return Err(ResolveError::DuplicateDef {
                name,
                namespace: Namespace::Type,
                first,
                second: span,
            });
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
        Ok(())
    }

    /// Resolves `name` in the value namespace in `O(1)` amortized time for
    /// monotonic overload chains (verifying slice equality only on cross-chain
    /// deduplication matches).
    pub fn lookup_value(&mut self, name: SymId) -> Option<Resolution> {
        let entry = self.val_stacks.get_mut(name.0)?.last_mut()?;
        if entry.ambiguous {
            return None;
        }
        if entry.len == 1 {
            let first = *self.overloads.list_slice(entry.list_id, 1).first()?;
            return Some(Resolution::Single(first));
        }
        if let Some(id) = entry.cached_overload {
            return Some(Resolution::Overload(id));
        }
        let id = self.overloads.intern_prefix(name, entry.list_id, entry.len);
        entry.cached_overload = Some(id);
        Some(Resolution::Overload(id))
    }

    /// Resolves `name` in the type namespace in `O(1)` time.
    #[must_use]
    pub fn lookup_type(&self, name: SymId) -> Option<DefId> {
        let top = self.ty_stacks.get(name.0)?.last()?;
        top.ambiguous_defs.is_empty().then_some(top.def)
    }

    /// Returns `true` if `name` is bound directly inside the current innermost scope.
    #[must_use]
    pub fn is_bound_in_current_scope(&self, name: SymId) -> bool {
        let cur = self.current_scope();
        self.val_stacks
            .get(name.0)
            .and_then(|s| s.last())
            .is_some_and(|e| e.scope == cur)
    }

    /// Returns `true` if `name` is bound as a type directly inside the current innermost scope.
    #[must_use]
    pub fn is_type_bound_in_current_scope(&self, name: SymId) -> bool {
        let cur = self.current_scope();
        self.ty_stacks
            .get(name.0)
            .and_then(|s| s.last())
            .is_some_and(|e| e.scope == cur)
    }

    /// Returns `true` if `name` is bound as a unit qualifier directly inside the current scope.
    #[must_use]
    pub fn is_unit_bound_in_current_scope(&self, name: SymId) -> bool {
        let cur = self.current_scope();
        self.unit_stacks
            .get(name.0)
            .and_then(|s| s.last())
            .is_some_and(|e| e.scope == cur)
    }

    /// Allocates a [`DefInfo`] inside its owning scope.
    pub fn alloc_def(&mut self, info: DefInfo) -> DefId {
        let scope = info.scope;
        let id = self.defs.push(info);
        if let Some(s) = self.scopes.get_mut(scope) {
            s.defs.push(id);
        }
        id
    }
}
