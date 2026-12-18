//! Lightweight immutable Scope Graph query view persisted on [`crate::ResolvedUnit`]
//! (`R9-02c/scope-graph-resolver`, `design/02-02 §2.5`).
//!
//! Encodes `P`/`I`/`W`/`D` scope-graph edges (`D < P < I < W`): `O(log S)` offset lookup,
//! `O(depth + |visible|)` visibility walk, and `O(depth + log R)` rename-capture checks.

#![forbid(unsafe_code)]

use zed_ds::Arena;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;

use crate::model::{
    DefId, DefInfo, DefKind, Namespace, Resolution, Scope, ScopeId, ScopeKind, UnitId,
};
use crate::scope_graph_foreign::ForeignScopeNode;

/// Normative Scope Graph edge label (`design/02-02 §2.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScopeEdgeKind {
    /// Direct declaration inside the current scope (`D`, highest specificity).
    Decl,
    /// Lexical parent scope transition (`P`).
    Parent,
    /// Explicit unit or selective import edge (`I`).
    Import,
    /// Wildcard or standard prelude import edge (`W`, lowest specificity).
    Wildcard,
}

impl ScopeEdgeKind {
    /// Canonical specificity rank implementing strict total order `D < P < I < W`.
    #[inline]
    #[must_use]
    pub const fn specificity_rank(self) -> u8 {
        match self {
            Self::Decl => 0,
            Self::Parent => 1,
            Self::Import => 2,
            Self::Wildcard => 3,
        }
    }
}

/// One definition visible from a queried lexical scope along a well-formed path
/// `P* (I | W)? D`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VisibleDef {
    /// Target definition handle.
    pub def_id: DefId,
    /// Surface identifier symbol bound in the visible scope.
    pub name: SymId,
    /// Namespace in which this binding is visible.
    pub namespace: Namespace,
    /// Scope introducing this binding (or import/wildcard tier).
    pub scope: ScopeId,
    /// Edge label classifying how the binding enters `scope` (`D`, `I`, or `W`).
    pub edge: ScopeEdgeKind,
    /// Number of `P` parent transitions from the query scope (`0` = current scope).
    pub depth_distance: u32,
}

/// Category of capture or collision hazard detected by [`ScopeGraphView::would_capture_rename`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CaptureConflictKind {
    /// `new_name` is already declared in the same scope (or on the same `struct`).
    SameScopeCollision,
    /// An inner scope binds `new_name`, shadowing a reference to `target_def` after rename.
    ShadowedByInner,
    /// Renaming `target_def` to `new_name` captures an existing reference resolving outside its scope.
    CapturesOuterRef,
    /// Target is a read-only external `@foreign` ABI scope node and cannot be renamed.
    ReadOnlyForeignSymbol,
}

impl CaptureConflictKind {
    /// Human-readable short description for structured diagnostics.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SameScopeCollision => "same-scope collision",
            Self::ShadowedByInner => "inner-scope shadowing capture",
            Self::CapturesOuterRef => "outer-reference capture",
            Self::ReadOnlyForeignSymbol => "read-only external @foreign symbol",
        }
    }
}

/// Zero-allocation conflict witness returned by [`ScopeGraphView::would_capture_rename`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RenameCaptureConflict {
    /// Specific capture or collision hazard kind.
    pub kind: CaptureConflictKind,
    /// Scope where the collision or capture occurs.
    pub conflict_scope: ScopeId,
    /// Existing colliding/shadowing/captured definition, if available.
    pub conflict_def: Option<DefId>,
    /// Source span of the conflicting definition or captured reference.
    pub conflict_span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ScopeImportEdge {
    pub(crate) scope: ScopeId,
    pub(crate) edge: ScopeEdgeKind,
    pub(crate) namespace: Namespace,
    pub(crate) name: SymId,
    pub(crate) def_id: DefId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ScopeUnitAliasEdge {
    pub(crate) scope: ScopeId,
    pub(crate) alias: SymId,
    pub(crate) unit: UnitId,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ScopeGraphLog {
    pub(crate) import_edges: Vec<ScopeImportEdge>,
    pub(crate) unit_alias_edges: Vec<ScopeUnitAliasEdge>,
}

impl ScopeGraphLog {
    pub(crate) fn record_import(
        &mut self,
        scope: ScopeId,
        edge: ScopeEdgeKind,
        namespace: Namespace,
        name: SymId,
        def_id: DefId,
    ) {
        self.import_edges.push(ScopeImportEdge {
            scope,
            edge,
            namespace,
            name,
            def_id,
        });
    }

    pub(crate) fn record_wildcard(
        &mut self,
        scope: ScopeId,
        namespace: Namespace,
        name: SymId,
        def_id: DefId,
    ) {
        self.record_import(scope, ScopeEdgeKind::Wildcard, namespace, name, def_id);
    }

    pub(crate) fn record_unit_alias(&mut self, scope: ScopeId, alias: SymId, unit: UnitId) {
        self.unit_alias_edges
            .push(ScopeUnitAliasEdge { scope, alias, unit });
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ScopeRefRecord {
    pub(crate) scope: ScopeId,
    pub(crate) name: SymId,
    pub(crate) namespace: Namespace,
    pub(crate) byte_offset: u32,
    pub(crate) resolution: Resolution,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ScopeBindingSlot {
    pub(crate) edge: ScopeEdgeKind,
    pub(crate) defs_start: u32,
    pub(crate) defs_len: u32,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct ScopeDeclEdge {
    pub(crate) name: SymId,
    pub(crate) namespace: Namespace,
    pub(crate) edge: ScopeEdgeKind,
    pub(crate) def_id: DefId,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct SymRefEntry {
    pub(crate) ref_tin: u32,
    pub(crate) ref_byte: u32,
    pub(crate) target_tin: u32,
}

pub(crate) type SymBindingEntry = (u32, ScopeId, DefId);

/// Immutable lightweight Scope Graph persisted on [`crate::ResolvedUnit`].
#[derive(Clone, Debug, Default)]
pub struct ScopeGraph {
    pub(crate) root_scope: ScopeId,
    pub(crate) parents: Vec<Option<ScopeId>>,
    pub(crate) depths: Vec<u32>,
    pub(crate) tin: Vec<u32>,
    pub(crate) tout: Vec<u32>,
    pub(crate) span_segments: Vec<(u64, ScopeId)>,
    pub(crate) scope_bindings: FastHashMap<(ScopeId, Namespace, SymId), ScopeBindingSlot>,
    pub(crate) binding_defs: Vec<DefId>,
    pub(crate) scope_edge_offsets: Vec<u32>,
    pub(crate) scope_edges: Vec<ScopeDeclEdge>,
    pub(crate) unit_alias_offsets: Vec<u32>,
    pub(crate) unit_aliases: Vec<(SymId, UnitId)>,
    pub(crate) struct_fields: FastHashMap<(DefId, SymId), (DefId, Span)>,
    pub(crate) bindings_by_sym: FastHashMap<(Namespace, SymId), Vec<SymBindingEntry>>,
    pub(crate) refs_by_def: FastHashMap<DefId, Vec<u32>>,
    pub(crate) refs_by_sym: FastHashMap<(Namespace, SymId), Vec<SymRefEntry>>,
    pub(crate) foreign_nodes: Vec<ForeignScopeNode>,
    pub(crate) foreign_by_def: FastHashMap<DefId, u32>,
    pub(crate) foreign_symbol_order: Vec<u32>,
}

/// Borrowed read-only query view over a [`crate::ResolvedUnit`]'s immutable [`ScopeGraph`].
#[derive(Clone, Copy, Debug)]
pub struct ScopeGraphView<'a> {
    pub(crate) graph: &'a ScopeGraph,
    pub(crate) defs: &'a Arena<DefId, DefInfo>,
    pub(crate) scopes: &'a Arena<ScopeId, Scope>,
}

impl ScopeGraph {
    /// Creates a borrowed [`ScopeGraphView`] paired with `defs` and `scopes`.
    #[inline]
    #[must_use]
    pub const fn view<'a>(
        &'a self,
        defs: &'a Arena<DefId, DefInfo>,
        scopes: &'a Arena<ScopeId, Scope>,
    ) -> ScopeGraphView<'a> {
        ScopeGraphView {
            graph: self,
            defs,
            scopes,
        }
    }

    /// Attaches read-only external `@foreign` scope nodes indexed by [`DefId`]
    /// and sorted `(library, symbol)` order for `O(log F)` zero-allocation lookup.
    pub(crate) fn attach_foreign_nodes(&mut self, nodes: Vec<ForeignScopeNode>) {
        self.foreign_by_def.clear();
        self.foreign_symbol_order.clear();
        self.foreign_by_def.reserve(nodes.len());
        self.foreign_symbol_order.reserve(nodes.len());
        for (idx, node) in nodes.iter().enumerate() {
            if let Ok(slot) = u32::try_from(idx) {
                self.foreign_by_def.insert(node.def_id, slot);
                self.foreign_symbol_order.push(slot);
            }
        }
        self.foreign_nodes = nodes;
        let foreign_nodes = &self.foreign_nodes;
        self.foreign_symbol_order.sort_by(|&a, &b| {
            let na = &foreign_nodes[a as usize].sig;
            let nb = &foreign_nodes[b as usize].sig;
            (na.library.as_str(), na.symbol.as_str(), a).cmp(&(
                nb.library.as_str(),
                nb.symbol.as_str(),
                b,
            ))
        });
    }
}

impl<'a> ScopeGraphView<'a> {
    /// Returns the unit's root lexical [`ScopeId`].
    #[inline]
    #[must_use]
    pub const fn root_scope(&self) -> ScopeId {
        self.graph.root_scope
    }

    /// Returns total number of scopes in the arena.
    #[inline]
    #[must_use]
    pub fn scope_count(&self) -> usize {
        self.graph.parents.len()
    }

    /// Returns the read-only external `@foreign` scope node for `def_id`, if any.
    #[must_use]
    pub fn foreign_node(&self, def_id: DefId) -> Option<&'a ForeignScopeNode> {
        let &slot = self.graph.foreign_by_def.get(&def_id)?;
        self.graph.foreign_nodes.get(slot as usize)
    }

    /// Returns `true` iff `def_id` is a read-only external `@foreign` scope node.
    #[must_use]
    pub fn is_read_only_foreign(&self, def_id: DefId) -> bool {
        self.foreign_node(def_id).is_some_and(|n| n.sig.read_only)
    }

    /// Returns all read-only external `@foreign` scope nodes in declaration order.
    #[must_use]
    pub fn foreign_nodes(&self) -> &'a [ForeignScopeNode] {
        &self.graph.foreign_nodes
    }

    /// Looks up a `@foreign` scope node by `(library, symbol)` in `O(log F)` zero-alloc time.
    #[must_use]
    pub fn foreign_node_by_symbol(
        &self,
        library: &str,
        symbol: &str,
    ) -> Option<&'a ForeignScopeNode> {
        let order = &self.graph.foreign_symbol_order;
        let nodes = &self.graph.foreign_nodes;
        let pos = order.partition_point(|&slot| {
            let sig = &nodes[slot as usize].sig;
            (sig.library.as_str(), sig.symbol.as_str()) < (library, symbol)
        });
        let &slot = order.get(pos)?;
        let node = nodes.get(slot as usize)?;
        (node.sig.library == library && node.sig.symbol == symbol).then_some(node)
    }

    /// Returns the lexical parent (`P` edge) of `scope`, if any.
    #[inline]
    #[must_use]
    pub fn parent(&self, scope: ScopeId) -> Option<ScopeId> {
        self.graph.parents.get(scope.index()).copied().flatten()
    }

    /// Returns the lexical nesting depth of `scope` (`0` for root prelude).
    #[inline]
    #[must_use]
    pub fn depth(&self, scope: ScopeId) -> u32 {
        self.graph.depths.get(scope.index()).copied().unwrap_or(0)
    }

    /// Returns the source [`Span`] covering `scope`.
    #[inline]
    #[must_use]
    pub fn scope_span(&self, scope: ScopeId) -> Span {
        self.scopes
            .get(scope)
            .map_or_else(Span::synthetic, |s| s.span)
    }

    /// Returns the [`ScopeKind`] of `scope`.
    #[inline]
    #[must_use]
    pub fn scope_kind(&self, scope: ScopeId) -> Option<ScopeKind> {
        self.scopes.get(scope).map(|s| s.kind)
    }

    /// Locates the innermost lexical [`ScopeId`] covering `byte_offset` in
    /// strictly `O(log S)` worst-case time with zero heap allocations.
    #[inline]
    #[must_use]
    pub fn scope_at_offset(&self, byte_offset: u32) -> ScopeId {
        let segs = &self.graph.span_segments;
        if segs.is_empty() {
            return self.graph.root_scope;
        }
        let off = u64::from(byte_offset);
        let pos = segs.partition_point(|&(start, _)| start <= off);
        pos.checked_sub(1)
            .map_or(self.graph.root_scope, |i| segs[i].1)
    }

    /// `O(depth)` zero-allocation lookup of `name` in `ns` starting from `scope_id`
    /// along well-formed paths `P* (I | W)? D` respecting `D < P < I < W`.
    #[must_use]
    pub fn lookup_in_scope(
        &self,
        scope_id: ScopeId,
        ns: Namespace,
        name: SymId,
    ) -> Option<VisibleDef> {
        let mut cur = Some(scope_id);
        let mut dist = 0u32;
        while let Some(sid) = cur {
            if let Some(slot) = self.graph.scope_bindings.get(&(sid, ns, name))
                && let Some(&def_id) = self.slot_defs(*slot).first()
            {
                return Some(VisibleDef {
                    def_id,
                    name,
                    namespace: ns,
                    scope: sid,
                    edge: slot.edge,
                    depth_distance: dist,
                });
            }
            cur = self.parent(sid);
            dist = dist.saturating_add(1);
        }
        None
    }

    /// Collects all visible definitions in namespace `ns` reachable from `scope_id`
    /// in strict specificity order (`D < P < I < W`, `O(depth + |visible|)`).
    #[must_use]
    pub fn visible_defs_in_scope(&self, scope_id: ScopeId, ns: Namespace) -> Vec<VisibleDef> {
        let mut out = Vec::new();
        let mut shadowed: FastHashSet<SymId> = FastHashSet::default();
        let mut seen_defs: FastHashSet<DefId> = FastHashSet::default();
        let mut tier_shadow: Vec<SymId> = Vec::new();
        let mut cur = Some(scope_id);
        let mut dist = 0u32;

        while let Some(sid) = cur {
            let s_idx = sid.index();
            let Some(&start) = self.graph.scope_edge_offsets.get(s_idx) else {
                break;
            };
            let end = self
                .graph
                .scope_edge_offsets
                .get(s_idx + 1)
                .copied()
                .unwrap_or(start);
            let is_tier1 = !matches!(
                self.scope_kind(sid),
                Some(ScopeKind::Unit | ScopeKind::Prelude)
            );
            tier_shadow.clear();
            let mut prev_rank: Option<u8> = None;
            for e in &self.graph.scope_edges[start as usize..end as usize] {
                let rank = e.edge.specificity_rank();
                if prev_rank.is_some_and(|r| r != rank) {
                    shadowed.extend(tier_shadow.drain(..));
                }
                prev_rank = Some(rank);
                if e.namespace != ns || shadowed.contains(&e.name) {
                    continue;
                }
                if seen_defs.insert(e.def_id) {
                    out.push(VisibleDef {
                        def_id: e.def_id,
                        name: e.name,
                        namespace: ns,
                        scope: sid,
                        edge: e.edge,
                        depth_distance: dist,
                    });
                }
                let overloadable = self
                    .defs
                    .get(e.def_id)
                    .is_some_and(|info| info.kind.is_overloadable());
                if is_tier1 || !overloadable {
                    tier_shadow.push(e.name);
                }
            }
            shadowed.extend(tier_shadow.drain(..));
            cur = self.parent(sid);
            dist = dist.saturating_add(1);
        }
        out
    }

    /// Collects visible unit qualifier aliases (`import a.b [as alias]`) reachable
    /// from `scope_id` in `O(depth + |aliases|)`.
    #[must_use]
    pub fn unit_aliases_in_scope(&self, scope_id: ScopeId) -> Vec<(SymId, UnitId)> {
        let mut out = Vec::new();
        let mut seen = FastHashSet::default();
        let mut cur = Some(scope_id);
        while let Some(sid) = cur {
            let s_idx = sid.index();
            if let (Some(&s), Some(&e)) = (
                self.graph.unit_alias_offsets.get(s_idx),
                self.graph.unit_alias_offsets.get(s_idx + 1),
            ) {
                for &(alias, unit) in &self.graph.unit_aliases[s as usize..e as usize] {
                    if seen.insert(alias) {
                        out.push((alias, unit));
                    }
                }
            }
            cur = self.parent(sid);
        }
        out
    }

    pub(crate) fn slot_defs(&self, slot: ScopeBindingSlot) -> &'a [DefId] {
        let s = slot.defs_start as usize;
        let e = s.saturating_add(slot.defs_len as usize);
        self.graph.binding_defs.get(s..e).unwrap_or(&[])
    }
}

pub(crate) const fn def_namespace(kind: DefKind) -> Namespace {
    match kind {
        DefKind::Struct | DefKind::Type | DefKind::TypeParam => Namespace::Type,
        DefKind::Prelude { is_func: false } => Namespace::Type,
        DefKind::Value
        | DefKind::Func
        | DefKind::Method { .. }
        | DefKind::Param
        | DefKind::Local
        | DefKind::Field { .. }
        | DefKind::Import { .. }
        | DefKind::Prelude { is_func: true } => Namespace::Value,
    }
}
