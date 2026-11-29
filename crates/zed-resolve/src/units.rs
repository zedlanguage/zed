//! Multi-unit import graph, capability grants, public/local export tables, and
//! `O(V + E)` cycle/SCC analysis built directly on `zed-ds`.

use std::collections::{BTreeMap, BTreeSet};

use zed_ds::{Arena, DiGraph, DiGraphBuilder, NodeId, SccResult, tarjan_scc, topo_sort};
use zed_hash::FastHashMap;
use zed_intern::{SpellingIndex, StringInterner, SymId, SymSet};
use zed_span::Span;

use crate::model::{DefId, ResolveError, TypoSuggestion, UnitId};

/// Result of looking up an item inside another unit's export surface.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublicLookup<T> {
    /// Item is publicly exported.
    Found(T),
    /// Item exists in the target unit, but is marked `local` (private).
    Private,
    /// No item with this name exists in the target unit.
    Missing,
}

/// Single selective import entry (`a` or `a as b`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ImportItem {
    /// Exported item name in the target unit.
    pub original: SymId,
    /// Local binding name introduced into the importing unit.
    pub local_name: SymId,
    /// Source span of the import item.
    pub span: Span,
}

/// Form of a unit import declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImportTarget {
    /// Whole-unit import (`import a.b` or `import a.b as alias`).
    Unit {
        /// Optional qualifier alias (defaults to the last segment of `path`).
        alias: Option<SymId>,
    },
    /// Selective item import (`import a.b.{x, y}` or `import a.b { x, y as z }`).
    Selective(Vec<ImportItem>),
}

/// Parsed or programmatically constructed import declaration belonging to a unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportSpec {
    /// Dotted unit path (`a.b`).
    pub path: Vec<SymId>,
    /// Whole-unit or selective target form.
    pub target: ImportTarget,
    /// Optional `@hash("...")` pin string.
    pub pin: Option<SymId>,
    /// Source span of the import declaration.
    pub span: Span,
}

impl ImportSpec {
    /// Returns the effective qualifier symbol for a whole-unit import.
    #[must_use]
    pub fn qualifier(&self) -> Option<SymId> {
        match &self.target {
            ImportTarget::Unit { alias } => (*alias).or_else(|| self.path.last().copied()),
            ImportTarget::Selective(_) => None,
        }
    }
}

/// Public export surface and private-name guard of a single compilation unit.
///
/// Strictly separates `Visibility::Public` items from `Visibility::Local` items
/// so private declarations can never leak into importing units or documentation
/// lookups.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct UnitExports {
    /// Publicly exported value, function, and method definitions by name.
    values: BTreeMap<SymId, Vec<DefId>>,
    /// Publicly exported type and struct definitions by name.
    types: BTreeMap<SymId, DefId>,
    /// Publicly exported method definitions by method name (for cross-unit UFCS).
    methods: BTreeMap<SymId, Vec<DefId>>,
    /// Exported value/function/method `DefId`s that participate in overload merging.
    overloadable_defs: BTreeSet<DefId>,
    /// Exported `DefId`s that are method declarations (UFCS-eligible).
    method_defs: BTreeSet<DefId>,
    /// Names of `local` (private) value items for accurate privacy diagnostics.
    local_values: SymSet,
    /// Names of `local` (private) type items for accurate privacy diagnostics.
    local_types: SymSet,
}

impl UnitExports {
    /// Creates an empty export table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Registers a publicly exported non-overloadable value definition.
    pub fn add_public_value(&mut self, name: SymId, def: DefId) {
        let list = self.values.entry(name).or_default();
        if let Err(pos) = list.binary_search(&def) {
            list.insert(pos, def);
        }
    }

    /// Registers a publicly exported overloadable function definition.
    pub fn add_public_func(&mut self, name: SymId, def: DefId) {
        self.add_public_value(name, def);
        self.overloadable_defs.insert(def);
    }

    /// Registers a publicly exported method definition for overload merging and UFCS lookup.
    pub fn add_public_method(&mut self, name: SymId, def: DefId) {
        self.add_public_func(name, def);
        self.method_defs.insert(def);
        let list = self.methods.entry(name).or_default();
        if let Err(pos) = list.binary_search(&def) {
            list.insert(pos, def);
        }
    }

    /// Returns `true` when `def` was exported as an overloadable function or method.
    #[must_use]
    pub fn is_exported_overloadable(&self, def: DefId) -> bool {
        self.overloadable_defs.contains(&def)
    }

    /// Returns `true` when `def` was exported as a method declaration.
    #[must_use]
    pub fn is_exported_method(&self, def: DefId) -> bool {
        self.method_defs.contains(&def)
    }

    /// Registers a publicly exported type or struct definition.
    pub fn add_public_type(&mut self, name: SymId, def: DefId) {
        self.types.insert(name, def);
    }

    /// Records a `local` value name without exposing its [`DefId`].
    pub fn add_local_value(&mut self, name: SymId) {
        let _ = self.local_values.insert(name);
    }

    /// Records a `local` type name without exposing its [`DefId`].
    pub fn add_local_type(&mut self, name: SymId) {
        let _ = self.local_types.insert(name);
    }

    /// Looks up a public value/function export, distinguishing private `local` items.
    #[must_use]
    pub fn lookup_public_value(&self, name: SymId) -> PublicLookup<&[DefId]> {
        if let Some(defs) = self.values.get(&name) {
            return PublicLookup::Found(defs.as_slice());
        }
        if self.local_values.contains(name) {
            return PublicLookup::Private;
        }
        PublicLookup::Missing
    }

    /// Looks up a public type/struct export, distinguishing private `local` items.
    #[must_use]
    pub fn lookup_public_type(&self, name: SymId) -> PublicLookup<DefId> {
        if let Some(&def) = self.types.get(&name) {
            return PublicLookup::Found(def);
        }
        if self.local_types.contains(name) {
            return PublicLookup::Private;
        }
        PublicLookup::Missing
    }

    /// Resolves a documentation/external reference strictly against public exports.
    ///
    /// Never exposes `local` items.
    #[must_use]
    pub fn lookup_public_doc(&self, name: SymId) -> Option<Vec<DefId>> {
        let mut found = Vec::new();
        if let Some(defs) = self.values.get(&name) {
            found.extend_from_slice(defs);
        }
        if let Some(&ty_def) = self.types.get(&name)
            && !found.contains(&ty_def)
        {
            found.push(ty_def);
        }
        if found.is_empty() { None } else { Some(found) }
    }

    /// Returns all publicly exported value bindings in deterministic `SymId` order.
    pub fn public_values(&self) -> impl Iterator<Item = (SymId, &[DefId])> {
        self.values.iter().map(|(&k, v)| (k, v.as_slice()))
    }

    /// Returns all publicly exported type bindings in deterministic `SymId` order.
    pub fn public_types(&self) -> impl Iterator<Item = (SymId, DefId)> + '_ {
        self.types.iter().map(|(&k, &v)| (k, v))
    }

    /// Returns publicly exported methods matching `name`.
    #[must_use]
    pub fn public_methods(&self, name: SymId) -> &[DefId] {
        self.methods.get(&name).map_or(&[], Vec::as_slice)
    }

    /// Iterates over all publicly exported `(method_name, defs)` in deterministic order.
    pub fn all_public_methods(&self) -> impl Iterator<Item = (SymId, &[DefId])> {
        self.methods.iter().map(|(&k, v)| (k, v.as_slice()))
    }

    /// Suggests near-spelling public exports using `O(L)` [`SpellingIndex`].
    #[must_use]
    pub fn suggest_public(
        &self,
        interner: &StringInterner,
        query: &str,
        max_results: usize,
    ) -> Vec<TypoSuggestion> {
        if max_results == 0 || (self.values.is_empty() && self.types.is_empty()) {
            return Vec::new();
        }
        let mut index = SpellingIndex::new();
        for &sym in self.values.keys() {
            let _ = index.insert(interner, sym);
        }
        for &sym in self.types.keys() {
            let _ = index.insert(interner, sym);
        }
        index
            .suggest_typos(interner, query, max_results)
            .into_iter()
            .map(|s| TypoSuggestion {
                name: s.sym,
                distance: s.distance,
            })
            .collect()
    }
}

/// Metadata for a single compilation unit registered in [`UnitGraph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitInfo {
    /// Compact handle of this unit.
    pub id: UnitId,
    /// Primary short unit name (last segment of `path`).
    pub name: SymId,
    /// Full dotted unit path.
    pub path: Vec<SymId>,
    /// Import declarations issued by this unit in source order.
    pub imports: Vec<ImportSpec>,
    /// Capabilities granted to this unit.
    pub granted_capabilities: SymSet,
    /// Capabilities required from any unit that imports this unit.
    pub required_capabilities: SymSet,
    /// Exported public symbols and private-name table.
    pub exports: UnitExports,
}

/// Multi-unit dependency graph supporting imports, capability grants, and
/// `O(V + E)` topological sorting and SCC analysis via `zed-ds`.
#[derive(Clone, Debug, Default)]
pub struct UnitGraph {
    units: Arena<UnitId, UnitInfo>,
    /// Lookup-only path index; never iterated in order-sensitive paths.
    by_path: FastHashMap<Vec<SymId>, UnitId>,
}

impl UnitGraph {
    /// Creates an empty unit graph.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns the number of registered units.
    #[must_use]
    pub fn len(&self) -> usize {
        self.units.len()
    }

    /// Returns `true` when no units are registered.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.units.is_empty()
    }

    /// Registers a unit with dotted `path` (or returns its existing [`UnitId`]).
    pub fn add_unit(&mut self, path: Vec<SymId>) -> UnitId {
        if let Some(&existing) = self.by_path.get(&path) {
            return existing;
        }
        let name = path.last().copied().unwrap_or(SymId(0));
        let next_raw = u32::try_from(self.units.len()).unwrap_or(u32::MAX);
        let id = UnitId(next_raw);
        let info = UnitInfo {
            id,
            name,
            path: path.clone(),
            imports: Vec::new(),
            granted_capabilities: SymSet::new(),
            required_capabilities: SymSet::new(),
            exports: UnitExports::new(),
        };
        let pushed = self.units.push(info);
        self.by_path.insert(path, pushed);
        pushed
    }

    /// Borrows unit metadata by handle.
    #[must_use]
    pub fn unit(&self, id: UnitId) -> Option<&UnitInfo> {
        self.units.get(id)
    }

    /// Mutably borrows unit metadata by handle.
    #[must_use]
    pub fn unit_mut(&mut self, id: UnitId) -> Option<&mut UnitInfo> {
        self.units.get_mut(id)
    }

    /// Looks up a registered unit by its dotted path.
    #[must_use]
    pub fn lookup_path(&self, path: &[SymId]) -> Option<UnitId> {
        self.by_path.get(path).copied()
    }

    /// Iterates over all units in deterministic ascending [`UnitId`] order.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = (UnitId, &UnitInfo)> + ExactSizeIterator {
        self.units.iter_enumerated()
    }

    /// Attaches an [`ImportSpec`] to `importer`.
    pub fn add_import(&mut self, importer: UnitId, spec: ImportSpec) {
        if let Some(info) = self.units.get_mut(importer) {
            info.imports.push(spec);
        }
    }

    /// Grants `capability` to `unit`.
    pub fn grant_capability(&mut self, unit: UnitId, capability: SymId) {
        if let Some(info) = self.units.get_mut(unit) {
            let _ = info.granted_capabilities.insert(capability);
        }
    }

    /// Declares that importing `unit` requires `capability`.
    pub fn require_capability(&mut self, unit: UnitId, capability: SymId) {
        if let Some(info) = self.units.get_mut(unit) {
            let _ = info.required_capabilities.insert(capability);
        }
    }

    /// Validates that every importer holds every capability required by its imported units.
    #[must_use]
    pub fn check_capabilities(&self) -> Vec<ResolveError> {
        let mut errors = Vec::new();
        for (importer_id, importer) in self.units.iter_enumerated() {
            for spec in &importer.imports {
                let Some(target_id) = self.lookup_path(&spec.path) else {
                    continue;
                };
                let Some(target) = self.units.get(target_id) else {
                    continue;
                };
                for cap in target.required_capabilities.iter() {
                    if !importer.granted_capabilities.contains(cap) {
                        errors.push(ResolveError::MissingCapability {
                            capability: cap,
                            unit: importer_id,
                            span: spec.span,
                        });
                    }
                }
            }
        }
        errors
    }

    /// Builds a flat CSR [`DiGraph`] with edges `dependency -> importer` in `O(V + E)`.
    ///
    /// Also returns [`ResolveError::UnknownUnit`] diagnostics for missing import paths.
    #[must_use]
    pub fn build_digraph(&self) -> (DiGraph, Vec<ResolveError>) {
        let mut builder = DiGraphBuilder::with_nodes(self.units.len());
        let mut errors = Vec::new();
        for (importer_id, info) in self.units.iter_enumerated() {
            for spec in &info.imports {
                if let Some(dep_id) = self.lookup_path(&spec.path) {
                    builder.add_edge(NodeId(dep_id.0), NodeId(importer_id.0));
                } else {
                    errors.push(ResolveError::UnknownUnit {
                        path: spec.path.clone(),
                        span: spec.span,
                    });
                }
            }
        }
        (builder.build(), errors)
    }

    /// Computes a deterministic dependency-first topological compilation order.
    ///
    /// Returns `Err` containing unknown-unit errors, capability errors, or an
    /// exact elementary [`ResolveError::UnitImportCycle`] witness from `zed_ds::topo_sort`.
    pub fn topo_order(&self) -> Result<Vec<UnitId>, Vec<ResolveError>> {
        let (graph, mut errors) = self.build_digraph();
        errors.extend(self.check_capabilities());
        match topo_sort(&graph) {
            Ok(order) => {
                if errors.is_empty() {
                    Ok(order.into_iter().map(|n| UnitId(n.0)).collect())
                } else {
                    errors.sort_by_key(ResolveError::sort_key);
                    Err(errors)
                }
            }
            Err(cycle_nodes) => {
                // Reverse dependency->importer edges back to importer->dependency order.
                let mut cycle: Vec<UnitId> = cycle_nodes.into_iter().map(|n| UnitId(n.0)).collect();
                cycle.reverse();
                let names = cycle
                    .iter()
                    .map(|&uid| self.units.get(uid).map_or(SymId(0), |u| u.name))
                    .collect();
                errors.push(ResolveError::UnitImportCycle { cycle, names });
                errors.sort_by_key(ResolveError::sort_key);
                Err(errors)
            }
        }
    }

    /// Computes strongly connected components of the unit dependency graph in `O(V + E)`.
    #[must_use]
    pub fn strongly_connected(&self) -> SccResult {
        let (graph, _) = self.build_digraph();
        tarjan_scc(&graph)
    }
}
