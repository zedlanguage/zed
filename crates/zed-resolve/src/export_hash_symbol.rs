//! Per-symbol alpha-normalized export fingerprints and query-set verification
//! for `CutoffGranularity::PerSymbolQuery` (`R9-02c/scope-graph-resolver`).
//!
//! Backed by namespace-sharded `FastHashMap<String, DefFingerprint>` tables so
//! [`UnitExportFingerprints::fingerprint`] and [`UnitSymbolQueries::all_unchanged`]
//! run in strictly `O(1)` / `O(|queries|)` with zero heap allocations.

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_ds::{DiGraph, DiGraphBuilder, NodeId, tarjan_scc};
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{AstArena, Decl, DeclId, ImportKind};

use crate::export_hash::{ExportSummary, compute_export_summaries};
use crate::export_hash_local::{decl_bound_syms, is_local_decl, strip_annots};
use crate::export_hash_refs::{RefCollectEnv, collect_decl_referenced_syms};
use crate::model::Namespace;

/// Alpha-normalized BLAKE3 fingerprint for one `(symbol_name, Namespace)` export
/// slot in a compilation unit (capturing presence, absence, and full overload set).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DefFingerprint(pub Digest);

impl DefFingerprint {
    /// Canonical domain-separated sentinel denoting an absent (or `local`-only) export.
    #[must_use]
    pub fn absent() -> Self {
        let mut h = Hasher::new(Domain::Module);
        h.write_tag(0xF0);
        h.write_str("zed.export.absent.v1");
        Self(h.finish())
    }

    /// Returns `true` when this fingerprint equals [`Self::absent`].
    #[must_use]
    pub fn is_absent(self) -> bool {
        self == Self::absent()
    }
}

/// Canonical outgoing symbol dependency key queried by a downstream unit.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymbolQueryKey {
    /// Dotted canonical name of the queried upstream unit.
    pub target_unit: String,
    /// Queried exported symbol identifier name.
    pub symbol_name: String,
    /// Target symbol namespace (`Value`, `Type`, or `Unit`).
    pub namespace: Namespace,
}

/// One recorded outgoing query and its observed [`DefFingerprint`] at resolution time.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolQueryEntry {
    /// Target `(unit, symbol, namespace)` key.
    pub key: SymbolQueryKey,
    /// Observed alpha-normalized fingerprint (including [`DefFingerprint::absent`]).
    pub fingerprint: DefFingerprint,
}

/// Per-export alpha-normalized fingerprint table for a single compilation unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitExportFingerprints {
    by_ns: [FastHashMap<String, DefFingerprint>; 3],
    sorted_keys: Vec<(String, Namespace)>,
    absent: DefFingerprint,
}

impl Default for UnitExportFingerprints {
    fn default() -> Self {
        Self {
            by_ns: [
                FastHashMap::default(),
                FastHashMap::default(),
                FastHashMap::default(),
            ],
            sorted_keys: Vec::new(),
            absent: DefFingerprint::absent(),
        }
    }
}

impl UnitExportFingerprints {
    /// Computes per-export alpha-normalized fingerprints directly from a parsed unit.
    #[must_use]
    pub fn from_ast(arena: &AstArena, top_decls: &[DeclId], interner: &StringInterner) -> Self {
        let summaries = compute_closed_export_summaries(arena, top_decls, interner);
        Self::from_summaries(&summaries)
    }

    /// Builds a per-export fingerprint table from canonical [`ExportSummary`] entries.
    #[must_use]
    pub fn from_summaries(summaries: &[ExportSummary]) -> Self {
        let mut grouped: BTreeMap<(String, Namespace), Vec<(&'static str, Digest)>> =
            BTreeMap::new();
        for item in summaries {
            for &ns in summary_namespaces(item.kind) {
                grouped
                    .entry((item.name.clone(), ns))
                    .or_default()
                    .push((item.kind, item.digest));
            }
        }
        let mut out = Self::default();
        out.sorted_keys.reserve(grouped.len());
        for ((name, ns), mut parts) in grouped {
            parts.sort_unstable();
            let fp = hash_export_slot(ns, &parts);
            out.by_ns[ns_index(ns)].insert(name.clone(), fp);
            out.sorted_keys.push((name, ns));
        }
        out
    }

    /// Folds an upstream query-set salt into every exported symbol fingerprint so
    /// transitive semantic edits invalidate downstream subscribers cleanly.
    #[must_use]
    pub fn with_dependency_salt(&self, salt: Digest) -> Self {
        if self.sorted_keys.is_empty() {
            return self.clone();
        }
        let mut out = Self {
            by_ns: [
                FastHashMap::default(),
                FastHashMap::default(),
                FastHashMap::default(),
            ],
            sorted_keys: self.sorted_keys.clone(),
            absent: self.absent,
        };
        for (name, ns) in &self.sorted_keys {
            let base = self.fingerprint(name, *ns);
            let mut h = Hasher::new(Domain::Module);
            h.write_tag(0xF2);
            h.write_digest(base.0);
            h.write_digest(salt);
            out.by_ns[ns_index(*ns)].insert(name.clone(), DefFingerprint(h.finish()));
        }
        out
    }

    /// `O(1)` zero-allocation lookup of `(name, ns)` returning [`DefFingerprint::absent`]
    /// if the symbol is not publicly exported in `ns`.
    #[inline]
    #[must_use]
    pub fn fingerprint(&self, name: &str, ns: Namespace) -> DefFingerprint {
        self.by_ns[ns_index(ns)]
            .get(name)
            .copied()
            .unwrap_or(self.absent)
    }

    /// Returns the number of exported `(symbol, Namespace)` slots.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.sorted_keys.len()
    }

    /// Returns `true` when this unit exports zero public symbols.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.sorted_keys.is_empty()
    }

    /// Iterates over all `(symbol_name, Namespace, DefFingerprint)` slots in
    /// deterministic sorted order.
    pub fn iter(&self) -> impl Iterator<Item = (&str, Namespace, DefFingerprint)> {
        self.sorted_keys
            .iter()
            .map(|(name, ns)| (name.as_str(), *ns, self.fingerprint(name, *ns)))
    }

    /// Computes all `(symbol_name, Namespace)` keys added, removed, or changed
    /// between `self` and `other` via a linear `O(|self| + |other|)` two-pointer merge.
    #[must_use]
    pub fn diff_changed(&self, other: &Self) -> Vec<(String, Namespace)> {
        let (a, b) = (&self.sorted_keys, &other.sorted_keys);
        let (mut i, mut j) = (0usize, 0usize);
        let mut changed = Vec::new();
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                Ordering::Less => {
                    changed.push(a[i].clone());
                    i += 1;
                }
                Ordering::Greater => {
                    changed.push(b[j].clone());
                    j += 1;
                }
                Ordering::Equal => {
                    let (ref name, ns) = a[i];
                    if self.fingerprint(name, ns) != other.fingerprint(name, ns) {
                        changed.push(a[i].clone());
                    }
                    i += 1;
                    j += 1;
                }
            }
        }
        changed.extend(a[i..].iter().cloned());
        changed.extend(b[j..].iter().cloned());
        changed
    }
}

/// Deterministic sorted set of outgoing symbol queries recorded for one unit.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct UnitSymbolQueries {
    entries: Vec<SymbolQueryEntry>,
}

impl UnitSymbolQueries {
    /// Builds a sorted, deduplicated [`UnitSymbolQueries`] table.
    #[must_use]
    pub fn from_entries(mut entries: Vec<SymbolQueryEntry>) -> Self {
        entries.sort_by(|a, b| a.key.cmp(&b.key));
        entries.dedup_by(|a, b| a.key == b.key);
        Self { entries }
    }

    /// Borrows all recorded outgoing queries in canonical sorted order.
    #[inline]
    #[must_use]
    pub fn entries(&self) -> &[SymbolQueryEntry] {
        &self.entries
    }

    /// Number of recorded outgoing queries.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when no outgoing symbol queries were recorded.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Strictly `O(|queries|)` zero-allocation check returning `true` iff every
    /// queried `(target_unit, symbol_name, Namespace)` still produces the exact
    /// same [`DefFingerprint`] against the current upstream export tables.
    #[must_use]
    pub fn all_unchanged<'a>(
        &self,
        lookup_unit: impl Fn(&str) -> Option<&'a UnitExportFingerprints>,
    ) -> bool {
        let absent = DefFingerprint::absent();
        for entry in &self.entries {
            let cur = lookup_unit(&entry.key.target_unit).map_or(absent, |table| {
                table.fingerprint(&entry.key.symbol_name, entry.key.namespace)
            });
            if cur != entry.fingerprint {
                return false;
            }
        }
        true
    }

    /// Computes a canonical BLAKE3 digest over all recorded `(key, fingerprint)` entries.
    #[must_use]
    pub fn digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Module);
        h.write_tag(0xF3);
        h.write_u64(u64::try_from(self.entries.len()).unwrap_or(u64::MAX));
        for e in &self.entries {
            h.write_str(&e.key.target_unit);
            h.write_str(&e.key.symbol_name);
            h.write_u8(ns_index(e.key.namespace) as u8);
            h.write_digest(e.fingerprint.0);
        }
        h.finish()
    }
}

pub(crate) const fn ns_index(ns: Namespace) -> usize {
    match ns {
        Namespace::Value => 0,
        Namespace::Type => 1,
        Namespace::Unit => 2,
    }
}

fn summary_namespaces(kind: &str) -> &'static [Namespace] {
    match kind {
        "struct" => &[Namespace::Type, Namespace::Value],
        "type" | "interface" => &[Namespace::Type],
        _ => &[Namespace::Value],
    }
}

fn hash_export_slot(ns: Namespace, parts: &[(&'static str, Digest)]) -> DefFingerprint {
    let mut h = Hasher::new(Domain::Module);
    h.write_tag(0xF1);
    h.write_u8(ns_index(ns) as u8);
    h.write_u64(u64::try_from(parts.len()).unwrap_or(u64::MAX));
    for &(kind, digest) in parts {
        h.write_str(kind);
        h.write_digest(digest);
    }
    DefFingerprint(h.finish())
}

/// Per-export digests closed over same-unit references: each digest covers
/// every top-level declaration of the unit reachable from the export (including
/// methods exposed by a reachable receiver type), so editing a referenced
/// sibling type alias, struct, constant, method, or callee invalidates every
/// export that reaches it. `O((V + E) log V)`.
#[must_use]
pub fn compute_closed_export_summaries(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
) -> Vec<ExportSummary> {
    let mut summaries = compute_export_summaries(arena, top_decls, interner);
    let (node_of, names, graph) = unit_ref_graph(arena, top_decls, interner);
    let scc = tarjan_scc(&graph);
    let mut own: BTreeMap<&str, Vec<(&'static str, Digest)>> = BTreeMap::new();
    for item in &summaries {
        own.entry(item.name.as_str())
            .or_default()
            .push((item.kind, item.digest));
    }
    // Components come callee-first, so every successor digest is already known.
    let mut comp_digest: Vec<Digest> = Vec::with_capacity(scc.components.len());
    for (ci, comp) in scc.components.iter().enumerate() {
        let mut members = Vec::new();
        let mut succs = Vec::new();
        for &u in comp {
            let name = names
                .get(u.index())
                .map_or("", |&s| interner.resolve_or_empty(s));
            let parts = own.get(name).map_or(&[][..], Vec::as_slice);
            members.extend(parts.iter().map(|&(kind, digest)| (name, kind, digest)));
            let targets = graph.successors(u).iter();
            let comps = targets.filter_map(|&v| scc.component_id(v));
            succs.extend(
                comps
                    .filter(|&cv| cv != ci)
                    .filter_map(|cv| comp_digest.get(cv)),
            );
        }
        members.sort_unstable();
        succs.sort_unstable();
        succs.dedup();
        let mut h = Hasher::new(Domain::Module);
        h.write_tag(0xF4);
        for (name, kind, digest) in members {
            h.write_str(name);
            h.write_str(kind);
            h.write_digest(digest);
        }
        h.write_tag(0xF5);
        for &digest in succs {
            h.write_digest(digest);
        }
        comp_digest.push(h.finish());
    }
    for item in &mut summaries {
        let node = interner.get(&item.name).and_then(|s| node_of.get(&s));
        let comp = node.and_then(|&u| scc.component_of.get(u));
        if let Some(&closure) = comp.and_then(|&c| comp_digest.get(c as usize)) {
            let mut h = Hasher::new(Domain::Module);
            h.write_tag(0xF6);
            h.write_digest(item.digest);
            h.write_digest(closure);
            item.digest = h.finish();
        }
    }
    summaries
}

/// Reference graph over the unit's top-level bound symbols: an edge `u -> v`
/// means a declaration of `u` mentions `v` unshadowed (or `u` is a receiver
/// type exposing method `v`). `O(V + E)`.
fn unit_ref_graph(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
) -> (FastHashMap<SymId, usize>, Vec<SymId>, DiGraph) {
    let (unit_aliases, top_non_local) = collect_unit_hash_context(arena, top_decls);
    let mut node_of: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut names = Vec::new();
    for &raw in top_decls {
        for (sym, _) in decl_bound_syms(arena, strip_annots(arena, raw)) {
            node_of.entry(sym).or_insert_with(|| {
                names.push(sym);
                names.len() - 1
            });
        }
    }
    let env = RefCollectEnv {
        unit_aliases: &unit_aliases,
        top_non_local: &top_non_local,
        local_syms: &node_of,
        utf8_string_sym: interner.get("Utf8String"),
    };
    let node = |i: usize| NodeId(u32::try_from(i).unwrap_or(u32::MAX));
    let mut builder = DiGraphBuilder::with_nodes(names.len());
    let mut refs = Vec::new();
    for &raw in top_decls {
        refs.clear();
        collect_decl_referenced_syms(arena, raw, &env, &mut refs);
        for (sym, _) in decl_bound_syms(arena, strip_annots(arena, raw)) {
            let Some(&u) = node_of.get(&sym) else {
                continue;
            };
            for v in refs.iter().filter_map(|r| node_of.get(r)) {
                if *v != u {
                    builder.add_edge(node(u), node(*v));
                }
            }
        }
        // A value of the receiver type exposes its methods to every importer.
        if let Some(Decl::Method { receiver, name, .. }) = arena.decl(strip_annots(arena, raw))
            && let (Some(&r), Some(&m)) = (node_of.get(receiver), node_of.get(name))
            && r != m
        {
            builder.add_edge(node(r), node(m));
        }
    }
    (node_of, names, builder.build())
}

/// Computes a deterministic list of human-readable export deltas between two versions.
#[must_use]
pub fn diff_export_summaries(old: &[ExportSummary], new: &[ExportSummary]) -> Vec<String> {
    let old_map = group_summaries(old);
    let new_map = group_summaries(new);
    let mut diffs = Vec::new();
    for (&(name, kind), old_digests) in &old_map {
        match new_map.get(&(name, kind)) {
            None => diffs.push(format!("removed {kind} `{name}`")),
            Some(new_digests) if new_digests != old_digests => {
                diffs.push(format!("changed {kind} `{name}`"));
            }
            Some(_) => {}
        }
    }
    for &(name, kind) in new_map.keys() {
        if !old_map.contains_key(&(name, kind)) {
            diffs.push(format!("added {kind} `{name}`"));
        }
    }
    diffs
}

fn group_summaries(items: &[ExportSummary]) -> BTreeMap<(&str, &str), Vec<Digest>> {
    let mut map: BTreeMap<(&str, &str), Vec<Digest>> = BTreeMap::new();
    for item in items {
        map.entry((item.name.as_str(), item.kind))
            .or_default()
            .push(item.digest);
    }
    map
}

/// Collects top-level whole-unit import aliases (`import pkg.a [as alias]`) and
/// non-local top-level bound symbol names for unit-qualifier disambiguation.
pub(crate) fn collect_unit_hash_context(
    arena: &AstArena,
    top_decls: &[DeclId],
) -> (BTreeMap<SymId, Vec<SymId>>, FastHashSet<SymId>) {
    let mut unit_aliases = BTreeMap::new();
    let mut top_non_local = FastHashSet::default();
    for &raw_id in top_decls {
        let inner = strip_annots(arena, raw_id);
        match arena.decl(inner) {
            Some(Decl::Import {
                path,
                kind: ImportKind::Unit { alias },
                ..
            }) => {
                if let Some(qual) = alias.or_else(|| path.last().copied()) {
                    unit_aliases.insert(qual, path.clone());
                }
            }
            Some(_) if !is_local_decl(arena, inner) => {
                for (sym, _) in decl_bound_syms(arena, inner) {
                    top_non_local.insert(sym);
                }
            }
            _ => {}
        }
    }
    (unit_aliases, top_non_local)
}
