//! On-demand lineage maps recording forward/reverse derivation chains,
//! exact [`FactAddr`] causal edges, opaque `::origin` metadata,
//! and `#atom` failure forensics.

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::keypath::{FactAddr, KeyPath, Origin};

/// Single recorded provenance entry inside a [`LineageMap`].
#[derive(Clone, Debug)]
pub struct LineageEntry {
    /// Target keypath produced by the operation.
    pub target: KeyPath,
    /// Upstream source keypaths that contributed to `target` (empty for roots,
    /// singleton for 1:1 `map`/`reindex`/`discard`, multi-element for `fold` fan-in).
    pub sources: Vec<KeyPath>,
    /// Opaque diagnostic `::origin` metadata attached to this entry.
    pub origin: Origin,
    /// If the produced entry was a `#atom` failure value, its interned atom symbol.
    pub failure_atom: Option<SymId>,
}

/// Deterministic on-demand lineage map over evaluated [`FactAddr`] entries.
///
/// Entries, exact causal edges (`source_addrs`), and failures are keyed by full
/// [`FactAddr`] (`(KeyPath, Digest)`) so independent producers sharing a keypath
/// never collide, overwrite failure evidence, or leak causal dependencies
/// across [`Self::trace_back_addr`].
#[derive(Clone, Debug, Default)]
pub struct LineageMap {
    entries: BTreeMap<(KeyPath, Digest), LineageEntry>,
    source_addrs: FastHashMap<(KeyPath, Digest), Vec<FactAddr>>,
    by_keypath: FastHashMap<KeyPath, BTreeSet<Digest>>,
    latest_by_keypath: FastHashMap<KeyPath, Digest>,
    reverse: FastHashMap<KeyPath, FastHashSet<FactAddr>>,
    reverse_addr: FastHashMap<FactAddr, FastHashSet<FactAddr>>,
    failures: BTreeMap<(KeyPath, Digest), SymId>,
}

impl LineageMap {
    /// Creates an empty lineage map.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns the number of recorded [`FactAddr`] lineage entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when no lineage entries were recorded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Inserts or updates a provenance entry keyed by its [`FactAddr`] using
    /// bare source keypaths (for callers without explicit upstream [`FactAddr`]s).
    pub fn record(&mut self, entry: LineageEntry) {
        self.record_impl(entry, Vec::new());
    }

    /// Inserts or updates a provenance entry with exact upstream [`FactAddr`]
    /// causal edges so [`Self::trace_back_addr`] never leaks across independent
    /// producers sharing a keypath.
    pub fn record_with_addrs(&mut self, mut entry: LineageEntry, source_addrs: Vec<FactAddr>) {
        if entry.sources.is_empty() && !source_addrs.is_empty() {
            entry.sources = source_addrs
                .iter()
                .map(|a| a.dynamic_keypath.clone())
                .collect();
        }
        self.record_impl(entry, source_addrs);
    }

    fn record_impl(&mut self, mut entry: LineageEntry, mut exact_sources: Vec<FactAddr>) {
        let addr = entry.origin.fact_addr().clone();
        let map_key = (addr.dynamic_keypath.clone(), addr.static_node_addr);
        self.inherit_self_edges(&map_key, &addr, &mut entry, &mut exact_sources);
        self.remove_old_reverse_edges(&map_key, &addr);
        if let Some(atom) = entry.failure_atom {
            self.failures.insert(map_key.clone(), atom);
        } else {
            self.failures.remove(&map_key);
        }
        for src in &entry.sources {
            self.reverse
                .entry(src.clone())
                .or_default()
                .insert(addr.clone());
        }
        if !exact_sources.is_empty() {
            for src_addr in &exact_sources {
                self.reverse_addr
                    .entry(src_addr.clone())
                    .or_default()
                    .insert(addr.clone());
            }
            self.source_addrs.insert(map_key.clone(), exact_sources);
        } else {
            self.source_addrs.remove(&map_key);
        }
        self.by_keypath
            .entry(entry.target.clone())
            .or_default()
            .insert(addr.static_node_addr);
        self.latest_by_keypath
            .insert(entry.target.clone(), addr.static_node_addr);
        self.entries.insert(map_key, entry);
    }

    fn inherit_self_edges(
        &self,
        map_key: &(KeyPath, Digest),
        addr: &FactAddr,
        entry: &mut LineageEntry,
        exact_sources: &mut Vec<FactAddr>,
    ) {
        if entry.sources.contains(&entry.target)
            && let Some(prev) = self.entries.get(map_key)
        {
            let inherited = prev.sources.clone();
            entry.sources.retain(|s| s != &entry.target);
            let mut seen: FastHashSet<KeyPath> = entry.sources.iter().cloned().collect();
            for prev_src in inherited {
                if prev_src != entry.target && seen.insert(prev_src.clone()) {
                    entry.sources.push(prev_src);
                }
            }
        }
        if exact_sources.contains(addr)
            && let Some(prev_addrs) = self.source_addrs.get(map_key)
        {
            let inherited = prev_addrs.clone();
            exact_sources.retain(|s| s != addr);
            let mut seen: FastHashSet<FactAddr> = exact_sources.iter().cloned().collect();
            for prev_src in inherited {
                if &prev_src != addr && seen.insert(prev_src.clone()) {
                    exact_sources.push(prev_src);
                }
            }
        }
    }

    fn remove_old_reverse_edges(&mut self, map_key: &(KeyPath, Digest), addr: &FactAddr) {
        if let Some(old) = self.entries.get(map_key) {
            for old_src in &old.sources {
                if let Some(set) = self.reverse.get_mut(old_src) {
                    set.remove(addr);
                }
            }
        }
        if let Some(old_addrs) = self.source_addrs.get(map_key) {
            for old_addr in old_addrs {
                if let Some(set) = self.reverse_addr.get_mut(old_addr) {
                    set.remove(addr);
                }
            }
        }
    }

    /// Looks up the [`LineageEntry`] recorded at exact [`FactAddr`] `addr`.
    #[must_use]
    pub fn get_addr(&self, addr: &FactAddr) -> Option<&LineageEntry> {
        self.entries
            .get(&(addr.dynamic_keypath.clone(), addr.static_node_addr))
    }

    /// Returns the exact upstream [`FactAddr`]s recorded for `addr`, if any.
    #[must_use]
    pub fn source_addrs_of(&self, addr: &FactAddr) -> &[FactAddr] {
        self.source_addrs
            .get(&(addr.dynamic_keypath.clone(), addr.static_node_addr))
            .map_or(&[], Vec::as_slice)
    }

    /// Returns all [`LineageEntry`] records recorded at `target` in canonical digest order.
    #[must_use]
    pub fn entries_at(&self, target: &KeyPath) -> Vec<&LineageEntry> {
        let Some(digests) = self.by_keypath.get(target) else {
            return Vec::new();
        };
        digests
            .iter()
            .filter_map(|d| self.entries.get(&(target.clone(), *d)))
            .collect()
    }

    /// Looks up the outermost/latest [`LineageEntry`] recorded at `target`.
    #[must_use]
    pub fn get(&self, target: &KeyPath) -> Option<&LineageEntry> {
        let digest = self.latest_by_keypath.get(target)?;
        self.entries.get(&(target.clone(), *digest))
    }

    /// Looks up the opaque [`Origin`] (`::origin`) recorded at `target`.
    #[must_use]
    pub fn origin_of(&self, target: &KeyPath) -> Option<&Origin> {
        self.get(target).map(|e| &e.origin)
    }

    /// Looks up the [`FactAddr`] recorded at `target`.
    #[must_use]
    pub fn fact_addr_of(&self, target: &KeyPath) -> Option<&FactAddr> {
        self.get(target).map(|e| e.origin.fact_addr())
    }

    /// Returns all downstream target [`FactAddr`]s derived from exact `source`
    /// [`FactAddr`] in canonical order.
    #[must_use]
    pub fn downstream_of_addr(&self, source: &FactAddr) -> Vec<FactAddr> {
        let Some(set) = self.reverse_addr.get(source) else {
            return Vec::new();
        };
        let mut ordered: Vec<FactAddr> = set.iter().cloned().collect();
        ordered.sort_unstable();
        ordered
    }

    /// Returns all downstream target [`FactAddr`]s derived from `source` in canonical order.
    #[must_use]
    pub fn downstream_addrs_of(&self, source: &KeyPath) -> Vec<FactAddr> {
        let Some(set) = self.reverse.get(source) else {
            return Vec::new();
        };
        let mut ordered: Vec<FactAddr> = set.iter().cloned().collect();
        ordered.sort_unstable();
        ordered
    }

    /// Returns all downstream target keypaths derived from `source` in canonical sorted order.
    #[must_use]
    pub fn downstream_of(&self, source: &KeyPath) -> Vec<KeyPath> {
        let Some(set) = self.reverse.get(source) else {
            return Vec::new();
        };
        let mut ordered: BTreeSet<KeyPath> = BTreeSet::new();
        for addr in set {
            ordered.insert(addr.dynamic_keypath.clone());
        }
        ordered.into_iter().collect()
    }

    /// Iteratively traces an exact [`FactAddr`] backward through recorded lineage
    /// edges to its root source keypaths using 3-color DFS (zero recursion).
    #[must_use]
    pub fn trace_back_addr(&self, addr: &FactAddr) -> Vec<KeyPath> {
        if self.get_addr(addr).is_none() {
            return Vec::new();
        }
        self.trace_back_seeds(vec![addr.clone()])
    }

    /// Iteratively traces `target` backward through recorded lineage edges to
    /// its root source keypaths using 3-color DFS (handles multi-hop chains,
    /// diamond DAGs, `fold` fan-in, and bijective swap `reindex` cycles).
    #[must_use]
    pub fn trace_back(&self, target: &KeyPath) -> Vec<KeyPath> {
        let Some(&digest) = self.latest_by_keypath.get(target) else {
            return Vec::new();
        };
        self.trace_back_seeds(vec![FactAddr::new(digest, target.clone())])
    }

    fn trace_back_seeds(&self, seeds: Vec<FactAddr>) -> Vec<KeyPath> {
        let mut roots = BTreeSet::new();
        let mut cycle_boundaries = BTreeSet::new();
        let mut color: FastHashMap<FactAddr, u8> = FastHashMap::default();
        let mut stack: Vec<(FactAddr, usize)> = Vec::with_capacity(seeds.len());
        for seed in seeds {
            if color.insert(seed.clone(), 1).is_none() {
                stack.push((seed, 0));
            }
        }
        while let Some((cur, idx)) = stack.pop() {
            let exact = self.source_addrs_of(&cur);
            if !exact.is_empty() {
                if idx >= exact.len() {
                    color.insert(cur, 2);
                    continue;
                }
                let next = exact[idx].clone();
                stack.push((cur.clone(), idx + 1));
                self.step_trace_exact(
                    &cur,
                    next,
                    &mut color,
                    &mut stack,
                    &mut roots,
                    &mut cycle_boundaries,
                );
                continue;
            }
            let sources = self
                .get_addr(&cur)
                .map_or(&[][..], |e| e.sources.as_slice());
            if sources.is_empty() {
                roots.insert(cur.dynamic_keypath.clone());
                color.insert(cur, 2);
                continue;
            }
            if idx >= sources.len() {
                color.insert(cur, 2);
                continue;
            }
            let src_kp = &sources[idx];
            stack.push((cur.clone(), idx + 1));
            self.step_trace_source(
                &cur,
                src_kp,
                &mut color,
                &mut stack,
                &mut roots,
                &mut cycle_boundaries,
            );
        }
        if !roots.is_empty() {
            roots.into_iter().collect()
        } else {
            cycle_boundaries.into_iter().collect()
        }
    }

    fn step_trace_exact(
        &self,
        cur: &FactAddr,
        next: FactAddr,
        color: &mut FastHashMap<FactAddr, u8>,
        stack: &mut Vec<(FactAddr, usize)>,
        roots: &mut BTreeSet<KeyPath>,
        cycle_boundaries: &mut BTreeSet<KeyPath>,
    ) {
        if self.get_addr(&next).is_none() {
            roots.insert(next.dynamic_keypath);
            return;
        }
        match color.get(&next).copied().unwrap_or(0) {
            0 => {
                color.insert(next.clone(), 1);
                stack.push((next, 0));
            }
            1 => {
                cycle_boundaries.insert(cur.dynamic_keypath.clone());
            }
            _ => {}
        }
    }

    fn step_trace_source(
        &self,
        cur: &FactAddr,
        src_kp: &KeyPath,
        color: &mut FastHashMap<FactAddr, u8>,
        stack: &mut Vec<(FactAddr, usize)>,
        roots: &mut BTreeSet<KeyPath>,
        cycle_boundaries: &mut BTreeSet<KeyPath>,
    ) {
        let Some(digests) = self.by_keypath.get(src_kp) else {
            roots.insert(src_kp.clone());
            return;
        };
        let has_other_stage = digests.iter().any(|&d| d != cur.static_node_addr);
        let mut matched_any = false;
        for &d in digests {
            if has_other_stage && d == cur.static_node_addr {
                continue;
            }
            if d == cur.static_node_addr && src_kp == &cur.dynamic_keypath {
                continue;
            }
            matched_any = true;
            let next = FactAddr::new(d, src_kp.clone());
            match color.get(&next).copied().unwrap_or(0) {
                0 => {
                    color.insert(next.clone(), 1);
                    stack.push((next, 0));
                }
                1 => {
                    cycle_boundaries.insert(cur.dynamic_keypath.clone());
                }
                _ => {}
            }
        }
        if !matched_any {
            roots.insert(src_kp.clone());
        }
    }

    /// Returns all recorded `(fact_addr, atom_name)` failure forensic entries in
    /// canonical ascending `(keypath, node_addr)` order.
    #[must_use]
    pub fn failures_by_addr(&self) -> Vec<(FactAddr, SymId)> {
        self.failures
            .iter()
            .map(|((kp, d), &atom)| (FactAddr::new(*d, kp.clone()), atom))
            .collect()
    }

    /// Returns deduplicated `(keypath, atom_name)` failure forensic entries in
    /// canonical ascending order (use [`Self::failures_by_addr`] to inspect
    /// per-stage/per-family [`FactAddr`] records).
    #[must_use]
    pub fn failures(&self) -> Vec<(KeyPath, SymId)> {
        let mut seen: BTreeSet<(KeyPath, SymId)> = BTreeSet::new();
        for ((kp, _), &atom) in &self.failures {
            seen.insert((kp.clone(), atom));
        }
        seen.into_iter().collect()
    }

    /// Iterates over all `(keypath, entry)` pairs in canonical ascending
    /// `(keypath, node_addr)` order without sorting.
    pub fn iter(&self) -> impl Iterator<Item = (&KeyPath, &LineageEntry)> {
        self.entries.iter().map(|((kp, _), entry)| (kp, entry))
    }
}
