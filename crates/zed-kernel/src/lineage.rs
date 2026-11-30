//! On-demand lineage maps and opt-in provenance tracking hooks for [`EvalSession`].
//!
//! When provenance is **not** requested (the default `EvalSession::new` path),
//! `EvalSession.provenance` stays `None` and zero allocations, map updates, or
//! provenance digests occur. Opt-in callers construct sessions via
//! [`EvalSession::with_provenance`] or [`crate::eval_with_provenance`] to obtain
//! a complete [`LineageMap`] recording forward/reverse derivation chains,
//! opaque `::origin` records, and `#atom` failure forensics.

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;

use crate::error::BuiltinAtoms;
use crate::eval::{EvalConfig, EvalSession};
use crate::family::DiscardDecision;
use crate::keypath::{FactAddr, KeyPath, KeyStep, Origin, OriginKind};
use crate::keypath_hash::term_node_digest;
use crate::port::PortHost;
use crate::term::{TermArena, TermId};
use crate::value::Value;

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
/// Entries and failures are keyed by full [`FactAddr`] (`(KeyPath, Digest)`) so
/// unrelated families sharing a keypath never overwrite each other or erase
/// failure records, and [`Self::iter`] streams in canonical order without sorting.
#[derive(Clone, Debug, Default)]
pub struct LineageMap {
    entries: BTreeMap<(KeyPath, Digest), LineageEntry>,
    by_keypath: FastHashMap<KeyPath, BTreeSet<Digest>>,
    latest_by_keypath: FastHashMap<KeyPath, Digest>,
    reverse: FastHashMap<KeyPath, FastHashSet<FactAddr>>,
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

    /// Inserts or updates a provenance entry keyed by its [`FactAddr`],
    /// maintaining reverse and failure indices without cross-family collisions.
    pub fn record(&mut self, mut entry: LineageEntry) {
        let addr = entry.origin.fact_addr().clone();
        let map_key = (addr.dynamic_keypath.clone(), addr.static_node_addr);
        if entry.sources.contains(&entry.target)
            && let Some(prev) = self.entries.get(&map_key)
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
        if let Some(old) = self.entries.get(&map_key) {
            for old_src in &old.sources {
                if let Some(set) = self.reverse.get_mut(old_src) {
                    set.remove(&addr);
                }
            }
        }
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
        self.by_keypath
            .entry(entry.target.clone())
            .or_default()
            .insert(addr.static_node_addr);
        self.latest_by_keypath
            .insert(entry.target.clone(), addr.static_node_addr);
        self.entries.insert(map_key, entry);
    }

    /// Looks up the [`LineageEntry`] recorded at exact [`FactAddr`] `addr`.
    #[must_use]
    pub fn get_addr(&self, addr: &FactAddr) -> Option<&LineageEntry> {
        self.entries
            .get(&(addr.dynamic_keypath.clone(), addr.static_node_addr))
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

    /// Returns all recorded `(keypath, atom_name)` failure forensic entries in
    /// canonical ascending keypath order (preserving distinct families at the same keypath).
    #[must_use]
    pub fn failures(&self) -> Vec<(KeyPath, SymId)> {
        self.failures
            .iter()
            .map(|((kp, _), &atom)| (kp.clone(), atom))
            .collect()
    }

    /// Iterates over all `(keypath, entry)` pairs in canonical ascending
    /// `(keypath, node_addr)` order without sorting.
    pub fn iter(&self) -> impl Iterator<Item = (&KeyPath, &LineageEntry)> {
        self.entries.iter().map(|((kp, _), entry)| (kp, entry))
    }
}

/// Active opt-in provenance tracker owned by [`EvalSession`] when requested.
pub(crate) struct ProvenanceTracker {
    root_addr: Digest,
    active_prefix: Vec<KeyStep>,
    term_digests: FastHashMap<TermId, Digest>,
    lineage: LineageMap,
}

impl ProvenanceTracker {
    pub(crate) fn new(root_addr: Digest) -> Self {
        Self {
            root_addr,
            active_prefix: Vec::new(),
            term_digests: FastHashMap::default(),
            lineage: LineageMap::new(),
        }
    }

    pub(crate) fn digest_for(&mut self, arena: &TermArena, tid: TermId) -> Digest {
        let root_addr = self.root_addr;
        *self
            .term_digests
            .entry(tid)
            .or_insert_with(|| term_node_digest(arena, tid, root_addr))
    }

    pub(crate) fn current_path(&self) -> KeyPath {
        KeyPath::from_steps(self.active_prefix.clone())
    }

    pub(crate) fn scoped_path(&self, suffix: &KeyPath) -> KeyPath {
        if self.active_prefix.is_empty() {
            suffix.clone()
        } else {
            self.current_path().concat(suffix)
        }
    }

    pub(crate) fn push_step(&mut self, step: KeyStep) {
        self.active_prefix.push(step);
    }

    pub(crate) fn pop_step(&mut self) {
        self.active_prefix.pop();
    }

    pub(crate) fn into_lineage(self) -> LineageMap {
        self.lineage
    }
}

impl<'a, 'p> EvalSession<'a, 'p> {
    /// Creates an evaluation session with opt-in keypath provenance and lineage
    /// tracking anchored at static root digest `root_node_addr`.
    pub fn with_provenance(
        arena: &'a TermArena,
        env: BTreeMap<SymId, Value>,
        ports: &'p mut dyn PortHost,
        atoms: BuiltinAtoms,
        config: EvalConfig,
        root_node_addr: Digest,
    ) -> Self {
        let mut session = Self::new(arena, env, ports, atoms, config);
        session.provenance = Some(Box::new(ProvenanceTracker::new(root_node_addr)));
        session
    }

    /// Extracts the recorded [`LineageMap`], if provenance tracking was enabled.
    #[must_use]
    pub fn take_lineage(&mut self) -> Option<LineageMap> {
        self.provenance.take().map(|t| t.into_lineage())
    }

    pub(crate) fn has_recorded_provenance(&self, target: &KeyPath) -> bool {
        self.provenance
            .as_ref()
            .is_some_and(|t| t.lineage.get(target).is_some())
    }

    pub(crate) fn push_provenance_step(&mut self, step: KeyStep) {
        if let Some(tracker) = &mut self.provenance {
            tracker.push_step(step);
        }
    }

    pub(crate) fn pop_provenance_step(&mut self) {
        if let Some(tracker) = &mut self.provenance {
            tracker.pop_step();
        }
    }

    pub(crate) fn record_entry_provenance(
        &mut self,
        tid: TermId,
        target: KeyPath,
        sources: Vec<KeyPath>,
        kind: OriginKind,
        value: &Value,
    ) {
        let Some(tracker) = &mut self.provenance else {
            return;
        };
        let node_addr = tracker.digest_for(self.arena, tid);
        let span = self.arena.span(tid).unwrap_or_else(Span::synthetic);
        let scoped_target = tracker.scoped_path(&target);
        let scoped_sources: Vec<KeyPath> =
            sources.iter().map(|src| tracker.scoped_path(src)).collect();
        let primary_src = scoped_sources.first().cloned();
        let failure_atom = match value {
            Value::Atom { name, .. } => Some(*name),
            _ => None,
        };
        let eff_kind = if failure_atom.is_some() && !matches!(kind, OriginKind::Root) {
            OriginKind::FailureAtom
        } else {
            kind
        };
        let origin = Origin::new(
            FactAddr::new(node_addr, scoped_target.clone()),
            span,
            primary_src,
            eff_kind,
        );
        tracker.lineage.record(LineageEntry {
            target: scoped_target,
            sources: scoped_sources,
            origin,
            failure_atom,
        });
    }

    pub(crate) fn record_discard_provenance(
        &mut self,
        pred: TermId,
        key: &Value,
        out: &Value,
        dec: &DiscardDecision,
    ) {
        if matches!(dec, DiscardDecision::Drop) {
            return;
        }
        let kp = KeyPath::from_value(key);
        self.record_entry_provenance(pred, kp.clone(), vec![kp], OriginKind::DiscardEntry, out);
    }

    pub(crate) fn record_reindex_provenance(
        &mut self,
        new_key_tid: TermId,
        src_path: &[Value],
        dst_path: &[Value],
        leaf: &Value,
    ) {
        let src_kp = KeyPath::from_steps(src_path.iter().cloned().map(KeyStep::Key).collect());
        let dst_kp = KeyPath::from_steps(dst_path.iter().cloned().map(KeyStep::Key).collect());
        self.record_entry_provenance(
            new_key_tid,
            dst_kp,
            vec![src_kp],
            OriginKind::ReindexEntry,
            leaf,
        );
    }

    pub(crate) fn record_fold_provenance(&mut self, keys: &[Value], result: &Value) {
        let Some(tracker) = &mut self.provenance else {
            return;
        };
        let target = tracker.current_path();
        let sources: Vec<KeyPath> = keys
            .iter()
            .map(|k| tracker.scoped_path(&KeyPath::from_value(k)))
            .collect();
        let primary_src = sources.first().cloned();
        let failure_atom = match result {
            Value::Atom { name, .. } => Some(*name),
            _ => None,
        };
        let origin = Origin::new(
            FactAddr::new(tracker.root_addr, target.clone()),
            Span::synthetic(),
            primary_src,
            OriginKind::FoldResult,
        );
        tracker.lineage.record(LineageEntry {
            target,
            sources,
            origin,
            failure_atom,
        });
    }
}
