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

/// Deterministic on-demand lineage map over evaluated keypaths.
///
/// Built solely when provenance tracking is explicitly enabled. Uses
/// `FastHashMap` / `FastHashSet` for `O(1)` amortized recording and point
/// lookups, while exposing canonical ascending `KeyPath` order across
/// [`LineageMap::iter`], [`LineageMap::downstream_of`], [`LineageMap::trace_back`],
/// and [`LineageMap::failures`] (100% schedule-independent across `Pull`/`Rounds`/`Chaotic`).
#[derive(Clone, Debug, Default)]
pub struct LineageMap {
    entries: FastHashMap<KeyPath, LineageEntry>,
    reverse: FastHashMap<KeyPath, FastHashSet<KeyPath>>,
    failures: BTreeMap<KeyPath, SymId>,
}

impl LineageMap {
    /// Creates an empty lineage map.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns the number of recorded keypath lineage entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when no lineage entries were recorded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Inserts or updates a provenance entry, maintaining reverse and failure indices.
    ///
    /// Preserves upstream sources when a self-preserving stage (`map`/`discard`)
    /// re-records `target` with `target` in its `sources`, cleans up stale reverse
    /// edges on overwrite, and updates the canonical deduped failure map.
    pub fn record(&mut self, mut entry: LineageEntry) {
        let target = entry.target.clone();
        if entry.sources.contains(&target) {
            let inherited = self
                .entries
                .get(&target)
                .map(|prev| prev.sources.clone())
                .unwrap_or_default();
            entry.sources.retain(|s| s != &target);
            let mut seen: FastHashSet<KeyPath> = entry.sources.iter().cloned().collect();
            for prev_src in inherited {
                if prev_src != target && seen.insert(prev_src.clone()) {
                    entry.sources.push(prev_src);
                }
            }
        }
        if let Some(old) = self.entries.get(&target) {
            for old_src in &old.sources {
                if let Some(set) = self.reverse.get_mut(old_src) {
                    set.remove(&target);
                }
            }
        }
        if let Some(atom) = entry.failure_atom {
            self.failures.insert(target.clone(), atom);
        } else {
            self.failures.remove(&target);
        }
        for src in &entry.sources {
            self.reverse
                .entry(src.clone())
                .or_default()
                .insert(target.clone());
        }
        self.entries.insert(target, entry);
    }

    /// Looks up the [`LineageEntry`] recorded at `target`.
    #[must_use]
    pub fn get(&self, target: &KeyPath) -> Option<&LineageEntry> {
        self.entries.get(target)
    }

    /// Looks up the opaque [`Origin`] (`::origin`) recorded at `target`.
    #[must_use]
    pub fn origin_of(&self, target: &KeyPath) -> Option<&Origin> {
        self.entries.get(target).map(|e| &e.origin)
    }

    /// Looks up the [`FactAddr`] recorded at `target`.
    #[must_use]
    pub fn fact_addr_of(&self, target: &KeyPath) -> Option<&FactAddr> {
        self.entries.get(target).map(|e| e.origin.fact_addr())
    }

    /// Returns all downstream target keypaths derived from `source` in canonical sorted order.
    #[must_use]
    pub fn downstream_of(&self, source: &KeyPath) -> Vec<KeyPath> {
        let Some(set) = self.reverse.get(source) else {
            return Vec::new();
        };
        let mut ordered: Vec<KeyPath> = set.iter().cloned().collect();
        ordered.sort_unstable();
        ordered
    }

    /// Iteratively traces `target` backward through recorded lineage edges to
    /// its root source keypaths using 3-color DFS (handles multi-hop chains,
    /// diamond DAGs, `fold` fan-in, and bijective swap `reindex` cycles without
    /// recursion and never returns empty for a recorded keypath).
    #[must_use]
    pub fn trace_back(&self, target: &KeyPath) -> Vec<KeyPath> {
        if !self.entries.contains_key(target) {
            return Vec::new();
        }
        let mut roots = BTreeSet::new();
        let mut cycle_boundaries = BTreeSet::new();
        let mut color: FastHashMap<KeyPath, u8> = FastHashMap::default();
        let mut stack: Vec<(KeyPath, usize)> = vec![(target.clone(), 0)];
        color.insert(target.clone(), 1);

        while let Some((cur, idx)) = stack.pop() {
            let sources = self
                .entries
                .get(&cur)
                .map_or(&[][..], |e| e.sources.as_slice());
            if sources.is_empty() {
                roots.insert(cur.clone());
                color.insert(cur, 2);
                continue;
            }
            if idx >= sources.len() {
                color.insert(cur, 2);
                continue;
            }
            let src = &sources[idx];
            stack.push((cur.clone(), idx + 1));
            if !self.entries.contains_key(src) {
                roots.insert(src.clone());
                continue;
            }
            match color.get(src).copied().unwrap_or(0) {
                0 => {
                    color.insert(src.clone(), 1);
                    stack.push((src.clone(), 0));
                }
                1 => {
                    cycle_boundaries.insert(cur);
                }
                _ => {}
            }
        }

        if !roots.is_empty() {
            roots.into_iter().collect()
        } else {
            cycle_boundaries.into_iter().collect()
        }
    }

    /// Returns all recorded `(keypath, atom_name)` failure forensic entries in
    /// canonical ascending keypath order (deduped and schedule-independent).
    #[must_use]
    pub fn failures(&self) -> Vec<(KeyPath, SymId)> {
        self.failures
            .iter()
            .map(|(kp, &atom)| (kp.clone(), atom))
            .collect()
    }

    /// Iterates over all `(keypath, entry)` pairs in canonical ascending keypath order.
    pub fn iter(&self) -> impl Iterator<Item = (&KeyPath, &LineageEntry)> {
        let mut ordered: Vec<(&KeyPath, &LineageEntry)> = self.entries.iter().collect();
        ordered.sort_unstable_by(|a, b| a.0.cmp(b.0));
        ordered.into_iter()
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
