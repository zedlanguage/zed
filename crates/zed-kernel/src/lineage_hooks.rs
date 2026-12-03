//! Opt-in provenance tracker and [`EvalSession`] recording hooks.

use std::collections::BTreeMap;

use zed_hash::{Digest, FastHashMap};
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::error::{BuiltinAtoms, KernelError};
use crate::eval::{EvalBreak, EvalConfig, EvalSession};
use crate::family::{DiscardDecision, LazyFamilyNode};
use crate::keypath::{FactAddr, KeyPath, KeyStep, Origin, OriginKind};
use crate::keypath_hash::value_digest_iter;
use crate::lineage::{LineageEntry, LineageMap};
use crate::port::PortHost;
use crate::term::{TermArena, TermId};
use crate::term_hash::term_node_digest_with_interner;
use crate::value::{FamilyId, Value};
use crate::value_ord::value_has_lazy;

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

    pub(crate) fn digest_for(
        &mut self,
        arena: &TermArena,
        tid: TermId,
        interner: Option<&Interner>,
    ) -> Digest {
        let root_addr = self.root_addr;
        *self
            .term_digests
            .entry(tid)
            .or_insert_with(|| term_node_digest_with_interner(arena, tid, root_addr, interner))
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

    /// Returns `true` when opt-in provenance tracking is enabled on this session.
    #[must_use]
    pub const fn is_provenance_enabled(&self) -> bool {
        self.provenance.is_some()
    }

    /// Returns the number of provenance entries recorded in this session
    /// (`0` when provenance tracking is disabled).
    #[must_use]
    pub fn provenance_events_recorded(&self) -> usize {
        self.provenance.as_ref().map_or(0, |t| t.lineage.len())
    }

    /// Extracts the recorded [`LineageMap`], if provenance tracking was enabled.
    #[must_use]
    pub fn take_lineage(&mut self) -> Option<LineageMap> {
        self.provenance.take().map(|t| t.into_lineage())
    }

    /// Materializes any finite [`Value::Lazy`] handles inside `val` and returns
    /// its canonical, allocation-order-independent BLAKE3 digest.
    pub fn value_digest(&mut self, val: Value) -> Result<Digest, KernelError> {
        let mat = match self.materialize_value(val) {
            Ok(v) | Err(EvalBreak::GenAtom(v)) => v,
            Err(EvalBreak::Err(err)) => return Err(err),
            Err(EvalBreak::UndefinedDep { key, .. }) => {
                return Err(KernelError::UndefinedCycle { keys: vec![key] });
            }
        };
        Ok(value_digest_iter(&mat, self.interner))
    }

    /// Materializes any finite [`Value::Lazy`] steps inside `kp` and returns
    /// its canonical, allocation-order-independent BLAKE3 digest.
    pub fn keypath_digest(
        &mut self,
        kp: &KeyPath,
        interner: &Interner,
    ) -> Result<Digest, KernelError> {
        if !kp
            .as_slice()
            .iter()
            .any(|s| matches!(s, KeyStep::Key(v) if value_has_lazy(v)))
        {
            return Ok(kp.digest(interner));
        }
        let mut mat_steps = Vec::with_capacity(kp.len());
        for step in kp.as_slice() {
            match step {
                KeyStep::Key(v) if value_has_lazy(v) => {
                    let mat = match self.materialize_value(v.clone()) {
                        Ok(mv) | Err(EvalBreak::GenAtom(mv)) => mv,
                        Err(EvalBreak::Err(err)) => return Err(err),
                        Err(EvalBreak::UndefinedDep { key, .. }) => {
                            return Err(KernelError::UndefinedCycle { keys: vec![key] });
                        }
                    };
                    mat_steps.push(KeyStep::Key(mat));
                }
                other => mat_steps.push(other.clone()),
            }
        }
        Ok(KeyPath::from_steps(mat_steps).digest(interner))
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

    /// Returns the producing [`TermId`] of `fid`, unwrapping view layers
    /// (`Take`, `Drop`, `Slice`) so downstream stages link exact source `FactAddr`s.
    pub(crate) fn producer_term_of(&self, mut fid: FamilyId) -> Option<TermId> {
        loop {
            match self.families.get(fid)? {
                LazyFamilyNode::Fam { body, .. } => return Some(*body),
                LazyFamilyNode::Map { new_val, .. } => return Some(*new_val),
                LazyFamilyNode::Discard { pred, .. } => return Some(*pred),
                LazyFamilyNode::Reindex { new_key, .. } => return Some(*new_key),
                LazyFamilyNode::Gen { step, .. } => return Some(*step),
                LazyFamilyNode::DefinednessFix { step, .. } => return Some(*step),
                LazyFamilyNode::Take { source, .. }
                | LazyFamilyNode::Drop { source, .. }
                | LazyFamilyNode::Slice { source, .. } => fid = *source,
                LazyFamilyNode::Concrete { .. }
                | LazyFamilyNode::PMap { .. }
                | LazyFamilyNode::PVec { .. }
                | LazyFamilyNode::PBytes { .. }
                | LazyFamilyNode::Range(_) => return None,
            }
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
        self.record_entry_provenance_from(tid, None, target, sources, kind, value);
    }

    pub(crate) fn record_entry_provenance_from(
        &mut self,
        tid: TermId,
        source_fid: Option<FamilyId>,
        target: KeyPath,
        sources: Vec<KeyPath>,
        kind: OriginKind,
        value: &Value,
    ) {
        let src_term = source_fid.and_then(|f| self.producer_term_of(f));
        let Some(tracker) = &mut self.provenance else {
            return;
        };
        let node_addr = tracker.digest_for(self.arena, tid, self.interner);
        let src_node = src_term.map(|st| tracker.digest_for(self.arena, st, self.interner));
        let span = self.arena.span(tid).unwrap_or_else(Span::synthetic);
        let scoped_target = tracker.scoped_path(&target);
        let scoped_sources: Vec<KeyPath> =
            sources.iter().map(|src| tracker.scoped_path(src)).collect();
        let exact_addrs: Vec<FactAddr> = src_node
            .map(|sd| {
                scoped_sources
                    .iter()
                    .map(|kp| FactAddr::new(sd, kp.clone()))
                    .collect()
            })
            .unwrap_or_default();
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
        let entry = LineageEntry {
            target: scoped_target,
            sources: scoped_sources,
            origin,
            failure_atom,
        };
        if exact_addrs.is_empty() {
            tracker.lineage.record(entry);
        } else {
            tracker.lineage.record_with_addrs(entry, exact_addrs);
        }
    }

    pub(crate) fn record_discard_provenance(
        &mut self,
        source_fid: Option<FamilyId>,
        pred: TermId,
        key: &Value,
        out: &Value,
        dec: &DiscardDecision,
    ) {
        if matches!(dec, DiscardDecision::Drop) {
            return;
        }
        let kp = KeyPath::from_value(key);
        self.record_entry_provenance_from(
            pred,
            source_fid,
            kp.clone(),
            vec![kp],
            OriginKind::DiscardEntry,
            out,
        );
    }

    pub(crate) fn record_reindex_provenance(
        &mut self,
        source_fid: Option<FamilyId>,
        new_key_tid: TermId,
        src_path: &[Value],
        dst_path: &[Value],
        leaf: &Value,
    ) {
        let src_kp = KeyPath::from_steps(src_path.iter().cloned().map(KeyStep::Key).collect());
        let dst_kp = KeyPath::from_steps(dst_path.iter().cloned().map(KeyStep::Key).collect());
        self.record_entry_provenance_from(
            new_key_tid,
            source_fid,
            dst_kp,
            vec![src_kp],
            OriginKind::ReindexEntry,
            leaf,
        );
    }

    pub(crate) fn record_fold_provenance(
        &mut self,
        fold_tid: Option<TermId>,
        source_fid: FamilyId,
        keys: &[Value],
        result: &Value,
    ) {
        let src_term = self.producer_term_of(source_fid);
        let Some(tracker) = &mut self.provenance else {
            return;
        };
        let (node_addr, span) = match fold_tid {
            Some(tid) => (
                tracker.digest_for(self.arena, tid, self.interner),
                self.arena.span(tid).unwrap_or_else(Span::synthetic),
            ),
            None => (tracker.root_addr, Span::synthetic()),
        };
        let src_node = src_term.map(|st| tracker.digest_for(self.arena, st, self.interner));
        let target = tracker.current_path();
        let sources: Vec<KeyPath> = keys
            .iter()
            .map(|k| tracker.scoped_path(&KeyPath::from_value(k)))
            .collect();
        let exact_addrs: Vec<FactAddr> = src_node
            .map(|sd| {
                sources
                    .iter()
                    .map(|kp| FactAddr::new(sd, kp.clone()))
                    .collect()
            })
            .unwrap_or_default();
        let primary_src = sources.first().cloned();
        let failure_atom = match result {
            Value::Atom { name, .. } => Some(*name),
            _ => None,
        };
        let origin = Origin::new(
            FactAddr::new(node_addr, target.clone()),
            span,
            primary_src,
            OriginKind::FoldResult,
        );
        let entry = LineageEntry {
            target,
            sources,
            origin,
            failure_atom,
        };
        if exact_addrs.is_empty() {
            tracker.lineage.record(entry);
        } else {
            tracker.lineage.record_with_addrs(entry, exact_addrs);
        }
    }
}
