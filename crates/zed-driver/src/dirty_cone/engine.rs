//! Glitch-free `O(c log c)` incremental dirty-cone wave propagation engine
//! backed directly by [`zed_rt::MemoArena`] with two-phase atomic wave staging,
//! exact budget pre-checks, epoch-stamped `O(1)`-reset scratch state,
//! Adapton/BSalaC early cutoff, CALM barrier accounting, and deterministic
//! single-point RC reclamation (`live_objects() == 0`).

use std::cmp::Reverse;

use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::{
    ArenaPolicy, FactAddr, FactHasher, MemoArena, MemoError, MemoLimits, OwnedWord, RtHeap, WordRef,
};

use crate::dirty_cone::stage::{
    StageEntry, WaveCtx, precheck_arena_budget, release_delta_pairs, release_owned_vec,
    release_staged_entries,
};
use crate::dirty_cone::{
    ConeNodeId, DirtyConeError, DirtyConeGraph, DirtyConeStats, NodeMode, WaveReport,
};

pub(super) type DynEval<'a> =
    &'a mut dyn FnMut(ConeNodeId, &[OwnedWord], &mut RtHeap) -> Result<OwnedWord, DirtyConeError>;

/// Stateful incremental execution engine driving glitch-free, atomic dirty-cone
/// waves over a validated [`DirtyConeGraph`] backed by [`MemoArena`].
pub struct DirtyConeEngine {
    pub(super) graph: DirtyConeGraph,
    pub(super) arena: MemoArena,
    delta_stamp: Vec<u64>,
    pub(super) queued_stamp: Vec<u64>,
    pub(super) propagate_stamp: Vec<u64>,
    pub(super) staged_stamp: Vec<u64>,
    staged_slot: Vec<usize>,
    pub(super) evict_scan_stamp: Vec<u64>,
    pub(super) active_scan_stamp: Vec<u64>,
    pub(super) initialized: Vec<bool>,
    pub(super) initialized_count: usize,
    pub(super) evicted_nodes: FastHashSet<ConeNodeId>,
    pub(super) evict_gen: u64,
    pub(super) evicted_ancestors_gen: Vec<u64>,
    pub(super) evicted_ancestors_dirty: bool,
    pub(super) evicted_succs: FastHashMap<ConeNodeId, Vec<ConeNodeId>>,
    pub(super) evicted_succs_live: Vec<u32>,
    wave_stamp: u64,
    stats: DirtyConeStats,
}

impl DirtyConeEngine {
    /// Creates an unbounded [`DirtyConeEngine`] under [`ArenaPolicy::Standard`].
    #[must_use]
    pub fn new(graph: DirtyConeGraph) -> Self {
        Self::with_config(graph, MemoLimits::unbounded(), ArenaPolicy::Standard)
    }

    /// Creates a [`DirtyConeEngine`] with explicit [`MemoLimits`] and [`ArenaPolicy`].
    #[must_use]
    pub fn with_config(graph: DirtyConeGraph, limits: MemoLimits, policy: ArenaPolicy) -> Self {
        let n = graph.node_count();
        let cert = graph.certified_report();
        let stats = DirtyConeStats {
            node_count: n,
            edge_count: graph.edge_count(),
            wave_count: 0,
            total_evaluated: 0,
            total_cutoffs: 0,
            total_calm_barriers: 0,
            last_epoch: None,
            certified_grade: cert.map(|r| r.grade),
            cert_digest: cert.map(|r| r.cert_digest),
        };
        Self {
            graph,
            arena: MemoArena::with_config(limits, policy),
            delta_stamp: vec![0u64; n],
            queued_stamp: vec![0u64; n],
            propagate_stamp: vec![0u64; n],
            staged_stamp: vec![0u64; n],
            staged_slot: vec![0usize; n],
            evict_scan_stamp: vec![0u64; n],
            active_scan_stamp: vec![0u64; n],
            initialized: vec![false; n],
            initialized_count: 0,
            evicted_nodes: FastHashSet::default(),
            evict_gen: 0,
            evicted_ancestors_gen: vec![0u64; n],
            evicted_ancestors_dirty: false,
            evicted_succs: FastHashMap::default(),
            evicted_succs_live: vec![0u32; n],
            wave_stamp: 0,
            stats,
        }
    }

    /// Borrows the underlying validated [`DirtyConeGraph`].
    #[inline]
    #[must_use]
    pub const fn graph(&self) -> &DirtyConeGraph {
        &self.graph
    }

    /// Borrows the backing [`MemoArena`].
    #[inline]
    #[must_use]
    pub const fn arena(&self) -> &MemoArena {
        &self.arena
    }

    /// Returns cumulative deterministic statistics across all committed waves.
    #[inline]
    #[must_use]
    pub const fn stats(&self) -> DirtyConeStats {
        self.stats
    }

    /// Zero-allocation borrow of the latest cached value and canonical digest for `id`.
    pub fn get_value<'a>(
        &'a self,
        heap: &'a RtHeap,
        id: ConeNodeId,
    ) -> Result<Option<(WordRef<'a>, FactAddr)>, DirtyConeError> {
        let Some(node) = self.graph.get_node(id) else {
            return Err(DirtyConeError::OutOfBoundsNode {
                id,
                node_count: self.graph.node_count(),
            });
        };
        let found = self.arena.get_ref(heap, node.fact_addr)?;
        Ok(found.map(|(wref, meta)| (wref, meta.value_digest)))
    }

    /// Collects canonical digests for every initialized output sink node in
    /// ascending [`ConeNodeId`] order.
    pub fn snapshot_all_outputs(
        &self,
        heap: &RtHeap,
    ) -> Result<Vec<(ConeNodeId, FactAddr)>, DirtyConeError> {
        let mut out = Vec::with_capacity(self.graph.sinks().len());
        for &sink in self.graph.sinks() {
            if let Some((_, digest)) = self.get_value(heap, sink)? {
                out.push((sink, digest));
            }
        }
        Ok(out)
    }

    /// Commits a monotonic wave (`epoch`) of input `deltas`, propagating ONLY
    /// the reachable actually-changed dirty cone in strict ascending
    /// `(VersionRank, ConeNodeId)` order with Adapton/BSalaC early cutoff.
    ///
    /// Uses two-phase atomic staging with upfront byte/entry budget and heap
    /// checks so any mid-wave error (`EvalFailed`, `MissingInputValue`,
    /// `ClosureNotHashable`, `HeapMismatch`, `EntryLimitExceeded`,
    /// `BudgetExceeded`) leaves all cached values, access epochs, and statistics
    /// untouched and releases every transient [`OwnedWord`] (`live_objects() == 0`).
    pub fn commit_wave<F>(
        &mut self,
        heap: &mut RtHeap,
        epoch: u64,
        deltas: Vec<(ConeNodeId, OwnedWord)>,
        mut eval: F,
    ) -> Result<WaveReport, DirtyConeError>
    where
        F: FnMut(ConeNodeId, &[OwnedWord], &mut RtHeap) -> Result<OwnedWord, DirtyConeError>,
    {
        self.commit_wave_dyn(heap, epoch, deltas, &mut eval)
    }

    /// Non-generic core implementation avoiding monomorphization bloat across callers.
    pub(super) fn commit_wave_dyn(
        &mut self,
        heap: &mut RtHeap,
        epoch: u64,
        mut deltas: Vec<(ConeNodeId, OwnedWord)>,
        eval: DynEval<'_>,
    ) -> Result<WaveReport, DirtyConeError> {
        self.wave_stamp += 1;
        let stamp = self.wave_stamp;
        if let Err(err) = self.validate_wave_deltas(epoch, stamp, &deltas) {
            release_delta_pairs(heap, deltas);
            return Err(err);
        }
        if let Err(err) = self.arena.get_ref(heap, FactAddr::ZERO) {
            release_delta_pairs(heap, deltas);
            return Err(DirtyConeError::Memo(err));
        }

        deltas.sort_unstable_by_key(|(id, _)| id.0);
        let mut ctx = WaveCtx::new(stamp, deltas.len());
        if let Err(err) = self.stage_wave_deltas(heap, deltas, &mut ctx) {
            release_staged_entries(heap, ctx.entries);
            return Err(err);
        }
        self.prequeue_evicted_cones(heap, &mut ctx);
        if let Err(err) = self.propagate_dirty_cone(heap, &mut ctx, eval) {
            release_staged_entries(heap, ctx.entries);
            return Err(err);
        }

        self.commit_staged(heap, epoch, ctx.touched_keys, ctx.entries)?;
        ctx.output_digests.sort_unstable_by_key(|(id, _)| id.0);
        self.stats.last_epoch = Some(epoch);
        self.stats.wave_count += 1;
        self.stats.total_evaluated += ctx.evaluated_nodes.len() as u64;
        self.stats.total_cutoffs += ctx.cutoff_nodes.len() as u64;
        self.stats.total_calm_barriers += ctx.calm_barriers_fired.len() as u64;
        Ok(WaveReport {
            epoch,
            dirty_cone_size: ctx.dirty_cone_size,
            evaluated_nodes: ctx.evaluated_nodes,
            cutoff_nodes: ctx.cutoff_nodes,
            calm_barriers_fired: ctx.calm_barriers_fired,
            input_digests: ctx.input_digests,
            output_digests: ctx.output_digests,
        })
    }

    /// Evicts cached facts not touched since before `min_epoch`, reclaiming
    /// their [`OwnedWord`] handles cleanly on `heap`.
    ///
    /// Subsequent waves automatically recompute any evicted derived
    /// predecessors or evicted descendants behind early-cutoff paths on demand.
    pub fn evict_older_than(
        &mut self,
        heap: &mut RtHeap,
        min_epoch: u64,
    ) -> Result<usize, DirtyConeError> {
        let res = self.arena.evict_older_than(heap, min_epoch);
        if !matches!(res, Ok(0)) {
            self.sync_evicted_after_evict(heap);
        }
        Ok(res?)
    }

    /// Deterministic single-point teardown reclaiming every cached [`OwnedWord`]
    /// on `heap` (`live_objects() == 0` when no external handles remain) and
    /// resetting wave history so the engine can be cleanly reused.
    pub fn release_all(&mut self, heap: &mut RtHeap) -> Result<usize, DirtyConeError> {
        let released = self.arena.release_all(heap)?;
        self.initialized.fill(false);
        self.initialized_count = 0;
        self.clear_eviction_tracking();
        self.stats.last_epoch = None;
        Ok(released)
    }

    fn stage_wave_deltas(
        &mut self,
        heap: &mut RtHeap,
        deltas: Vec<(ConeNodeId, OwnedWord)>,
        ctx: &mut WaveCtx,
    ) -> Result<(), DirtyConeError> {
        let mut iter = deltas.into_iter();
        while let Some((id, val)) = iter.next() {
            let (digest, updated) = match self.stage_node_value(heap, id, val, ctx) {
                Ok(res) => res,
                Err(err) => {
                    release_delta_pairs(heap, iter);
                    return Err(err);
                }
            };
            ctx.dirty_cone_size += 1;
            ctx.input_digests.push((id, digest));
            if updated {
                if self.graph.is_sink(id) {
                    ctx.output_digests.push((id, digest));
                }
                ctx.updated_inputs.push(id);
                self.enqueue_succs(id, ctx);
            } else {
                ctx.cutoff_nodes.push(id);
            }
        }
        Ok(())
    }

    fn propagate_dirty_cone(
        &mut self,
        heap: &mut RtHeap,
        ctx: &mut WaveCtx,
        eval: DynEval<'_>,
    ) -> Result<(), DirtyConeError> {
        let mut pred_buf = Vec::new();
        while let Some(Reverse((_, u))) = ctx.heap_q.pop() {
            ctx.dirty_cone_size += 1;
            let node = self.graph.nodes()[u.index()];
            let new_val = self.eval_node(heap, u, ctx, &mut pred_buf, eval)?;
            ctx.evaluated_nodes.push(u);
            if node.mode == NodeMode::CalmBarrier {
                ctx.calm_barriers_fired.push(u);
            }
            let (digest, updated) = self.stage_node_value(heap, u, new_val, ctx)?;
            if self.propagate_stamp[u.index()] != ctx.stamp {
                continue;
            }
            if updated {
                if self.graph.is_sink(u) {
                    ctx.output_digests.push((u, digest));
                }
                self.enqueue_succs(u, ctx);
            } else {
                ctx.cutoff_nodes.push(u);
            }
        }
        Ok(())
    }

    fn stage_node_value(
        &mut self,
        heap: &mut RtHeap,
        id: ConeNodeId,
        val: OwnedWord,
        ctx: &mut WaveCtx,
    ) -> Result<(FactAddr, bool), DirtyConeError> {
        let fact_addr = self.graph.nodes()[id.index()].fact_addr;
        let check = (|| -> Result<(FactAddr, Option<bool>), MemoError> {
            let val_ref = val.as_ref(heap)?;
            let new_digest = FactHasher::hash_word(heap, val_ref)?;
            let eq = match self.arena.get_ref(heap, fact_addr)? {
                Some((old_ref, meta)) if meta.value_digest == new_digest => {
                    Some(heap.inspect_words_eq(old_ref, val_ref)?)
                }
                Some(_) => Some(false),
                None => None,
            };
            Ok((new_digest, eq))
        })();
        let (new_digest, existing_eq) = match check {
            Ok(pair) => pair,
            Err(err) => {
                let _ = heap.release(val);
                return Err(DirtyConeError::Memo(err));
            }
        };
        if existing_eq == Some(true) {
            let _ = heap.release(val);
            ctx.touched_keys.push(fact_addr);
            return Ok((new_digest, false));
        }
        let is_fresh = existing_eq.is_none();
        if is_fresh {
            ctx.new_inserts += 1;
            if let Err(err) = precheck_arena_budget(&self.arena, ctx.new_inserts) {
                let _ = heap.release(val);
                return Err(DirtyConeError::Memo(err));
            }
        }
        let idx = id.index();
        self.staged_stamp[idx] = ctx.stamp;
        self.staged_slot[idx] = ctx.entries.len();
        ctx.entries.push(StageEntry {
            id,
            value: val,
            digest: new_digest,
            is_fresh,
        });
        Ok((new_digest, true))
    }

    fn commit_staged(
        &mut self,
        heap: &mut RtHeap,
        epoch: u64,
        touched_keys: Vec<FactAddr>,
        entries: Vec<StageEntry>,
    ) -> Result<(), DirtyConeError> {
        for fact_addr in touched_keys {
            let _ = self.arena.get_and_touch(heap, fact_addr, epoch);
        }
        let mut iter = entries.into_iter();
        while let Some(entry) = iter.next() {
            let fact_addr = self.graph.nodes()[entry.id.index()].fact_addr;
            let res = if entry.is_fresh {
                self.arena
                    .insert_with_digest(heap, fact_addr, entry.value, entry.digest, epoch)
                    .map(|_| ())
            } else {
                self.arena
                    .cutoff_update(heap, fact_addr, entry.value, epoch)
                    .map(|_| ())
            };
            if let Err((returned, err)) = res {
                let _ = heap.release(returned);
                release_staged_entries(heap, iter);
                return Err(DirtyConeError::Memo(err));
            }
            if entry.is_fresh {
                let idx = entry.id.index();
                if !self.initialized[idx] {
                    self.initialized[idx] = true;
                    self.initialized_count += 1;
                } else {
                    self.mark_restored_node(entry.id);
                }
            }
        }
        Ok(())
    }

    fn validate_wave_deltas(
        &mut self,
        epoch: u64,
        stamp: u64,
        deltas: &[(ConeNodeId, OwnedWord)],
    ) -> Result<(), DirtyConeError> {
        if let Some(last_epoch) = self.stats.last_epoch
            && epoch <= last_epoch
        {
            return Err(DirtyConeError::NonMonotonicEpoch {
                last_epoch,
                given_epoch: epoch,
            });
        }
        let n = self.graph.node_count();
        for &(id, _) in deltas {
            if id.index() >= n {
                return Err(DirtyConeError::OutOfBoundsNode { id, node_count: n });
            }
            if !self.graph.preds(id).is_empty() {
                return Err(DirtyConeError::DeltaTargetsDerivedNode { id });
            }
            if self.delta_stamp[id.index()] == stamp {
                return Err(DirtyConeError::DuplicateDelta { id });
            }
            self.delta_stamp[id.index()] = stamp;
        }
        Ok(())
    }

    fn eval_node(
        &mut self,
        heap: &mut RtHeap,
        node_id: ConeNodeId,
        ctx: &mut WaveCtx,
        pred_buf: &mut Vec<OwnedWord>,
        eval: DynEval<'_>,
    ) -> Result<OwnedWord, DirtyConeError> {
        pred_buf.clear();
        let preds = self.graph.preds(node_id);
        pred_buf.reserve(preds.len());
        for &pred in preds {
            let idx = pred.index();
            let res = if self.staged_stamp[idx] == ctx.stamp {
                heap.retain_owned(&ctx.entries[self.staged_slot[idx]].value)
                    .map_err(|err| DirtyConeError::Memo(MemoError::Heap(err)))
            } else {
                let fact_addr = self.graph.nodes()[idx].fact_addr;
                retain_cached_pred(
                    &mut self.arena,
                    heap,
                    pred,
                    fact_addr,
                    &mut ctx.touched_keys,
                )
            };
            match res {
                Ok(owned) => pred_buf.push(owned),
                Err(DirtyConeError::MissingInputValue { id: missing })
                    if self.initialized[missing.index()]
                        && !self.graph.preds(missing).is_empty() =>
                {
                    let mut memo = FastHashMap::default();
                    let root = self
                        .find_missing_input_root(heap, missing, ctx.stamp, &mut memo)
                        .unwrap_or(missing);
                    release_owned_vec(heap, pred_buf);
                    return Err(DirtyConeError::MissingInputValue { id: root });
                }
                Err(err) => {
                    release_owned_vec(heap, pred_buf);
                    return Err(err);
                }
            }
        }
        let res = eval(node_id, pred_buf, heap);
        release_owned_vec(heap, pred_buf);
        res
    }
}

fn retain_cached_pred(
    arena: &mut MemoArena,
    heap: &mut RtHeap,
    pred: ConeNodeId,
    fact_addr: FactAddr,
    touched_keys: &mut Vec<FactAddr>,
) -> Result<OwnedWord, DirtyConeError> {
    let prior_epoch = arena
        .get_ref(heap, fact_addr)?
        .map(|(_, meta)| meta.last_accessed_epoch)
        .ok_or(DirtyConeError::MissingInputValue { id: pred })?;
    let owned = arena
        .get_retained(heap, fact_addr, prior_epoch)?
        .map(|(w, _)| w)
        .ok_or(DirtyConeError::MissingInputValue { id: pred })?;
    touched_keys.push(fact_addr);
    Ok(owned)
}
