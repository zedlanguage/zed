//! Glitch-free wave-reactive DAG executor with one-shot `InitOnce` direct slots,
//! epoch-stamped dirty-cone propagation, bounded BLAKE3 memoization, and Adapton
//! early cutoff (`design/05-07 §§2–5`).

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

use crate::heap::{RtError, RtHeap};
use crate::owned::OwnedWord;
use crate::word::Word;

use super::memo::{ReactiveMemoStore, compute_input_key};
use super::model::{
    MemoQueueStats, ReactiveDagConfig, ReactiveDagError, RtAction, RtNodeId, RtNodeSpec, RtOp,
    RtStratum, WaveTelemetry,
};
use super::ops::eval_rt_op;
use super::validate::{build_topo_and_dependents, validate_specs};
use super::validate::{
    check_rel_err, release_into, release_opt, replace_slot, store_slot_pair, words_eq,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DagState {
    Live,
    Poisoned,
    Released,
}

/// Compiled wave-reactive runtime DAG (`#![forbid(unsafe_code)]`, zero compiler deps).
pub struct ReactiveDag {
    heap_id: u64,
    specs: Vec<RtNodeSpec>,
    outputs: Vec<RtNodeId>,
    config: ReactiveDagConfig,
    topo_order: Vec<RtNodeId>,
    topo_rank: Vec<u32>,
    dependents: Vec<Vec<RtNodeId>>,
    input_slot_nodes: BTreeMap<u32, Vec<RtNodeId>>,
    input_values: BTreeMap<u32, OwnedWord>,
    static_slots: Vec<Option<OwnedWord>>,
    init_once_slots: Vec<Option<OwnedWord>>,
    current_vals: Vec<Option<OwnedWord>>,
    dirty_epoch: Vec<u64>,
    memo: ReactiveMemoStore,
    wave_counter: u64,
    initialized: bool,
    state: DagState,
    static_count: usize,
    init_once_count: usize,
}

impl ReactiveDag {
    /// Compiles and validates `specs` into an executable [`ReactiveDag`], pre-evaluating
    /// all `Static` nodes once and verifying acyclicity, stratum order, and Axis-4 ceilings.
    pub fn compile(
        heap: &mut RtHeap,
        specs: Vec<RtNodeSpec>,
        outputs: Vec<RtNodeId>,
        config: ReactiveDagConfig,
    ) -> Result<Self, ReactiveDagError> {
        if specs.is_empty() {
            return Err(ReactiveDagError::EmptyDag);
        }
        let n = specs.len();
        validate_specs(&specs, &outputs)?;
        let (topo_order, topo_rank, dependents) = build_topo_and_dependents(&specs)?;

        let mut input_slot_nodes: BTreeMap<u32, Vec<RtNodeId>> = BTreeMap::new();
        let mut static_count = 0usize;
        let mut init_once_count = 0usize;
        for spec in &specs {
            if let RtOp::InputSlot(slot) = spec.op {
                input_slot_nodes.entry(slot).or_default().push(spec.id);
            }
            if spec.stratum == RtStratum::Static {
                static_count += 1;
            } else if spec.stratum == RtStratum::InitOnce {
                init_once_count += 1;
            }
        }

        let heap_id = heap.ensure_heap_id();
        let mut dag = Self {
            heap_id,
            specs,
            outputs,
            config,
            topo_order,
            topo_rank,
            dependents,
            input_slot_nodes,
            input_values: BTreeMap::new(),
            static_slots: (0..n).map(|_| None).collect(),
            init_once_slots: (0..n).map(|_| None).collect(),
            current_vals: (0..n).map(|_| None).collect(),
            dirty_epoch: vec![0u64; n],
            memo: ReactiveMemoStore::new(n),
            wave_counter: 0,
            initialized: false,
            state: DagState::Live,
            static_count,
            init_once_count,
        };
        dag.precompute_static_nodes(heap)?;
        Ok(dag)
    }

    /// Sets an initial input slot value before wave 0 (e.g., an `InitOnce` session input).
    pub fn set_input(
        &mut self,
        heap: &mut RtHeap,
        slot: u32,
        value: OwnedWord,
    ) -> Result<(), ReactiveDagError> {
        self.check_heap(heap)?;
        let mut err = None;
        if let Err(state_err) = self.check_live() {
            release_into(heap, value, &mut err);
            return Err(state_err);
        }
        if self.initialized {
            release_into(heap, value, &mut err);
            return Err(if self.slot_is_init_once(slot) {
                ReactiveDagError::InitOnceAlreadyBound { slot }
            } else {
                ReactiveDagError::InputMutationAfterInit { slot }
            });
        }
        release_opt(heap, self.input_values.insert(slot, value), &mut err);
        check_rel_err(err)
    }

    /// Zero-allocation `O(1)` direct indexed read of a cached `InitOnce` slot value.
    #[inline]
    #[must_use]
    pub fn read_init_once_slot(&self, node: RtNodeId) -> Option<Word> {
        self.init_once_slots
            .get(node.index())
            .and_then(|o| o.as_ref().map(OwnedWord::as_raw_word))
    }

    /// Zero-allocation `O(1)` direct indexed read of a pre-baked `Static` slot value.
    #[inline]
    #[must_use]
    pub fn read_static_slot(&self, node: RtNodeId) -> Option<Word> {
        self.static_slots
            .get(node.index())
            .and_then(|o| o.as_ref().map(OwnedWord::as_raw_word))
    }

    /// Returns current runtime memo bytes occupied (`<= config.memo_budget_bytes`).
    #[inline]
    #[must_use]
    pub const fn memo_bytes_used(&self) -> u64 {
        self.memo.bytes_used()
    }

    /// Returns diagnostic live-entry and FIFO eviction queue length statistics.
    #[doc(hidden)]
    #[must_use]
    pub fn memo_queue_stats(&self) -> MemoQueueStats {
        self.memo.queue_stats()
    }

    /// Evaluates the next reactive wave applying `changed_inputs`, propagating ONLY
    /// through the dirty cone in topological order and halting downstream on early cutoff.
    pub fn eval_wave(
        &mut self,
        heap: &mut RtHeap,
        changed_inputs: Vec<(u32, OwnedWord)>,
    ) -> Result<(Vec<OwnedWord>, WaveTelemetry), ReactiveDagError> {
        self.check_heap(heap)?;
        let mut err = None;
        if let Err(state_err) = self.check_live() {
            for (_, w) in changed_inputs {
                release_into(heap, w, &mut err);
            }
            return Err(state_err);
        }
        let step_res = if !self.initialized {
            self.eval_initial_wave(heap, changed_inputs, &mut err)
        } else {
            self.eval_incremental_wave(heap, changed_inputs, &mut err)
        };
        let mut tel = match step_res {
            Ok(t) => t,
            Err(e) => {
                if !matches!(e, ReactiveDagError::InitOnceAlreadyBound { .. }) {
                    self.state = DagState::Poisoned;
                }
                return Err(e);
            }
        };
        if let Err(e) = check_rel_err(err) {
            self.state = DagState::Poisoned;
            return Err(e);
        }
        tel.memo_bytes_used = self.memo.bytes_used();
        let outs = match self.collect_outputs(heap) {
            Ok(v) => v,
            Err(e) => {
                self.state = DagState::Poisoned;
                return Err(e);
            }
        };
        Ok((outs, tel))
    }

    fn eval_incremental_wave(
        &mut self,
        heap: &mut RtHeap,
        changed_inputs: Vec<(u32, OwnedWord)>,
        err: &mut Option<RtError>,
    ) -> Result<WaveTelemetry, ReactiveDagError> {
        let wave_id = self.wave_counter.saturating_add(1);
        let mut tel = WaveTelemetry {
            wave_id,
            nodes_total: self.specs.len(),
            static_folded: self.static_count,
            init_once_reused: self.init_once_count,
            memo_bytes_used: self.memo.bytes_used(),
            ..WaveTelemetry::default()
        };

        let mut heap_q: BinaryHeap<Reverse<(u32, u32)>> = BinaryHeap::new();
        self.apply_wave_inputs(heap, wave_id, changed_inputs, &mut heap_q, err)?;
        self.wave_counter = wave_id;

        while let Some(Reverse((_, raw_id))) = heap_q.pop() {
            let nid = RtNodeId(raw_id);
            tel.hot_path_visited += 1;
            if self.eval_dirty_node(heap, nid, &mut tel, err)? {
                for i in 0..self.dependents[nid.index()].len() {
                    let dep = self.dependents[nid.index()][i];
                    self.enqueue_dirty(dep, wave_id, &mut heap_q);
                }
            }
        }
        Ok(tel)
    }

    /// Atomically verifies heap ownership, then releases EVERY [`OwnedWord`] retained across
    /// static slots, `InitOnce` slots, wave state, input caches, and memo tables (`live_objects() == 0`).
    pub fn release_all(&mut self, heap: &mut RtHeap) -> Result<(), ReactiveDagError> {
        self.check_heap(heap)?;
        let mut err = None;
        for (_, w) in std::mem::take(&mut self.input_values) {
            release_into(heap, w, &mut err);
        }
        for slot in self
            .static_slots
            .iter_mut()
            .chain(self.init_once_slots.iter_mut())
            .chain(self.current_vals.iter_mut())
        {
            release_opt(heap, slot.take(), &mut err);
        }
        self.memo.release_all(heap, &mut err);
        self.state = DagState::Released;
        check_rel_err(err)
    }

    const fn check_live(&self) -> Result<(), ReactiveDagError> {
        match self.state {
            DagState::Live => Ok(()),
            DagState::Poisoned => Err(ReactiveDagError::DagPoisoned),
            DagState::Released => Err(ReactiveDagError::DagReleased),
        }
    }

    fn check_heap(&self, heap: &RtHeap) -> Result<(), ReactiveDagError> {
        if heap.heap_id() == self.heap_id {
            Ok(())
        } else {
            Err(ReactiveDagError::HeapError(RtError::RefCount {
                reason: "reactive DAG invoked with mismatched RtHeap",
            }))
        }
    }

    fn slot_is_init_once(&self, slot: u32) -> bool {
        self.input_slot_nodes.get(&slot).is_some_and(|nodes| {
            nodes
                .iter()
                .any(|&nid| self.specs[nid.index()].stratum == RtStratum::InitOnce)
        })
    }

    fn apply_wave_inputs(
        &mut self,
        heap: &mut RtHeap,
        wave_id: u64,
        changed_inputs: Vec<(u32, OwnedWord)>,
        heap_q: &mut BinaryHeap<Reverse<(u32, u32)>>,
        err: &mut Option<RtError>,
    ) -> Result<(), ReactiveDagError> {
        // Phase 1: Validate every input entry atomically before mutating state.
        let mut flags = Vec::with_capacity(changed_inputs.len());
        let mut reject_slot = None;
        for (slot, new_val) in &changed_inputs {
            let changed = match self.input_values.get(slot) {
                Some(old_val) => !words_eq(heap, old_val, new_val)?,
                None => true,
            };
            if changed && self.slot_is_init_once(*slot) {
                reject_slot.get_or_insert(*slot);
            }
            flags.push(changed);
        }
        if let Some(slot) = reject_slot {
            for (_, val) in changed_inputs {
                release_into(heap, val, err);
            }
            return Err(ReactiveDagError::InitOnceAlreadyBound { slot });
        }
        // Phase 2: Commit validated inputs and schedule dirty cones.
        for ((slot, new_val), changed) in changed_inputs.into_iter().zip(flags) {
            release_opt(heap, self.input_values.insert(slot, new_val), err);
            if changed && let Some(nodes) = self.input_slot_nodes.get(&slot) {
                let targets = nodes.clone();
                for nid in targets {
                    self.enqueue_dirty(nid, wave_id, heap_q);
                }
            }
        }
        Ok(())
    }

    fn precompute_static_nodes(&mut self, heap: &mut RtHeap) -> Result<(), ReactiveDagError> {
        let mut err = None;
        let order = self.topo_order.clone();
        for nid in order {
            if self.specs[nid.index()].stratum == RtStratum::Static {
                let val = self.eval_node_raw(heap, nid)?;
                let idx = nid.index();
                store_slot_pair(
                    heap,
                    &mut self.static_slots[idx],
                    &mut self.current_vals[idx],
                    val,
                    &mut err,
                )?;
            }
        }
        check_rel_err(err)
    }

    fn eval_initial_wave(
        &mut self,
        heap: &mut RtHeap,
        changed_inputs: Vec<(u32, OwnedWord)>,
        err: &mut Option<RtError>,
    ) -> Result<WaveTelemetry, ReactiveDagError> {
        for (slot, val) in changed_inputs {
            release_opt(heap, self.input_values.insert(slot, val), err);
        }
        let mut tel = WaveTelemetry {
            wave_id: 0,
            nodes_total: self.specs.len(),
            static_folded: self.static_count,
            ..WaveTelemetry::default()
        };
        let order = self.topo_order.clone();
        for nid in order {
            let idx = nid.index();
            match self.specs[idx].stratum {
                RtStratum::Static => {}
                RtStratum::InitOnce => {
                    let val = self.eval_node_raw(heap, nid)?;
                    store_slot_pair(
                        heap,
                        &mut self.init_once_slots[idx],
                        &mut self.current_vals[idx],
                        val,
                        err,
                    )?;
                    tel.init_once_computed += 1;
                    tel.recomputed += 1;
                }
                RtStratum::WaveReactive | RtStratum::HotTransient => {
                    tel.hot_path_visited += 1;
                    let _ = self.eval_dirty_node(heap, nid, &mut tel, err)?;
                }
            }
        }
        self.initialized = true;
        Ok(tel)
    }

    fn eval_dirty_node(
        &mut self,
        heap: &mut RtHeap,
        nid: RtNodeId,
        tel: &mut WaveTelemetry,
        err: &mut Option<RtError>,
    ) -> Result<bool, ReactiveDagError> {
        let idx = nid.index();
        let action = self.specs[idx].action;
        let is_untrusted = self.specs[idx].is_untrusted;
        let is_checkpoint = matches!(action, RtAction::MemoCheckpoint { .. });

        let new_val = if let RtAction::MemoCheckpoint { max_entries } = action {
            let key = compute_input_key(heap, &self.specs, &self.current_vals, nid)?;
            if let Some(cached) = self.memo.get(nid, &key) {
                tel.memo_hits += 1;
                heap.retain_owned(cached)?
            } else {
                let computed = self.eval_node_raw(heap, nid)?;
                tel.recomputed += 1;
                self.memo.insert_bounded(
                    heap,
                    &self.config,
                    nid,
                    key,
                    &computed,
                    max_entries,
                    is_untrusted,
                    tel,
                    err,
                );
                computed
            }
        } else {
            tel.recomputed += 1;
            self.eval_node_raw(heap, nid)?
        };

        let propagated = if let Some(old_val) = self.current_vals[idx].as_ref()
            && is_checkpoint
            && words_eq(heap, old_val, &new_val)?
        {
            release_into(heap, new_val, err);
            tel.early_cutoffs += 1;
            false
        } else {
            replace_slot(heap, &mut self.current_vals[idx], new_val, err);
            true
        };
        Ok(propagated)
    }

    fn eval_node_raw(
        &self,
        heap: &mut RtHeap,
        nid: RtNodeId,
    ) -> Result<OwnedWord, ReactiveDagError> {
        let spec = &self.specs[nid.index()];
        let mut args = Vec::with_capacity(spec.inputs.len());
        for &inp in &spec.inputs {
            let val = self.current_vals[inp.index()].as_ref().ok_or(
                ReactiveDagError::MissingNodeValue {
                    node: nid.0,
                    input: inp.0,
                },
            )?;
            args.push(val);
        }
        eval_rt_op(heap, nid, &spec.op, &args, &self.input_values)
    }

    fn enqueue_dirty(
        &mut self,
        nid: RtNodeId,
        wave_id: u64,
        heap_q: &mut BinaryHeap<Reverse<(u32, u32)>>,
    ) {
        let idx = nid.index();
        if self.dirty_epoch[idx] != wave_id {
            self.dirty_epoch[idx] = wave_id;
            heap_q.push(Reverse((self.topo_rank[idx], nid.0)));
        }
    }

    fn collect_outputs(&self, heap: &mut RtHeap) -> Result<Vec<OwnedWord>, ReactiveDagError> {
        let mut out = Vec::with_capacity(self.outputs.len());
        for &oid in &self.outputs {
            let val = self.current_vals[oid.index()].as_ref().ok_or(
                ReactiveDagError::MissingNodeValue {
                    node: oid.0,
                    input: oid.0,
                },
            )?;
            out.push(heap.retain_owned(val)?);
        }
        Ok(out)
    }
}
