//! Deterministic hash-chained wave-boundary replay log and tamper-evident
//! replay verifier for [`DirtyConeEngine`] (`design/05-05 §5.2`–`§5.3`).

use zed_rt::{FactAddr, FactDomain, FactHasher, OwnedWord, RtHeap};

use crate::dirty_cone::engine::DynEval;
use crate::dirty_cone::stage::release_delta_pairs;
use crate::dirty_cone::{ConeNodeId, DirtyConeEngine, DirtyConeError, DirtyConeGraph, WaveReport};

/// Single wave-boundary record stored in a [`DirtyConeReplayLog`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirtyConeWaveRecord {
    /// Committed monotonic wave epoch.
    pub epoch: u64,
    /// Canonical BLAKE3 digests of committed input deltas.
    pub input_digests: Vec<(ConeNodeId, FactAddr)>,
    /// Derived nodes evaluated in strict rank order.
    pub evaluated_nodes: Vec<ConeNodeId>,
    /// Nodes short-circuited via early cutoff (`CutoffResult::Unchanged`).
    pub cutoff_nodes: Vec<ConeNodeId>,
    /// CALM barrier nodes that fired during this wave.
    pub calm_barriers_fired: Vec<ConeNodeId>,
    /// Canonical BLAKE3 digests of output sinks updated in this wave.
    pub output_digests: Vec<(ConeNodeId, FactAddr)>,
    /// Chained BLAKE3 digest committing to prior chain tip, graph digest, and all fields.
    pub record_digest: FactAddr,
}

/// Epoch eviction event recorded in a [`DirtyConeReplayLog`] at a specific
/// wave boundary (`after_wave_count` committed waves).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirtyConeEvictionRecord {
    /// Number of waves committed before this eviction occurred (`0..=records.len()`).
    pub after_wave_count: usize,
    /// Eviction threshold passed to [`DirtyConeEngine::evict_older_than`].
    pub min_epoch: u64,
    /// Number of cached entries reclaimed by this eviction.
    pub evicted_count: usize,
    /// Chained BLAKE3 digest committing to prior chain tip, graph digest, and all fields.
    pub record_digest: FactAddr,
}

/// Summary returned after verifying a complete deterministic wave replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReplayVerifyReport {
    /// Number of waves replayed and matched bit-for-bit.
    pub waves_replayed: usize,
    /// Total derived node evaluations matched across all replayed waves.
    pub total_evaluated: usize,
    /// Total early-cutoff hits matched across all replayed waves.
    pub total_cutoffs: usize,
    /// Verified final chained BLAKE3 digest tip.
    pub chain_tip: FactAddr,
}

/// Tamper-evident hash-chained wave-boundary replay log bound to one
/// [`DirtyConeGraph::graph_digest`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirtyConeReplayLog {
    graph_digest: FactAddr,
    chain_tip: FactAddr,
    records: Vec<DirtyConeWaveRecord>,
    evictions: Vec<DirtyConeEvictionRecord>,
}

struct WaveHashFields<'a> {
    epoch: u64,
    input_digests: &'a [(ConeNodeId, FactAddr)],
    evaluated_nodes: &'a [ConeNodeId],
    cutoff_nodes: &'a [ConeNodeId],
    calm_barriers_fired: &'a [ConeNodeId],
    output_digests: &'a [(ConeNodeId, FactAddr)],
}

impl DirtyConeReplayLog {
    /// Creates an empty replay log bound to `graph`.
    #[must_use]
    pub fn new(graph: &DirtyConeGraph) -> Self {
        let graph_digest = graph.graph_digest();
        Self {
            graph_digest,
            chain_tip: graph_digest,
            records: Vec::new(),
            evictions: Vec::new(),
        }
    }

    /// Returns the bound [`DirtyConeGraph::graph_digest`].
    #[inline]
    #[must_use]
    pub const fn graph_digest(&self) -> FactAddr {
        self.graph_digest
    }

    /// Returns the current chained BLAKE3 digest tip (`graph_digest` when empty).
    #[inline]
    #[must_use]
    pub const fn chain_tip(&self) -> FactAddr {
        self.chain_tip
    }

    /// Returns all recorded wave entries in commit order.
    #[inline]
    #[must_use]
    pub fn records(&self) -> &[DirtyConeWaveRecord] {
        &self.records
    }

    /// Returns mutable access to wave records (primarily for negative tamper tests).
    #[inline]
    pub fn records_mut(&mut self) -> &mut [DirtyConeWaveRecord] {
        &mut self.records
    }

    /// Returns all recorded epoch eviction entries in commit order.
    #[inline]
    #[must_use]
    pub fn evictions(&self) -> &[DirtyConeEvictionRecord] {
        &self.evictions
    }

    /// Returns mutable access to eviction records (primarily for negative tamper tests).
    #[inline]
    pub fn evictions_mut(&mut self) -> &mut [DirtyConeEvictionRecord] {
        &mut self.evictions
    }

    /// Appends a committed [`WaveReport`] and advances the BLAKE3 hash chain.
    pub fn record_wave(&mut self, report: &WaveReport) -> FactAddr {
        let fields = WaveHashFields {
            epoch: report.epoch,
            input_digests: &report.input_digests,
            evaluated_nodes: &report.evaluated_nodes,
            cutoff_nodes: &report.cutoff_nodes,
            calm_barriers_fired: &report.calm_barriers_fired,
            output_digests: &report.output_digests,
        };
        let record_digest = compute_wave_record_digest(self.chain_tip, self.graph_digest, &fields);
        self.records.push(DirtyConeWaveRecord {
            epoch: report.epoch,
            input_digests: report.input_digests.clone(),
            evaluated_nodes: report.evaluated_nodes.clone(),
            cutoff_nodes: report.cutoff_nodes.clone(),
            calm_barriers_fired: report.calm_barriers_fired.clone(),
            output_digests: report.output_digests.clone(),
            record_digest,
        });
        self.chain_tip = record_digest;
        record_digest
    }

    /// Appends an epoch eviction event at the current wave boundary and
    /// advances the BLAKE3 hash chain so replay reproduces evictions identically.
    pub fn record_eviction(&mut self, min_epoch: u64, evicted_count: usize) -> FactAddr {
        let after_wave_count = self.records.len();
        let record_digest = compute_eviction_record_digest(
            self.chain_tip,
            self.graph_digest,
            after_wave_count,
            min_epoch,
            evicted_count,
        );
        self.evictions.push(DirtyConeEvictionRecord {
            after_wave_count,
            min_epoch,
            evicted_count,
            record_digest,
        });
        self.chain_tip = record_digest;
        record_digest
    }

    /// Verifies internal monotonic epochs, eviction ordering, and the
    /// end-to-end BLAKE3 hash chain across waves and evictions.
    pub fn verify_chain(&self) -> Result<FactAddr, DirtyConeError> {
        let mut tip = self.graph_digest;
        let mut prev_epoch: Option<u64> = None;
        let mut ev_idx = 0usize;
        let mut prev_after = 0usize;
        for ev in &self.evictions {
            if ev.after_wave_count < prev_after || ev.after_wave_count > self.records.len() {
                return Err(DirtyConeError::ReplayDivergence {
                    wave_index: ev.after_wave_count,
                    epoch: ev.min_epoch,
                    detail: "eviction record wave boundary out of order".to_string(),
                });
            }
            prev_after = ev.after_wave_count;
        }
        for (idx, rec) in self.records.iter().enumerate() {
            tip = self.verify_evictions_at(idx, tip, &mut ev_idx)?;
            if let Some(prev) = prev_epoch
                && rec.epoch <= prev
            {
                return Err(DirtyConeError::ReplayDivergence {
                    wave_index: idx,
                    epoch: rec.epoch,
                    detail: format!("non-monotonic recorded epoch {} <= {prev}", rec.epoch),
                });
            }
            let fields = WaveHashFields {
                epoch: rec.epoch,
                input_digests: &rec.input_digests,
                evaluated_nodes: &rec.evaluated_nodes,
                cutoff_nodes: &rec.cutoff_nodes,
                calm_barriers_fired: &rec.calm_barriers_fired,
                output_digests: &rec.output_digests,
            };
            let expected = compute_wave_record_digest(tip, self.graph_digest, &fields);
            if expected != rec.record_digest {
                return Err(DirtyConeError::ReplayDivergence {
                    wave_index: idx,
                    epoch: rec.epoch,
                    detail: "wave record digest tamper detected".to_string(),
                });
            }
            tip = expected;
            prev_epoch = Some(rec.epoch);
        }
        tip = self.verify_evictions_at(self.records.len(), tip, &mut ev_idx)?;
        Ok(tip)
    }

    fn verify_evictions_at(
        &self,
        wave_boundary: usize,
        mut tip: FactAddr,
        ev_idx: &mut usize,
    ) -> Result<FactAddr, DirtyConeError> {
        while let Some(ev) = self.evictions.get(*ev_idx) {
            if ev.after_wave_count != wave_boundary {
                break;
            }
            let expected = compute_eviction_record_digest(
                tip,
                self.graph_digest,
                ev.after_wave_count,
                ev.min_epoch,
                ev.evicted_count,
            );
            if expected != ev.record_digest {
                return Err(DirtyConeError::ReplayDivergence {
                    wave_index: wave_boundary,
                    epoch: ev.min_epoch,
                    detail: "eviction record digest tamper detected".to_string(),
                });
            }
            tip = expected;
            *ev_idx += 1;
        }
        Ok(tip)
    }

    /// Verifies that a replayed [`WaveReport`] matches recorded wave `wave_index` bit-for-bit.
    pub fn verify_wave_match(
        &self,
        wave_index: usize,
        report: &WaveReport,
    ) -> Result<(), DirtyConeError> {
        let Some(rec) = self.records.get(wave_index) else {
            return Err(DirtyConeError::ReplayDivergence {
                wave_index,
                epoch: report.epoch,
                detail: "replayed wave index exceeds recorded log length".to_string(),
            });
        };
        if rec.epoch != report.epoch {
            return Err(DirtyConeError::ReplayDivergence {
                wave_index,
                epoch: report.epoch,
                detail: format!(
                    "epoch mismatch: recorded {}, got {}",
                    rec.epoch, report.epoch
                ),
            });
        }
        if rec.input_digests != report.input_digests {
            return Err(DirtyConeError::ReplayDivergence {
                wave_index,
                epoch: report.epoch,
                detail: "input digest stream diverged".to_string(),
            });
        }
        if rec.evaluated_nodes != report.evaluated_nodes
            || rec.cutoff_nodes != report.cutoff_nodes
            || rec.calm_barriers_fired != report.calm_barriers_fired
        {
            return Err(DirtyConeError::ReplayDivergence {
                wave_index,
                epoch: report.epoch,
                detail: "dirty-cone schedule or cutoff trace diverged".to_string(),
            });
        }
        if rec.output_digests != report.output_digests {
            return Err(DirtyConeError::ReplayDivergence {
                wave_index,
                epoch: report.epoch,
                detail: "output digest stream diverged".to_string(),
            });
        }
        Ok(())
    }

    /// Replays `wave_inputs` on a fresh `engine`, checking graph-digest binding,
    /// hash-chain integrity, and bit-identical wave-boundary outcomes.
    ///
    /// Releases all remaining unconsumed [`OwnedWord`] handles in `wave_inputs`
    /// on any error so zero `RtHeap` objects leak.
    pub fn replay_and_verify<F>(
        &self,
        engine: &mut DirtyConeEngine,
        heap: &mut RtHeap,
        wave_inputs: Vec<(u64, Vec<(ConeNodeId, OwnedWord)>)>,
        mut eval: F,
    ) -> Result<ReplayVerifyReport, DirtyConeError>
    where
        F: FnMut(ConeNodeId, &[OwnedWord], &mut RtHeap) -> Result<OwnedWord, DirtyConeError>,
    {
        self.replay_and_verify_dyn(engine, heap, wave_inputs, &mut eval)
    }

    fn replay_and_verify_dyn(
        &self,
        engine: &mut DirtyConeEngine,
        heap: &mut RtHeap,
        wave_inputs: Vec<(u64, Vec<(ConeNodeId, OwnedWord)>)>,
        eval: DynEval<'_>,
    ) -> Result<ReplayVerifyReport, DirtyConeError> {
        let mut iter = wave_inputs.into_iter();
        if let Err(err) = self.check_replay_preconditions(engine, iter.len()) {
            release_remaining_waves(heap, iter);
            return Err(err);
        }
        let mut total_evaluated = 0usize;
        let mut total_cutoffs = 0usize;
        let mut wave_idx = 0usize;
        let mut ev_idx = 0usize;
        while let Some((epoch, deltas)) = iter.next() {
            if let Err(err) = self.replay_evictions_at(engine, heap, wave_idx, &mut ev_idx) {
                release_delta_pairs(heap, deltas);
                release_remaining_waves(heap, iter);
                return Err(err);
            }
            let report = match engine.commit_wave_dyn(heap, epoch, deltas, eval) {
                Ok(r) => r,
                Err(err) => {
                    release_remaining_waves(heap, iter);
                    return Err(err);
                }
            };
            if let Err(err) = self.verify_wave_match(wave_idx, &report) {
                release_remaining_waves(heap, iter);
                return Err(err);
            }
            total_evaluated += report.evaluated_nodes.len();
            total_cutoffs += report.cutoff_nodes.len();
            wave_idx += 1;
        }
        self.replay_evictions_at(engine, heap, self.records.len(), &mut ev_idx)?;
        Ok(ReplayVerifyReport {
            waves_replayed: self.records.len(),
            total_evaluated,
            total_cutoffs,
            chain_tip: self.chain_tip(),
        })
    }

    fn replay_evictions_at(
        &self,
        engine: &mut DirtyConeEngine,
        heap: &mut RtHeap,
        wave_boundary: usize,
        ev_idx: &mut usize,
    ) -> Result<(), DirtyConeError> {
        while let Some(ev) = self.evictions.get(*ev_idx) {
            if ev.after_wave_count != wave_boundary {
                break;
            }
            let actual = engine.evict_older_than(heap, ev.min_epoch)?;
            if actual != ev.evicted_count {
                return Err(DirtyConeError::ReplayDivergence {
                    wave_index: wave_boundary,
                    epoch: ev.min_epoch,
                    detail: format!(
                        "eviction count mismatch: recorded {}, got {actual}",
                        ev.evicted_count
                    ),
                });
            }
            *ev_idx += 1;
        }
        Ok(())
    }

    fn check_replay_preconditions(
        &self,
        engine: &DirtyConeEngine,
        input_wave_count: usize,
    ) -> Result<(), DirtyConeError> {
        self.verify_chain()?;
        if engine.graph().graph_digest() != self.graph_digest {
            return Err(DirtyConeError::ReplayDivergence {
                wave_index: 0,
                epoch: 0,
                detail: "target graph digest does not match replay log".to_string(),
            });
        }
        if input_wave_count != self.records.len() {
            return Err(DirtyConeError::ReplayDivergence {
                wave_index: input_wave_count,
                epoch: 0,
                detail: format!(
                    "wave count mismatch: log has {}, replay supplied {input_wave_count}",
                    self.records.len()
                ),
            });
        }
        Ok(())
    }
}

fn release_remaining_waves(
    heap: &mut RtHeap,
    waves: impl IntoIterator<Item = (u64, Vec<(ConeNodeId, OwnedWord)>)>,
) {
    for (_, deltas) in waves {
        release_delta_pairs(heap, deltas);
    }
}

fn compute_eviction_record_digest(
    prev_tip: FactAddr,
    graph_digest: FactAddr,
    after_wave_count: usize,
    min_epoch: u64,
    evicted_count: usize,
) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::Custom("zed.dirty_cone.eviction_record.v1"));
    h.write_addr(prev_tip);
    h.write_addr(graph_digest);
    h.write_u64(after_wave_count as u64);
    h.write_u64(min_epoch);
    h.write_u64(evicted_count as u64);
    h.finish()
}

fn compute_wave_record_digest(
    prev_tip: FactAddr,
    graph_digest: FactAddr,
    fields: &WaveHashFields<'_>,
) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::Custom("zed.dirty_cone.wave_record.v1"));
    h.write_addr(prev_tip);
    h.write_addr(graph_digest);
    h.write_u64(fields.epoch);
    write_node_addr_list(&mut h, fields.input_digests);
    write_node_list(&mut h, fields.evaluated_nodes);
    write_node_list(&mut h, fields.cutoff_nodes);
    write_node_list(&mut h, fields.calm_barriers_fired);
    write_node_addr_list(&mut h, fields.output_digests);
    h.finish()
}

fn write_node_list(h: &mut FactHasher, nodes: &[ConeNodeId]) {
    h.write_u64(nodes.len() as u64);
    for &id in nodes {
        h.write_u32(id.0);
    }
}

fn write_node_addr_list(h: &mut FactHasher, pairs: &[(ConeNodeId, FactAddr)]) {
    h.write_u64(pairs.len() as u64);
    for &(id, addr) in pairs {
        h.write_u32(id.0);
        h.write_addr(addr);
    }
}
