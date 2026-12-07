//! Bounded deterministic BLAKE3 memoization store with untrusted isolation
//! and generation-tagged amortized-`O(1)` per-node/global FIFO eviction for
//! [`super::ReactiveDag`].

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};

use crate::heap::{RtError, RtHeap};
use crate::memo::{FactAddr, FactDomain, FactHasher};
use crate::owned::OwnedWord;

use super::model::{
    MemoQueueStats, ReactiveDagConfig, ReactiveDagError, RtNodeId, RtNodeSpec, WaveTelemetry,
};
use super::validate::{estimate_owned_word_bytes, release_into, retain_into};

const REACTIVE_MEMO_DOMAIN: FactDomain<'static> = FactDomain::Custom("zed.rt.reactive.dag.v1");

struct MemoSlot {
    word: OwnedWord,
    bytes: u64,
    is_untrusted: bool,
    stamp: u64,
}

/// Bounded per-node memo table enforcing `memo_budget_bytes` and `max_untrusted_entries`
/// with generation-tagged lazy deletion and amortized-`O(1)` queue compaction.
pub(super) struct ReactiveMemoStore {
    tables: Vec<BTreeMap<FactAddr, MemoSlot>>,
    node_queues: Vec<VecDeque<(FactAddr, u64)>>,
    trusted_queue: VecDeque<(RtNodeId, FactAddr, u64)>,
    untrusted_queue: VecDeque<(RtNodeId, FactAddr, u64)>,
    bytes_used: u64,
    total_entries: usize,
    untrusted_entries: usize,
    next_stamp: u64,
}

impl ReactiveMemoStore {
    pub(super) fn new(node_count: usize) -> Self {
        Self {
            tables: (0..node_count).map(|_| BTreeMap::new()).collect(),
            node_queues: (0..node_count).map(|_| VecDeque::new()).collect(),
            trusted_queue: VecDeque::new(),
            untrusted_queue: VecDeque::new(),
            bytes_used: 0,
            total_entries: 0,
            untrusted_entries: 0,
            next_stamp: 0,
        }
    }

    #[inline]
    pub(super) const fn bytes_used(&self) -> u64 {
        self.bytes_used
    }

    pub(super) fn queue_stats(&self) -> MemoQueueStats {
        let node_max = self
            .node_queues
            .iter()
            .map(VecDeque::len)
            .max()
            .unwrap_or(0);
        MemoQueueStats {
            node_max,
            trusted: self.trusted_queue.len(),
            untrusted: self.untrusted_queue.len(),
            live: self.total_entries,
        }
    }

    pub(super) fn get(&mut self, nid: RtNodeId, key: &FactAddr) -> Option<&OwnedWord> {
        let idx = nid.index();
        let is_untrusted = {
            let slot = self.tables[idx].get_mut(key)?;
            self.next_stamp = self.next_stamp.saturating_add(1);
            slot.stamp = self.next_stamp;
            slot.is_untrusted
        };
        let stamp = self.next_stamp;
        self.node_queues[idx].push_back((*key, stamp));
        if is_untrusted {
            self.untrusted_queue.push_back((nid, *key, stamp));
        } else {
            self.trusted_queue.push_back((nid, *key, stamp));
        }
        self.compact(nid);
        self.tables[idx].get(key).map(|s| &s.word)
    }

    pub(super) fn release_all(&mut self, heap: &mut RtHeap, err: &mut Option<RtError>) {
        for table in &mut self.tables {
            for (_, slot) in std::mem::take(table) {
                release_into(heap, slot.word, err);
            }
        }
        for q in &mut self.node_queues {
            q.clear();
        }
        self.trusted_queue.clear();
        self.untrusted_queue.clear();
        self.bytes_used = 0;
        self.total_entries = 0;
        self.untrusted_entries = 0;
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "inserts one memo entry while enforcing untrusted isolation, per-node cap, and byte budget"
    )]
    pub(super) fn insert_bounded(
        &mut self,
        heap: &mut RtHeap,
        config: &ReactiveDagConfig,
        nid: RtNodeId,
        key: FactAddr,
        val: &OwnedWord,
        node_max_entries: usize,
        is_untrusted: bool,
        tel: &mut WaveTelemetry,
        err: &mut Option<RtError>,
    ) {
        let payload_bytes = match estimate_owned_word_bytes(heap, val) {
            Ok(b) => b,
            Err(e) => {
                err.get_or_insert(e);
                return;
            }
        };
        let entry_bytes = config
            .entry_overhead_bytes
            .max(1)
            .saturating_add(payload_bytes);
        if config.memo_budget_bytes < entry_bytes
            || node_max_entries == 0
            || (is_untrusted && config.max_untrusted_entries == 0)
        {
            return;
        }
        if let Some(prev) = self.tables[nid.index()].remove(&key) {
            let _ = self.release_slot(heap, Some(prev), err);
        }
        self.evict_for_insert(
            heap,
            config,
            nid,
            entry_bytes,
            node_max_entries,
            is_untrusted,
            tel,
            err,
        );
        if self.bytes_used.saturating_add(entry_bytes) > config.memo_budget_bytes {
            return;
        }
        let Some(retained) = retain_into(heap, val, err) else {
            return;
        };
        self.next_stamp = self.next_stamp.saturating_add(1);
        let stamp = self.next_stamp;
        let _ = self.tables[nid.index()].insert(
            key,
            MemoSlot {
                word: retained,
                bytes: entry_bytes,
                is_untrusted,
                stamp,
            },
        );
        self.total_entries += 1;
        self.node_queues[nid.index()].push_back((key, stamp));
        if is_untrusted {
            self.untrusted_queue.push_back((nid, key, stamp));
            self.untrusted_entries += 1;
        } else {
            self.trusted_queue.push_back((nid, key, stamp));
        }
        self.bytes_used = self.bytes_used.saturating_add(entry_bytes);
        self.compact(nid);
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "runs untrusted, per-node, and global byte-budget eviction loops before insertion"
    )]
    fn evict_for_insert(
        &mut self,
        heap: &mut RtHeap,
        config: &ReactiveDagConfig,
        nid: RtNodeId,
        entry_bytes: u64,
        node_max_entries: usize,
        is_untrusted: bool,
        tel: &mut WaveTelemetry,
        err: &mut Option<RtError>,
    ) {
        while is_untrusted
            && self.untrusted_entries >= config.max_untrusted_entries
            && let Some((en, ek, eg)) = self.untrusted_queue.pop_front()
        {
            self.evict_key(heap, en, &ek, eg, tel, err);
        }
        while self.tables[nid.index()].len() >= node_max_entries
            && let Some((ek, eg)) = self.node_queues[nid.index()].pop_front()
        {
            self.evict_key(heap, nid, &ek, eg, tel, err);
        }
        while self.bytes_used.saturating_add(entry_bytes) > config.memo_budget_bytes {
            let next = if is_untrusted {
                self.untrusted_queue.pop_front()
            } else {
                self.untrusted_queue
                    .pop_front()
                    .or_else(|| self.trusted_queue.pop_front())
            };
            let Some((en, ek, eg)) = next else {
                break;
            };
            self.evict_key(heap, en, &ek, eg, tel, err);
        }
    }

    fn compact(&mut self, nid: RtNodeId) {
        let idx = nid.index();
        let node_live = self.tables[idx].len();
        if self.node_queues[idx].len() > node_live.saturating_mul(2).saturating_add(16) {
            let table = &self.tables[idx];
            self.node_queues[idx]
                .retain(|(k, g)| table.get(k).is_some_and(|slot| slot.stamp == *g));
        }
        let trusted_live = self.total_entries.saturating_sub(self.untrusted_entries);
        if self.trusted_queue.len() > trusted_live.saturating_mul(2).saturating_add(16) {
            let tables = &self.tables;
            self.trusted_queue.retain(|(n, k, g)| {
                tables[n.index()]
                    .get(k)
                    .is_some_and(|slot| !slot.is_untrusted && slot.stamp == *g)
            });
        }
        if self.untrusted_queue.len() > self.untrusted_entries.saturating_mul(2).saturating_add(16)
        {
            let tables = &self.tables;
            self.untrusted_queue.retain(|(n, k, g)| {
                tables[n.index()]
                    .get(k)
                    .is_some_and(|slot| slot.is_untrusted && slot.stamp == *g)
            });
        }
    }

    fn evict_key(
        &mut self,
        heap: &mut RtHeap,
        nid: RtNodeId,
        key: &FactAddr,
        stamp: u64,
        tel: &mut WaveTelemetry,
        err: &mut Option<RtError>,
    ) {
        let matches_stamp = self.tables[nid.index()]
            .get(key)
            .is_some_and(|slot| slot.stamp == stamp);
        if !matches_stamp {
            return;
        }
        let removed = self.tables[nid.index()].remove(key);
        if self.release_slot(heap, removed, err) {
            tel.memo_evictions += 1;
        }
    }

    fn release_slot(
        &mut self,
        heap: &mut RtHeap,
        slot: Option<MemoSlot>,
        err: &mut Option<RtError>,
    ) -> bool {
        let Some(old) = slot else {
            return false;
        };
        release_into(heap, old.word, err);
        self.bytes_used = self.bytes_used.saturating_sub(old.bytes);
        self.total_entries = self.total_entries.saturating_sub(1);
        if old.is_untrusted {
            self.untrusted_entries = self.untrusted_entries.saturating_sub(1);
        }
        true
    }
}

/// Computes the canonical BLAKE3 memo key for `nid` over its current input [`OwnedWord`]s.
pub(super) fn compute_input_key(
    heap: &RtHeap,
    specs: &[RtNodeSpec],
    current_vals: &[Option<OwnedWord>],
    nid: RtNodeId,
) -> Result<FactAddr, ReactiveDagError> {
    let mut h = FactHasher::new(REACTIVE_MEMO_DOMAIN);
    h.write_u32(nid.0);
    let inputs = &specs[nid.index()].inputs;
    h.write_u64(inputs.len() as u64);
    for &inp in inputs {
        let val = current_vals[inp.index()]
            .as_ref()
            .ok_or(ReactiveDagError::MissingNodeValue {
                node: nid.0,
                input: inp.0,
            })?;
        h.write_word(heap, val.as_ref(heap)?)?;
    }
    Ok(h.finish())
}
