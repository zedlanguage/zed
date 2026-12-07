//! Bounded deterministic BLAKE3 memoization store with untrusted isolation
//! and per-node/global FIFO eviction for [`super::ReactiveDag`].

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};

use crate::heap::{RtError, RtHeap};
use crate::memo::{FactAddr, FactDomain, FactHasher};
use crate::owned::OwnedWord;

use super::engine::{release_into, retain_into};
use super::model::{ReactiveDagConfig, ReactiveDagError, RtNodeId, RtNodeSpec, WaveTelemetry};

const REACTIVE_MEMO_DOMAIN: FactDomain<'static> = FactDomain::Custom("zed.rt.reactive.dag.v1");

struct MemoSlot {
    word: OwnedWord,
    bytes: u64,
    is_untrusted: bool,
}

/// Bounded per-node memo table enforcing `memo_budget_bytes` and `max_untrusted_entries`
/// with strictly amortized `O(1)` isolated trusted/untrusted FIFO queues.
pub(super) struct ReactiveMemoStore {
    tables: Vec<BTreeMap<FactAddr, MemoSlot>>,
    node_queues: Vec<VecDeque<FactAddr>>,
    trusted_queue: VecDeque<(RtNodeId, FactAddr)>,
    untrusted_queue: VecDeque<(RtNodeId, FactAddr)>,
    bytes_used: u64,
    untrusted_entries: usize,
}

impl ReactiveMemoStore {
    pub(super) fn new(node_count: usize) -> Self {
        Self {
            tables: (0..node_count).map(|_| BTreeMap::new()).collect(),
            node_queues: (0..node_count).map(|_| VecDeque::new()).collect(),
            trusted_queue: VecDeque::new(),
            untrusted_queue: VecDeque::new(),
            bytes_used: 0,
            untrusted_entries: 0,
        }
    }

    #[inline]
    pub(super) const fn bytes_used(&self) -> u64 {
        self.bytes_used
    }

    pub(super) fn get(&self, nid: RtNodeId, key: &FactAddr) -> Option<&OwnedWord> {
        self.tables[nid.index()].get(key).map(|s| &s.word)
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
        let entry_bytes = config.entry_overhead_bytes.max(1);
        if config.memo_budget_bytes < entry_bytes
            || node_max_entries == 0
            || (is_untrusted && config.max_untrusted_entries == 0)
        {
            return;
        }
        while is_untrusted
            && self.untrusted_entries >= config.max_untrusted_entries
            && let Some((en, ek)) = self.untrusted_queue.pop_front()
        {
            self.evict_key(heap, en, &ek, tel, err);
        }
        while self.tables[nid.index()].len() >= node_max_entries
            && let Some(ek) = self.node_queues[nid.index()].pop_front()
        {
            self.evict_key(heap, nid, &ek, tel, err);
        }
        while self.bytes_used.saturating_add(entry_bytes) > config.memo_budget_bytes {
            let next = if is_untrusted {
                self.untrusted_queue.pop_front()
            } else {
                self.untrusted_queue
                    .pop_front()
                    .or_else(|| self.trusted_queue.pop_front())
            };
            let Some((en, ek)) = next else {
                break;
            };
            self.evict_key(heap, en, &ek, tel, err);
        }
        if self.bytes_used.saturating_add(entry_bytes) > config.memo_budget_bytes {
            return;
        }
        let Some(retained) = retain_into(heap, val, err) else {
            return;
        };
        let prev = self.tables[nid.index()].insert(
            key,
            MemoSlot {
                word: retained,
                bytes: entry_bytes,
                is_untrusted,
            },
        );
        let _ = self.release_slot(heap, prev, err);
        self.node_queues[nid.index()].push_back(key);
        if is_untrusted {
            self.untrusted_queue.push_back((nid, key));
            self.untrusted_entries += 1;
        } else {
            self.trusted_queue.push_back((nid, key));
        }
        self.bytes_used = self.bytes_used.saturating_add(entry_bytes);
    }

    fn evict_key(
        &mut self,
        heap: &mut RtHeap,
        nid: RtNodeId,
        key: &FactAddr,
        tel: &mut WaveTelemetry,
        err: &mut Option<RtError>,
    ) {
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
    for val in inputs
        .iter()
        .filter_map(|&inp| current_vals[inp.index()].as_ref())
    {
        h.write_word(heap, val.as_ref(heap)?)?;
    }
    Ok(h.finish())
}
