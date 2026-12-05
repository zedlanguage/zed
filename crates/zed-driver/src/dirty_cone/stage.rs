//! Wave-local atomic staging buffers, exact `MemoArena` byte/entry budget
//! pre-checks, and deterministic [`OwnedWord`] cleanup helpers for
//! [`super::DirtyConeEngine`].

use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::mem::size_of;

use zed_rt::{FactAddr, MemoArena, MemoError, OwnedWord, RtHeap};
use zed_zir::VersionRank;

use crate::dirty_cone::ConeNodeId;

pub(super) type WaveQueue = BinaryHeap<Reverse<(VersionRank, ConeNodeId)>>;

pub(super) struct StageEntry {
    pub(super) id: ConeNodeId,
    pub(super) value: OwnedWord,
    pub(super) digest: FactAddr,
    pub(super) is_fresh: bool,
}

pub(super) struct WaveCtx {
    pub(super) stamp: u64,
    pub(super) heap_q: WaveQueue,
    pub(super) pending: Vec<ConeNodeId>,
    pub(super) evict_scan: Vec<ConeNodeId>,
    pub(super) updated_inputs: Vec<ConeNodeId>,
    pub(super) entries: Vec<StageEntry>,
    pub(super) touched_keys: Vec<FactAddr>,
    pub(super) new_inserts: usize,
    pub(super) dirty_cone_size: usize,
    pub(super) evaluated_nodes: Vec<ConeNodeId>,
    pub(super) cutoff_nodes: Vec<ConeNodeId>,
    pub(super) calm_barriers_fired: Vec<ConeNodeId>,
    pub(super) input_digests: Vec<(ConeNodeId, FactAddr)>,
    pub(super) output_digests: Vec<(ConeNodeId, FactAddr)>,
}

impl WaveCtx {
    pub(super) fn new(stamp: u64, delta_cap: usize) -> Self {
        Self {
            stamp,
            heap_q: WaveQueue::new(),
            pending: Vec::new(),
            evict_scan: Vec::new(),
            updated_inputs: Vec::new(),
            entries: Vec::new(),
            touched_keys: Vec::new(),
            new_inserts: 0,
            dirty_cone_size: 0,
            evaluated_nodes: Vec::new(),
            cutoff_nodes: Vec::new(),
            calm_barriers_fired: Vec::new(),
            input_digests: Vec::with_capacity(delta_cap),
            output_digests: Vec::new(),
        }
    }
}

/// Derives the exact `(min_table_cap, entry_stride)` geometry of [`MemoArena`]
/// from live stats when non-empty, or via a zero-heap-object immediate scalar
/// probe when empty and a byte budget is active (zero global state).
fn memo_layout_constants(arena: &MemoArena) -> (usize, usize) {
    let len = arena.len();
    let cap = arena.capacity();
    if len > 0 && cap > 0 {
        let entry_bytes = arena
            .stats()
            .bytes_used
            .saturating_sub(cap.saturating_mul(size_of::<u32>()));
        return (cap, entry_bytes / len);
    }
    let heap = RtHeap::new();
    let mut probe = MemoArena::new();
    let _ = probe.insert_with_digest(&heap, FactAddr::ZERO, OwnedWord::unit(), FactAddr::ZERO, 0);
    let min_cap = probe.capacity();
    let stride = probe
        .stats()
        .bytes_used
        .saturating_sub(min_cap.saturating_mul(size_of::<u32>()));
    (min_cap, stride)
}

/// Exact `O(1)` pre-check verifying that committing `new_inserts` fresh entries
/// into `arena` will satisfy `max_entries`, `max_bytes`, and table capacity
/// bounds BEFORE mutating `arena`.
pub(super) fn precheck_arena_budget(
    arena: &MemoArena,
    new_inserts: usize,
) -> Result<(), MemoError> {
    let limits = arena.limits();
    let target_entries = arena.len().saturating_add(new_inserts);
    if let Some(limit_entries) = limits.max_entries
        && target_entries > limit_entries
    {
        return Err(MemoError::EntryLimitExceeded { limit_entries });
    }
    if target_entries >= u32::MAX as usize {
        return Err(MemoError::CapacityOverflow);
    }
    if let Some(limit_bytes) = limits.max_bytes {
        let (min_cap, entry_stride) = memo_layout_constants(arena);
        let mut cap = arena.capacity();
        if cap == 0 {
            cap = min_cap;
        }
        while target_entries.saturating_mul(10) > cap.saturating_mul(7) {
            cap = cap.checked_mul(2).ok_or(MemoError::CapacityOverflow)?;
        }
        let requested_bytes = cap
            .saturating_mul(size_of::<u32>())
            .saturating_add(target_entries.saturating_mul(entry_stride));
        if requested_bytes > limit_bytes {
            return Err(MemoError::BudgetExceeded {
                requested_bytes,
                limit_bytes,
            });
        }
    }
    Ok(())
}

pub(super) fn release_owned_vec(heap: &mut RtHeap, buf: &mut Vec<OwnedWord>) {
    for w in buf.drain(..) {
        let _ = heap.release(w);
    }
}

pub(super) fn release_staged_entries(
    heap: &mut RtHeap,
    entries: impl IntoIterator<Item = StageEntry>,
) {
    for entry in entries {
        let _ = heap.release(entry.value);
    }
}

pub(super) fn release_delta_pairs(
    heap: &mut RtHeap,
    pairs: impl IntoIterator<Item = (ConeNodeId, OwnedWord)>,
) {
    for (_, w) in pairs {
        let _ = heap.release(w);
    }
}
