//! Deterministic worker-scoped handle tracker marking live handles `#lost`
//! in strictly `O(K + E)` topological leaf-first order on isolated child death
//! (`live_objects() == 0`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::ffi_handle::{FfiHandleError, FfiHandleRegistry, HandleId, HandleKind, HandleState};
use crate::heap::RtHeap;

use super::error::IsolateFailure;

/// Tracks [`HandleId`]s owned by an isolated worker and deterministically marks
/// all live handles `#lost` on worker death in strictly `O(K + E)` leaf-first
/// topological order regardless of tracking or `untrack` swap order, releasing
/// all pinned `RtHeap` `OwnedWord`s (`heap.live_objects() == 0`).
#[derive(Clone, Debug, Default)]
pub struct HandleLossTracker {
    order: Vec<HandleId>,
    index: BTreeMap<HandleId, usize>,
}

impl HandleLossTracker {
    /// Creates an empty worker handle tracker.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns the number of currently tracked handles (`O(1)`).
    #[must_use]
    pub fn len(&self) -> usize {
        self.order.len()
    }

    /// Returns `true` iff no handles are currently tracked (`O(1)`).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }

    /// Returns `true` iff `id` is currently tracked (`O(log N)` zero-allocation).
    #[must_use]
    pub fn contains(&self, id: HandleId) -> bool {
        self.index.contains_key(&id)
    }

    /// Tracks `id` as owned by this isolated worker (`O(log N)`, idempotent).
    pub fn track(&mut self, id: HandleId) {
        if self.index.contains_key(&id) {
            return;
        }
        let pos = self.order.len();
        self.order.push(id);
        self.index.insert(id, pos);
    }

    /// Removes `id` from tracking after explicit normal consumption (`O(log N)`).
    pub fn untrack(&mut self, id: HandleId) -> bool {
        let Some(pos) = self.index.remove(&id) else {
            return false;
        };
        let last = self.order.len() - 1;
        self.order.swap(pos, last);
        self.order.pop();
        if pos < self.order.len() {
            let moved = self.order[pos];
            self.index.insert(moved, pos);
        }
        true
    }

    /// Marks every still-live tracked handle and any live transitive dependents
    /// in `reg` as [`crate::ffi_handle::HandleState::Lost`] in topological
    /// leaf-first order without invoking dead C finalizers, releasing all pinned
    /// [`crate::OwnedWord`]s (`heap.live_objects() == 0`).
    ///
    /// Fast path runs in `O(K + E)` when all dependents are tracked; when live
    /// untracked dependents exist, an iterative `O(S + E)` closure over `reg`
    /// folds them into the loss plan so no handle remains `Live` referencing a
    /// dead worker. Fails atomically (preserving `self` and `reg` untouched) if
    /// any live handle in the loss closure holds a pinned word while `heap.is_none()`.
    pub fn mark_all_lost(
        &mut self,
        reg: &mut FfiHandleRegistry,
        mut heap: Option<&mut RtHeap>,
    ) -> Result<usize, IsolateFailure> {
        let plan = plan_topological_loss(&self.order, reg, heap.is_some())?;
        self.order.clear();
        self.index.clear();
        for &id in &plan {
            let _ = reg.mark_lost(id, heap.as_deref_mut())?;
        }
        Ok(plan.len())
    }
}

/// Compact open-addressed `slot: u32 -> local_idx: usize` lookup table providing
/// strictly `O(1)` lookup independent of `FfiHandleRegistry::slots.len()`.
struct SlotIdxMap {
    keys: Vec<u32>,
    vals: Vec<u32>,
    mask: usize,
}

impl SlotIdxMap {
    fn with_capacity(count: usize) -> Self {
        let cap = (count.saturating_mul(2)).next_power_of_two().max(8);
        Self {
            keys: vec![u32::MAX; cap],
            vals: vec![0; cap],
            mask: cap - 1,
        }
    }

    fn insert(&mut self, key: u32, val: usize) {
        let mut idx = (key.wrapping_mul(0x9E37_79B1) as usize) & self.mask;
        while self.keys[idx] != u32::MAX {
            idx = (idx + 1) & self.mask;
        }
        self.keys[idx] = key;
        self.vals[idx] = val as u32;
    }

    fn get(&self, key: u32) -> Option<usize> {
        let mut idx = (key.wrapping_mul(0x9E37_79B1) as usize) & self.mask;
        while self.keys[idx] != u32::MAX {
            if self.keys[idx] == key {
                return Some(self.vals[idx] as usize);
            }
            idx = (idx + 1) & self.mask;
        }
        None
    }
}

/// Validates pinned-word heap availability and computes a leaf-first Kahn
/// topological order over the tracked live subset plus any live transitive
/// dependents in `reg` without mutating either `HandleLossTracker` or
/// `FfiHandleRegistry`.
fn plan_topological_loss(
    tracked: &[HandleId],
    reg: &FfiHandleRegistry,
    has_heap: bool,
) -> Result<Vec<HandleId>, IsolateFailure> {
    let mut live_ids = collect_tracked_live(tracked, reg, has_heap)?;
    if live_ids.is_empty() {
        return Ok(Vec::new());
    }
    if let Ok(out) = run_kahn(&live_ids, reg) {
        return Ok(out);
    }
    expand_untracked_dependents(&mut live_ids, reg, has_heap)?;
    run_kahn(&live_ids, reg)
}

fn collect_tracked_live(
    tracked: &[HandleId],
    reg: &FfiHandleRegistry,
    has_heap: bool,
) -> Result<Vec<HandleId>, IsolateFailure> {
    let mut live_ids = Vec::with_capacity(tracked.len());
    for &id in tracked {
        if !reg.is_live(id) {
            continue;
        }
        let slot = &reg.slots[id.slot as usize];
        if !has_heap && slot.pinned_word.is_some() {
            return Err(IsolateFailure::Handle(
                FfiHandleError::MissingHeapForPinnedWord { id },
            ));
        }
        live_ids.push(id);
    }
    Ok(live_ids)
}

fn run_kahn(
    live_ids: &[HandleId],
    reg: &FfiHandleRegistry,
) -> Result<Vec<HandleId>, IsolateFailure> {
    let m = live_ids.len();
    let mut slot_map = SlotIdxMap::with_capacity(m);
    for (i, &id) in live_ids.iter().enumerate() {
        slot_map.insert(id.slot, i);
    }

    let (mut rem_deps, edge_targets, edge_ranges) = build_parent_csr(live_ids, reg, &slot_map);
    let mut ready = Vec::with_capacity(m);
    for i in (0..m).rev() {
        if rem_deps[i] == 0 {
            ready.push(i);
        }
    }

    let mut out = Vec::with_capacity(m);
    while let Some(u) = ready.pop() {
        out.push(live_ids[u]);
        let (start, end) = edge_ranges[u];
        for &p_idx in &edge_targets[start..end] {
            rem_deps[p_idx] -= 1;
            if rem_deps[p_idx] == 0 {
                ready.push(p_idx);
            }
        }
    }

    if out.len() < m {
        let mut blocked_idx = 0usize;
        for (i, &d) in rem_deps.iter().enumerate() {
            if d > 0 {
                blocked_idx = i;
                break;
            }
        }
        return Err(IsolateFailure::Handle(
            FfiHandleError::HasActiveDependents {
                id: live_ids[blocked_idx],
                active_dependents: rem_deps[blocked_idx],
            },
        ));
    }
    Ok(out)
}

/// Iterative `O(S + E)` reverse-adjacency closure over `reg.slots` folding all
/// live transitive dependents (`keeps` and `HeldBuffer { holder }`) of
/// `live_ids` into the loss plan and validating pinned-word heap availability.
fn expand_untracked_dependents(
    live_ids: &mut Vec<HandleId>,
    reg: &FfiHandleRegistry,
    has_heap: bool,
) -> Result<(), IsolateFailure> {
    let n_slots = reg.slots.len();
    let (offsets, adj) = build_reverse_csr(reg);
    let mut in_set = vec![false; n_slots];
    let mut queue = Vec::with_capacity(live_ids.len());
    for &id in live_ids.iter() {
        let idx = id.slot as usize;
        if idx < n_slots && !in_set[idx] {
            in_set[idx] = true;
            queue.push(idx);
        }
    }

    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        for &dep in &adj[offsets[u]..offsets[u + 1]] {
            if !in_set[dep] {
                in_set[dep] = true;
                let dep_slot = &reg.slots[dep];
                let dep_id = HandleId::new(dep as u32, dep_slot.generation);
                if !has_heap && dep_slot.pinned_word.is_some() {
                    return Err(IsolateFailure::Handle(
                        FfiHandleError::MissingHeapForPinnedWord { id: dep_id },
                    ));
                }
                live_ids.push(dep_id);
                queue.push(dep);
            }
        }
    }
    Ok(())
}

fn build_reverse_csr(reg: &FfiHandleRegistry) -> (Vec<usize>, Vec<usize>) {
    let n_slots = reg.slots.len();
    let mut counts = vec![0usize; n_slots];
    for slot in &reg.slots {
        if slot.state != HandleState::Live {
            continue;
        }
        for &parent in &slot.keeps {
            if reg.is_live(parent) {
                counts[parent.slot as usize] += 1;
            }
        }
        if let HandleKind::HeldBuffer { holder, .. } = slot.kind
            && reg.is_live(holder)
        {
            counts[holder.slot as usize] += 1;
        }
    }

    let mut offsets = vec![0usize; n_slots + 1];
    for i in 0..n_slots {
        offsets[i + 1] = offsets[i] + counts[i];
    }
    let mut cursor = offsets[..n_slots].to_vec();
    let mut adj = vec![0usize; offsets[n_slots]];
    for (dep_idx, slot) in reg.slots.iter().enumerate() {
        if slot.state != HandleState::Live {
            continue;
        }
        for &parent in &slot.keeps {
            if reg.is_live(parent) {
                let p = parent.slot as usize;
                adj[cursor[p]] = dep_idx;
                cursor[p] += 1;
            }
        }
        if let HandleKind::HeldBuffer { holder, .. } = slot.kind
            && reg.is_live(holder)
        {
            let p = holder.slot as usize;
            adj[cursor[p]] = dep_idx;
            cursor[p] += 1;
        }
    }
    (offsets, adj)
}

fn build_parent_csr(
    live_ids: &[HandleId],
    reg: &FfiHandleRegistry,
    slot_map: &SlotIdxMap,
) -> (Vec<usize>, Vec<usize>, Vec<(usize, usize)>) {
    let m = live_ids.len();
    let mut rem_deps = Vec::with_capacity(m);
    let mut edge_targets = Vec::with_capacity(m);
    let mut edge_ranges = Vec::with_capacity(m);
    for &id in live_ids {
        let slot = &reg.slots[id.slot as usize];
        rem_deps.push(slot.active_dependents + slot.active_held_children);
        let start = edge_targets.len();
        for &parent in &slot.keeps {
            if let Some(p_idx) = slot_map.get(parent.slot)
                && live_ids[p_idx] == parent
            {
                edge_targets.push(p_idx);
            }
        }
        if let HandleKind::HeldBuffer { holder, .. } = slot.kind
            && let Some(p_idx) = slot_map.get(holder.slot)
            && live_ids[p_idx] == holder
        {
            edge_targets.push(p_idx);
        }
        edge_ranges.push((start, edge_targets.len()));
    }
    (rem_deps, edge_targets, edge_ranges)
}
