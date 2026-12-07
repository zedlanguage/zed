//! Non-generic open-addressed content-addressed index and `O(1)` intrusive
//! doubly-linked global & `#untrusted` LRU core backing [`super::pool::RetainedHandlePool`].

#![forbid(unsafe_code)]

use super::types::{HandleId, PortRetentionProfile, PortSafety, RetainedKey};

const LIST_GLOBAL: usize = 0;
const LIST_UNTRUSTED: usize = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IndexBucket {
    Empty,
    Tombstone,
    Occupied(usize),
}

#[derive(Clone, Copy, Default)]
struct LruLink {
    prev: Option<usize>,
    next: Option<usize>,
}

struct PoolEntry {
    live: bool,
    key: RetainedKey,
    handle: HandleId,
    last_dyn_digest: [u8; 32],
    has_patched: bool,
    resource_cost: u64,
    safety: PortSafety,
    links: [LruLink; 2],
}

/// Non-generic handle pool bookkeeping core shared across all [`super::RetainedPortAdapter`] types.
pub(super) struct PoolCore {
    profile: PortRetentionProfile,
    slots: Vec<PoolEntry>,
    free_slots: Vec<usize>,
    index: Vec<IndexBucket>,
    live_entries: usize,
    dirty_buckets: usize,
    used_resources: u64,
    untrusted_resources: u64,
    untrusted_count: usize,
    heads: [Option<usize>; 2],
    tails: [Option<usize>; 2],
}

impl PoolCore {
    pub(super) fn with_capacity(profile: PortRetentionProfile, initial_slots: usize) -> Self {
        let cap = initial_slots.saturating_mul(4).max(16).next_power_of_two();
        Self {
            profile,
            slots: Vec::with_capacity(initial_slots),
            free_slots: Vec::new(),
            index: vec![IndexBucket::Empty; cap],
            live_entries: 0,
            dirty_buckets: 0,
            used_resources: 0,
            untrusted_resources: 0,
            untrusted_count: 0,
            heads: [None, None],
            tails: [None, None],
        }
    }

    pub(super) const fn profile(&self) -> PortRetentionProfile {
        self.profile
    }

    pub(super) fn set_profile_raw(&mut self, profile: PortRetentionProfile) {
        self.profile = profile;
    }

    pub(super) const fn used_resources(&self) -> u64 {
        self.used_resources
    }

    pub(super) const fn untrusted_handles(&self) -> usize {
        self.untrusted_count
    }

    pub(super) const fn can_admit(&self, cost: u64, safety: PortSafety) -> bool {
        if cost > self.profile.port_resource_budget {
            return false;
        }
        if matches!(safety, PortSafety::Untrusted) {
            if self.profile.max_untrusted_handles == 0 {
                return false;
            }
            let trusted_resources = self.used_resources.saturating_sub(self.untrusted_resources);
            if trusted_resources.saturating_add(cost) > self.profile.port_resource_budget {
                return false;
            }
        }
        true
    }

    pub(super) fn next_eviction_for_profile(&self) -> Option<usize> {
        if self.untrusted_count > self.profile.max_untrusted_handles {
            return self.tails[LIST_UNTRUSTED];
        }
        if self.used_resources > self.profile.port_resource_budget {
            return self.tails[LIST_UNTRUSTED].or(self.tails[LIST_GLOBAL]);
        }
        None
    }

    pub(super) fn next_eviction_for_admit(&self, cost: u64, safety: PortSafety) -> Option<usize> {
        if safety == PortSafety::Untrusted {
            if self.untrusted_count >= self.profile.max_untrusted_handles
                || self.used_resources.saturating_add(cost) > self.profile.port_resource_budget
            {
                return self.tails[LIST_UNTRUSTED];
            }
            return None;
        }
        if self.used_resources.saturating_add(cost) > self.profile.port_resource_budget {
            return self.tails[LIST_GLOBAL];
        }
        None
    }

    pub(super) const fn lru_tail(&self) -> Option<usize> {
        self.tails[LIST_GLOBAL]
    }

    pub(super) fn clear_index(&mut self) {
        self.index.fill(IndexBucket::Empty);
        self.dirty_buckets = 0;
    }

    pub(super) fn slot_patch_plan(&self, slot_idx: usize, d_digest: [u8; 32]) -> (HandleId, bool) {
        let e = &self.slots[slot_idx];
        (e.handle, !(e.has_patched && e.last_dyn_digest == d_digest))
    }

    pub(super) fn mark_patched(&mut self, slot_idx: usize, d_digest: [u8; 32]) {
        let e = &mut self.slots[slot_idx];
        e.last_dyn_digest = d_digest;
        e.has_patched = true;
    }

    pub(super) fn lookup_slot(&self, key: RetainedKey) -> Option<usize> {
        let mask = self.index.len() - 1;
        let mut pos = (key.table_hash() as usize) & mask;
        loop {
            match self.index[pos] {
                IndexBucket::Empty => return None,
                IndexBucket::Tombstone => {}
                IndexBucket::Occupied(slot_idx) => {
                    let entry = &self.slots[slot_idx];
                    if entry.live && entry.key == key {
                        return Some(slot_idx);
                    }
                }
            }
            pos = (pos + 1) & mask;
        }
    }

    pub(super) fn insert_entry(
        &mut self,
        key: RetainedKey,
        handle: HandleId,
        cost: u64,
        safety: PortSafety,
    ) -> usize {
        let entry = PoolEntry {
            live: true,
            key,
            handle,
            last_dyn_digest: [0u8; 32],
            has_patched: false,
            resource_cost: cost,
            safety,
            links: [LruLink::default(); 2],
        };
        let slot_idx = if let Some(idx) = self.free_slots.pop() {
            self.slots[idx] = entry;
            idx
        } else {
            let idx = self.slots.len();
            self.slots.push(entry);
            idx
        };
        self.live_entries += 1;
        self.used_resources = self.used_resources.saturating_add(cost);
        self.link_head(LIST_GLOBAL, slot_idx);
        if safety == PortSafety::Untrusted {
            self.untrusted_count += 1;
            self.untrusted_resources = self.untrusted_resources.saturating_add(cost);
            self.link_head(LIST_UNTRUSTED, slot_idx);
        }
        self.index_insert(key, slot_idx);
        slot_idx
    }

    pub(super) fn remove_slot(&mut self, slot_idx: usize) -> HandleId {
        let key = self.slots[slot_idx].key;
        let handle = self.slots[slot_idx].handle;
        let cost = self.slots[slot_idx].resource_cost;
        let safety = self.slots[slot_idx].safety;
        self.unlink(LIST_GLOBAL, slot_idx);
        if safety == PortSafety::Untrusted {
            self.unlink(LIST_UNTRUSTED, slot_idx);
            self.untrusted_count = self.untrusted_count.saturating_sub(1);
            self.untrusted_resources = self.untrusted_resources.saturating_sub(cost);
        }
        self.index_remove(key, slot_idx);
        self.slots[slot_idx].live = false;
        self.free_slots.push(slot_idx);
        self.live_entries = self.live_entries.saturating_sub(1);
        self.used_resources = self.used_resources.saturating_sub(cost);
        handle
    }

    pub(super) fn promote_to_mru(&mut self, slot_idx: usize) {
        if self.heads[LIST_GLOBAL] != Some(slot_idx) {
            self.unlink(LIST_GLOBAL, slot_idx);
            self.link_head(LIST_GLOBAL, slot_idx);
        }
        if self.slots[slot_idx].safety == PortSafety::Untrusted
            && self.heads[LIST_UNTRUSTED] != Some(slot_idx)
        {
            self.unlink(LIST_UNTRUSTED, slot_idx);
            self.link_head(LIST_UNTRUSTED, slot_idx);
        }
    }

    fn index_insert(&mut self, key: RetainedKey, slot_idx: usize) {
        if (self.dirty_buckets + 1) * 2 >= self.index.len() {
            let new_cap = self
                .live_entries
                .saturating_mul(4)
                .max(16)
                .next_power_of_two();
            self.rehash(new_cap);
            return;
        }
        let mask = self.index.len() - 1;
        let mut pos = (key.table_hash() as usize) & mask;
        loop {
            match self.index[pos] {
                IndexBucket::Empty => {
                    self.index[pos] = IndexBucket::Occupied(slot_idx);
                    self.dirty_buckets += 1;
                    return;
                }
                IndexBucket::Tombstone => {
                    self.index[pos] = IndexBucket::Occupied(slot_idx);
                    return;
                }
                IndexBucket::Occupied(_) => pos = (pos + 1) & mask,
            }
        }
    }

    fn index_remove(&mut self, key: RetainedKey, slot_idx: usize) {
        let mask = self.index.len() - 1;
        let mut pos = (key.table_hash() as usize) & mask;
        loop {
            match self.index[pos] {
                IndexBucket::Occupied(idx) if idx == slot_idx => {
                    self.index[pos] = IndexBucket::Tombstone;
                    return;
                }
                IndexBucket::Empty => return,
                IndexBucket::Tombstone | IndexBucket::Occupied(_) => pos = (pos + 1) & mask,
            }
        }
    }

    fn rehash(&mut self, new_cap: usize) {
        let mut new_index = vec![IndexBucket::Empty; new_cap];
        let mask = new_cap - 1;
        let mut placed = 0usize;
        for (slot_idx, entry) in self.slots.iter().enumerate() {
            if entry.live {
                let mut pos = (entry.key.table_hash() as usize) & mask;
                while matches!(new_index[pos], IndexBucket::Occupied(_)) {
                    pos = (pos + 1) & mask;
                }
                new_index[pos] = IndexBucket::Occupied(slot_idx);
                placed += 1;
            }
        }
        self.index = new_index;
        self.dirty_buckets = placed;
    }

    fn link_head(&mut self, list: usize, slot_idx: usize) {
        let old_head = self.heads[list];
        self.slots[slot_idx].links[list] = LruLink {
            prev: None,
            next: old_head,
        };
        if let Some(h) = old_head {
            self.slots[h].links[list].prev = Some(slot_idx);
        } else {
            self.tails[list] = Some(slot_idx);
        }
        self.heads[list] = Some(slot_idx);
    }

    fn unlink(&mut self, list: usize, slot_idx: usize) {
        let prev = self.slots[slot_idx].links[list].prev.take();
        let next = self.slots[slot_idx].links[list].next.take();
        match prev {
            Some(p) => self.slots[p].links[list].next = next,
            None => self.heads[list] = next,
        }
        match next {
            Some(n) => self.slots[n].links[list].prev = prev,
            None => self.tails[list] = prev,
        }
    }
}
