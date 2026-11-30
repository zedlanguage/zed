//! Deterministic `O(visited)` sparse packrat memo table for the PEG engine.
//!
//! Uses flat open-addressed power-of-two tables with SplitMix64 key mixing
//! (deterministic probing, zero dense `rules * input.len()` upfront allocation,
//! and `O(1)` amortized lookup).

use super::compile::RuleId;
use super::engine::MemoEntry;

const EMPTY_MEMO_KEY: u64 = u64::MAX;
const EMPTY_POS_KEY: u32 = u32::MAX;

#[derive(Clone, Copy, Debug)]
struct MemoSlot {
    key: u64,
    entry: MemoEntry,
}

impl Default for MemoSlot {
    fn default() -> Self {
        Self {
            key: EMPTY_MEMO_KEY,
            entry: MemoEntry::default(),
        }
    }
}

/// Sparse `(pos, rule) -> MemoEntry` table plus sparse `pos -> version` table.
pub(super) struct SparseMemo {
    slots: Vec<MemoSlot>,
    len: usize,
    versions: Vec<(u32, u32)>,
    versions_len: usize,
}

impl SparseMemo {
    pub(super) fn new() -> Self {
        Self {
            slots: vec![MemoSlot::default(); 64],
            len: 0,
            versions: Vec::new(),
            versions_len: 0,
        }
    }

    pub(super) fn get(&self, pos: usize, rule: RuleId) -> Option<MemoEntry> {
        let key = pack_key(pos, rule);
        let mask = self.slots.len() - 1;
        let mut idx = (mix64(key) as usize) & mask;
        loop {
            let slot = self.slots[idx];
            if slot.key == key {
                return Some(slot.entry);
            }
            if slot.key == EMPTY_MEMO_KEY {
                return None;
            }
            idx = (idx + 1) & mask;
        }
    }

    pub(super) fn entry_mut(&mut self, pos: usize, rule: RuleId) -> &mut MemoEntry {
        if (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow_slots();
        }
        let key = pack_key(pos, rule);
        let mask = self.slots.len() - 1;
        let mut idx = (mix64(key) as usize) & mask;
        loop {
            let k = self.slots[idx].key;
            if k == key {
                return &mut self.slots[idx].entry;
            }
            if k == EMPTY_MEMO_KEY {
                self.slots[idx] = MemoSlot {
                    key,
                    entry: MemoEntry::default(),
                };
                self.len += 1;
                return &mut self.slots[idx].entry;
            }
            idx = (idx + 1) & mask;
        }
    }

    pub(super) fn version(&self, pos: usize) -> u32 {
        if self.versions_len == 0 {
            return 0;
        }
        let key = pos as u32;
        let mask = self.versions.len() - 1;
        let mut idx = (mix64(u64::from(key)) as usize) & mask;
        loop {
            let (k, v) = self.versions[idx];
            if k == key {
                return v;
            }
            if k == EMPTY_POS_KEY {
                return 0;
            }
            idx = (idx + 1) & mask;
        }
    }

    pub(super) fn bump_version(&mut self, pos: usize) -> u32 {
        if self.versions.is_empty() {
            self.versions = vec![(EMPTY_POS_KEY, 0); 16];
        } else if (self.versions_len + 1) * 10 >= self.versions.len() * 7 {
            self.grow_versions();
        }
        let key = pos as u32;
        let mask = self.versions.len() - 1;
        let mut idx = (mix64(u64::from(key)) as usize) & mask;
        loop {
            let (k, v) = self.versions[idx];
            if k == key {
                let next = v.wrapping_add(1);
                self.versions[idx].1 = next;
                return next;
            }
            if k == EMPTY_POS_KEY {
                self.versions[idx] = (key, 1);
                self.versions_len += 1;
                return 1;
            }
            idx = (idx + 1) & mask;
        }
    }

    fn grow_slots(&mut self) {
        let new_cap = self.slots.len() * 2;
        let mask = new_cap - 1;
        let mut next = vec![MemoSlot::default(); new_cap];
        for slot in &self.slots {
            if slot.key == EMPTY_MEMO_KEY {
                continue;
            }
            let mut idx = (mix64(slot.key) as usize) & mask;
            while next[idx].key != EMPTY_MEMO_KEY {
                idx = (idx + 1) & mask;
            }
            next[idx] = *slot;
        }
        self.slots = next;
    }

    fn grow_versions(&mut self) {
        let new_cap = self.versions.len() * 2;
        let mask = new_cap - 1;
        let mut next = vec![(EMPTY_POS_KEY, 0); new_cap];
        for &(k, v) in &self.versions {
            if k == EMPTY_POS_KEY {
                continue;
            }
            let mut idx = (mix64(u64::from(k)) as usize) & mask;
            while next[idx].0 != EMPTY_POS_KEY {
                idx = (idx + 1) & mask;
            }
            next[idx] = (k, v);
        }
        self.versions = next;
    }
}

const fn pack_key(pos: usize, rule: RuleId) -> u64 {
    ((pos as u64) << 32) | (rule.0 as u64)
}

const fn mix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}
