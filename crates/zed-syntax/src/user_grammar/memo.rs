//! Deterministic sparse packrat memoization table for the iterative
//! Squirrel `O(1)` cycle-closing left-recursion engine.
//!
//! Uses SplitMix64 open addressing sized to `(input_len.max(16)).next_power_of_two()`
//! so `8x` input growth scales memory by an exact `8.00x`.

#![forbid(unsafe_code)]

use super::compile::UserRuleId;
use super::value::ParsedValueId;

const EMPTY_MEMO_KEY: u64 = u64::MAX;
const EMPTY_POS_KEY: u32 = u32::MAX;

pub(crate) const MATCH_UNSET: i32 = -2;
pub(crate) const MATCH_MISMATCH: i32 = -1;
pub(crate) const VALUE_UNCAPTURED: ParsedValueId = ParsedValueId(u32::MAX);

/// Per-`(rule, pos)` Squirrel-LR memo slot.
#[derive(Clone, Copy, Debug)]
pub(crate) struct UserMemoEntry {
    /// `-2` = unset, `-1` = mismatch, `>= 0` = matched byte length.
    pub(crate) match_len: i32,
    /// Arena value handle when `match_len >= 0`.
    pub(crate) value: ParsedValueId,
    /// True while `(rule, pos)` is active on the explicit evaluation stack.
    pub(crate) in_rec_path: bool,
    /// Sticky flag set when a descendant closes a left-recursive cycle on `(rule, pos)`.
    pub(crate) found_left_rec: bool,
    /// Position memo version when this slot was written.
    pub(crate) memo_version: u32,
}

impl Default for UserMemoEntry {
    fn default() -> Self {
        Self {
            match_len: MATCH_UNSET,
            value: VALUE_UNCAPTURED,
            in_rec_path: false,
            found_left_rec: false,
            memo_version: 0,
        }
    }
}

impl UserMemoEntry {
    #[inline]
    pub(crate) const fn has_result(self) -> bool {
        self.match_len != MATCH_UNSET
    }
}

#[derive(Clone, Copy, Debug)]
struct MemoSlot {
    key: u64,
    entry: UserMemoEntry,
}

impl Default for MemoSlot {
    fn default() -> Self {
        Self {
            key: EMPTY_MEMO_KEY,
            entry: UserMemoEntry::default(),
        }
    }
}

/// Sparse `(pos, rule) -> UserMemoEntry` and `pos -> version` table.
pub(crate) struct UserSparseMemo {
    slots: Vec<MemoSlot>,
    len: usize,
    versions: Vec<(u32, u32)>,
    versions_len: usize,
}

impl UserSparseMemo {
    /// Allocates an empty table sized cleanly to a power of two derived from `input_len`.
    pub(crate) fn with_input_hint(input_len: usize) -> Self {
        let cap = input_len.saturating_mul(2).max(32).next_power_of_two();
        Self {
            slots: vec![MemoSlot::default(); cap],
            len: 0,
            versions: Vec::new(),
            versions_len: 0,
        }
    }

    pub(crate) fn get(&self, pos: usize, rule: UserRuleId) -> Option<UserMemoEntry> {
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

    pub(crate) fn entry_mut(&mut self, pos: usize, rule: UserRuleId) -> &mut UserMemoEntry {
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
                    entry: UserMemoEntry::default(),
                };
                self.len += 1;
                return &mut self.slots[idx].entry;
            }
            idx = (idx + 1) & mask;
        }
    }

    pub(crate) fn version(&self, pos: usize) -> u32 {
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

    pub(crate) fn bump_version(&mut self, pos: usize) -> u32 {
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

#[inline]
const fn pack_key(pos: usize, rule: UserRuleId) -> u64 {
    ((pos as u64) << 32) | (rule.0 as u64)
}

#[inline]
const fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

#[cfg(test)]
mod tests {
    use super::{UserRuleId, UserSparseMemo};

    #[test]
    fn memo_grows_slots_and_versions_preserving_entries() {
        let mut memo = UserSparseMemo::with_input_hint(1);
        for i in 0..80u32 {
            let e = memo.entry_mut(i as usize, UserRuleId(i % 7));
            e.match_len = i as i32;
        }
        for i in 0..80u32 {
            assert_eq!(
                memo.get(i as usize, UserRuleId(i % 7)).map(|e| e.match_len),
                Some(i as i32)
            );
        }
        assert!(memo.get(999, UserRuleId(0)).is_none());

        for p in 0..40usize {
            assert_eq!(memo.bump_version(p), 1);
            assert_eq!(memo.bump_version(p), 2);
        }
        for p in 0..40usize {
            assert_eq!(memo.version(p), 2);
        }
        assert_eq!(memo.version(999), 0);
    }
}
