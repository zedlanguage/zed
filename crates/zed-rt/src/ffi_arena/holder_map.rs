//! Deterministic `O(1)` open-addressed holder-index map with backward-shift
//! deletion for [`super::dlpack_registry::HeldTensorRegistry`].
//!
//! Avoids `std::collections::HashMap` (randomized SipHash) while supporting
//! arbitrary `u64` holder IDs (including `0`) with zero tombstones so repeated
//! multi-holder insert/remove sequences remain strictly `O(1)` amortized.

#![forbid(unsafe_code)]

/// Head pointer and active count for one holder's intrusive LIFO capsule list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct HolderEntry {
    pub(super) head: u32,
    pub(super) count: u32,
}

#[derive(Clone, Copy, Debug)]
struct Bucket {
    occupied: bool,
    key: u64,
    val: HolderEntry,
}

impl Bucket {
    const EMPTY: Self = Self {
        occupied: false,
        key: 0,
        val: HolderEntry { head: 0, count: 0 },
    };
}

/// Deterministic `O(1)` linear-probing table mapping `holder_id: u64` to [`HolderEntry`].
#[derive(Clone, Debug, Default)]
pub(super) struct HolderMap {
    buckets: Vec<Bucket>,
    len: usize,
}

impl HolderMap {
    pub(super) const fn new() -> Self {
        Self {
            buckets: Vec::new(),
            len: 0,
        }
    }

    #[inline]
    fn slot(key: u64, mask: usize) -> usize {
        ((key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32) as usize) & mask
    }

    pub(super) fn get(&self, key: u64) -> Option<HolderEntry> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut idx = Self::slot(key, mask);
        loop {
            let b = self.buckets[idx];
            if !b.occupied {
                return None;
            }
            if b.key == key {
                return Some(b.val);
            }
            idx = (idx + 1) & mask;
        }
    }

    pub(super) fn insert(&mut self, key: u64, val: HolderEntry) {
        if self.buckets.is_empty() {
            self.grow(16);
        } else if (self.len + 1) * 10 >= self.buckets.len() * 7 {
            self.grow(self.buckets.len() * 2);
        }
        let mask = self.buckets.len() - 1;
        let mut idx = Self::slot(key, mask);
        loop {
            let b = &mut self.buckets[idx];
            if !b.occupied {
                *b = Bucket {
                    occupied: true,
                    key,
                    val,
                };
                self.len += 1;
                return;
            }
            if b.key == key {
                b.val = val;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }

    pub(super) fn remove(&mut self, key: u64) -> Option<HolderEntry> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut idx = Self::slot(key, mask);
        loop {
            let b = self.buckets[idx];
            if !b.occupied {
                return None;
            }
            if b.key == key {
                let removed = b.val;
                self.backward_shift_delete(idx, mask);
                self.len -= 1;
                return Some(removed);
            }
            idx = (idx + 1) & mask;
        }
    }

    fn backward_shift_delete(&mut self, mut hole: usize, mask: usize) {
        let mut cur = (hole + 1) & mask;
        while self.buckets[cur].occupied {
            let ideal = Self::slot(self.buckets[cur].key, mask);
            let dist_cur = cur.wrapping_sub(ideal) & mask;
            let dist_hole = cur.wrapping_sub(hole) & mask;
            if dist_cur >= dist_hole {
                self.buckets[hole] = self.buckets[cur];
                hole = cur;
            }
            cur = (cur + 1) & mask;
        }
        self.buckets[hole] = Bucket::EMPTY;
    }

    fn grow(&mut self, new_cap: usize) {
        let old = std::mem::replace(&mut self.buckets, vec![Bucket::EMPTY; new_cap]);
        let mask = new_cap - 1;
        for b in old {
            if b.occupied {
                let mut idx = Self::slot(b.key, mask);
                while self.buckets[idx].occupied {
                    idx = (idx + 1) & mask;
                }
                self.buckets[idx] = b;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn holder_map_handles_zero_collisions_growth_and_backward_shift() {
        let mut m = HolderMap::new();
        assert_eq!(m.get(0), None);
        assert_eq!(m.remove(0), None);
        // Insert 64 keys including 0 and u64::MAX to trigger multiple growths + collisions.
        for k in 0..64u64 {
            let key = if k == 63 { u64::MAX } else { k };
            m.insert(
                key,
                HolderEntry {
                    head: k as u32,
                    count: 1,
                },
            );
        }
        // Overwrite existing entry.
        m.insert(0, HolderEntry { head: 99, count: 2 });
        assert_eq!(m.get(0), Some(HolderEntry { head: 99, count: 2 }));
        assert_eq!(m.get(9999), None);
        assert_eq!(m.remove(9999), None);

        // Delete every even key and verify odd keys remain reachable across backward shifts.
        for k in (0..62u64).step_by(2) {
            assert!(m.remove(k).is_some());
            assert_eq!(m.get(k), None);
        }
        for k in (1..63u64).step_by(2) {
            assert_eq!(
                m.get(k),
                Some(HolderEntry {
                    head: k as u32,
                    count: 1,
                })
            );
        }
        assert_eq!(m.remove(u64::MAX), Some(HolderEntry { head: 63, count: 1 }));
    }
}
