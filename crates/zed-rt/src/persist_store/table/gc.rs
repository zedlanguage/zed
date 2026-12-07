//! Iterative `O(H)` MVCC history pruning and amortized tombstone compaction
//! under overlapping transactions.

#![forbid(unsafe_code)]

use super::{HistoryEntry, NO_PREV, VersionedTable};

pub(super) const MIN_HISTORY_GC: usize = 4;
pub(super) const MIN_TOMBSTONE_GC: usize = 64;

impl VersionedTable {
    /// Iteratively prunes MVCC undo-history entries strictly unreachable by any
    /// active transaction with `base_gen >= oldest_base` in one `O(H)` pass
    /// without cloning retained [`crate::store_schema::StoreRow`] payloads.
    pub(crate) fn prune_history_below(&mut self, oldest_base: u64) {
        let mut old_history = std::mem::take(&mut self.history);
        let old_keys = std::mem::take(&mut self.history_keys);
        let mut slot_chain: Vec<usize> = Vec::new();

        for key in old_keys {
            if let Some(slot) = self.rows.get_mut(&key) {
                if slot.write_gen <= oldest_base {
                    slot.prev_idx = NO_PREV;
                    continue;
                }
                slot_chain.clear();
                let mut cur = slot.prev_idx;
                while cur != NO_PREV {
                    let idx = cur as usize;
                    slot_chain.push(idx);
                    let entry = &old_history[idx];
                    if entry.write_gen <= oldest_base {
                        break;
                    }
                    cur = entry.prev_idx;
                }
                let mut prev = NO_PREV;
                for &old_idx in slot_chain.iter().rev() {
                    let entry = &mut old_history[old_idx];
                    let new_idx = self.history.len() as u32;
                    self.history.push(HistoryEntry {
                        row: entry.row.take(),
                        write_gen: entry.write_gen,
                        prev_idx: prev,
                    });
                    prev = new_idx;
                }
                slot.prev_idx = prev;
                self.history_keys.push(key);
            }
        }
        self.next_history_gc = self.history.len().saturating_mul(2).max(MIN_HISTORY_GC);
    }

    /// Removes delete tombstones with zero retained history whose `write_gen`
    /// is at or below `oldest_base`, preserving MVCC reads and write-conflict
    /// detection for all active transactions (`base_gen >= oldest_base`).
    fn compact_tombstones_below(&mut self, oldest_base: u64) {
        self.rows.retain(|_, slot| {
            slot.current.is_some() || slot.prev_idx != NO_PREV || slot.write_gen > oldest_base
        });
        self.next_tombstone_gc = self
            .tombstone_count()
            .saturating_mul(2)
            .max(MIN_TOMBSTONE_GC);
    }

    fn tombstone_gc_threshold(&self) -> usize {
        self.live_row_count()
            .saturating_add(MIN_TOMBSTONE_GC)
            .max(self.next_tombstone_gc)
    }

    /// Runs zero-alloc idle history reclamation plus thresholded tombstone
    /// compaction when zero transactions remain active.
    pub(crate) fn reclaim_idle(&mut self) {
        self.reclaim_history_zero_alloc();
        self.next_history_gc = MIN_HISTORY_GC;
        if self.tombstone_count() > self.tombstone_gc_threshold() {
            self.compact_tombstones();
            self.next_tombstone_gc = self
                .tombstone_count()
                .saturating_mul(2)
                .max(MIN_TOMBSTONE_GC);
        }
    }

    /// Amortized post-commit GC: reclaims everything when idle, or prunes
    /// history/tombstones strictly older than `oldest_active_base` using
    /// doubling watermarks so overlapping pipelines stay bounded in `O(1)`
    /// amortized time even under long-lived snapshot holders.
    pub(crate) fn maybe_gc_after_commit(&mut self, oldest_active_base: Option<u64>) {
        match oldest_active_base {
            None => self.reclaim_idle(),
            Some(oldest_base) => {
                if self.history.len() > self.next_history_gc {
                    self.prune_history_below(oldest_base);
                }
                if self.tombstone_count() > self.tombstone_gc_threshold() {
                    self.compact_tombstones_below(oldest_base);
                }
            }
        }
    }
}
