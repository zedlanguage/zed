//! Reusable `O(1)` stamped per-step tally scratch buffer for [`super::plan_module_rc`].

use zed_ds::{BitSet, Id};

use crate::ir::ValueId;
use crate::rc_plan::OwnershipMode;

pub(super) struct RegionInsertScratch {
    stamp: Vec<u64>,
    cur_stamp: u64,
    moved_stamp: Vec<u64>,
    pub(super) owned_cnt: Vec<u32>,
    pub(super) borrow_cnt: Vec<u32>,
    pub(super) used_vals: Vec<ValueId>,
    pub(super) was_duped: BitSet,
}

impl RegionInsertScratch {
    pub(super) fn new(v_count: usize) -> Self {
        Self {
            stamp: vec![0u64; v_count],
            cur_stamp: 0,
            moved_stamp: vec![0u64; v_count],
            owned_cnt: vec![0u32; v_count],
            borrow_cnt: vec![0u32; v_count],
            used_vals: Vec::new(),
            was_duped: BitSet::with_capacity(v_count),
        }
    }

    pub(super) fn begin_step(&mut self) {
        self.cur_stamp += 1;
        self.used_vals.clear();
    }

    pub(super) fn mark_moved(&mut self, moved: &[ValueId]) {
        let cur = self.cur_stamp;
        for &vid in moved {
            if let Some(slot) = self.moved_stamp.get_mut(vid.index()) {
                *slot = cur;
            }
        }
    }

    pub(super) fn is_moved(&self, vid: ValueId) -> bool {
        self.moved_stamp.get(vid.index()).copied() == Some(self.cur_stamp)
    }

    pub(super) fn tally(&mut self, vid: ValueId, mode: OwnershipMode) {
        let idx = vid.index();
        if self.stamp[idx] != self.cur_stamp {
            self.stamp[idx] = self.cur_stamp;
            self.owned_cnt[idx] = 0;
            self.borrow_cnt[idx] = 0;
            self.used_vals.push(vid);
        }
        match mode {
            OwnershipMode::Owned => self.owned_cnt[idx] = self.owned_cnt[idx].saturating_add(1),
            OwnershipMode::Borrowed => {
                self.borrow_cnt[idx] = self.borrow_cnt[idx].saturating_add(1);
            }
        }
    }
}
