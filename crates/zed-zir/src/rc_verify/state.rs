//! Per-region reusable ownership-accounting state for [`crate::rc_verify`].

use zed_ds::Id;

use crate::ir::ValueId;

/// Sparse-reset per-region ownership state reused across all regions in `O(V + E)`.
pub(crate) struct VerifyState {
    pub(crate) borrowed: Vec<bool>,
    pub(crate) owned: Vec<u32>,
    pub(crate) residual_mask: Vec<Option<u64>>,
    pub(crate) step_taken_field: Option<(ValueId, u64)>,
    pub(super) touched: Vec<ValueId>,
    moved_stamp: Vec<u64>,
    cur_moved: u64,
}

impl VerifyState {
    pub(super) fn new(v_count: usize) -> Self {
        Self {
            borrowed: vec![false; v_count],
            owned: vec![0u32; v_count],
            residual_mask: vec![None; v_count],
            step_taken_field: None,
            touched: Vec::new(),
            moved_stamp: vec![0u64; v_count],
            cur_moved: 0,
        }
    }

    pub(super) fn stamp_moved(&mut self, moved: &[ValueId]) {
        self.cur_moved += 1;
        let mark = self.cur_moved;
        for &vid in moved {
            if let Some(slot) = self.moved_stamp.get_mut(vid.index()) {
                *slot = mark;
            }
        }
    }

    pub(super) fn is_moved(&self, vid: ValueId) -> bool {
        self.moved_stamp.get(vid.index()).copied() == Some(self.cur_moved) && self.cur_moved != 0
    }

    fn touch(&mut self, vid: ValueId) {
        let idx = vid.index();
        if !self.borrowed[idx] && self.owned[idx] == 0 && self.residual_mask[idx].is_none() {
            self.touched.push(vid);
        }
    }

    pub(super) fn set_borrowed(&mut self, vid: ValueId) {
        self.touch(vid);
        self.borrowed[vid.index()] = true;
    }

    pub(crate) fn give_owned(&mut self, vid: ValueId) {
        self.touch(vid);
        self.owned[vid.index()] = self.owned[vid.index()].saturating_add(1);
    }

    pub(crate) fn set_residual(&mut self, vid: ValueId, mask: Option<u64>) {
        if mask.is_some() {
            self.touch(vid);
        }
        self.residual_mask[vid.index()] = mask;
    }

    pub(super) fn reset(&mut self) {
        for v in self.touched.drain(..) {
            self.borrowed[v.index()] = false;
            self.owned[v.index()] = 0;
            self.residual_mask[v.index()] = None;
        }
        self.step_taken_field = None;
    }
}
