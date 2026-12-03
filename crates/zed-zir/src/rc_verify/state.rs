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
}

impl VerifyState {
    pub(super) fn new(v_count: usize) -> Self {
        Self {
            borrowed: vec![false; v_count],
            owned: vec![0u32; v_count],
            residual_mask: vec![None; v_count],
            step_taken_field: None,
            touched: Vec::new(),
        }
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
