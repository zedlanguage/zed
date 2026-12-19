//! Perceus [`RcOp`] abstract-state transitions (`Dup`, `Drop`, `TryReuse`,
//! `DismantleTake`, `Restitute`) backing [`crate::memory_plan_eval`].

#![forbid(unsafe_code)]

use zed_ds::Id;

use crate::ir::{RegionId, ValueId};
use crate::memory_plan::StaticCard;
use crate::memory_plan_eval::Analyzer;
use crate::memory_plan_ops::LiveState;
use crate::rc_borrow::value_needs_rc;
use crate::rc_model::RcOp;

impl Analyzer<'_> {
    pub(crate) fn apply_rc_ops(
        &mut self,
        rid: RegionId,
        ops: &[RcOp],
        uniq_drop_mask: &mut u64,
        shared_drop_mask: &mut u64,
        in_par: bool,
        in_theta: bool,
    ) {
        for (idx, &op) in ops.iter().enumerate() {
            match op {
                RcOp::Dup(v) => self.apply_dup(v),
                RcOp::Drop(v) => self.apply_drop(
                    rid,
                    v,
                    idx,
                    uniq_drop_mask,
                    shared_drop_mask,
                    in_par,
                    in_theta,
                ),
                RcOp::TryReuse { from, .. } | RcOp::DropResidual { agg: from, .. } => {
                    let mut st = self
                        .live
                        .get(from.index())
                        .copied()
                        .unwrap_or(LiveState::dynamic());
                    let outer_loop = self.is_outer_in_theta(from, rid, in_theta);
                    if !in_par && !outer_loop && st.is_provably_unique() {
                        st.local_handles = 0;
                        st.exact_rc = 0;
                        st.linearly_consumed_locally = true;
                        if from.index() < self.branch_consumed.len() {
                            self.branch_consumed[from.index()] = true;
                        }
                    } else {
                        st.local_handles = 0;
                        st.exact_rc = 0;
                        st.escaped = true;
                        st.card = StaticCard::Dynamic;
                        self.stack_disqualified.insert(from.index());
                    }
                    self.write_live(from, st);
                }
                RcOp::DismantleTake { dst, .. } => {
                    if value_needs_rc(self.module, dst) {
                        self.define_val(dst, LiveState::dynamic());
                        self.stack_disqualified.insert(dst.index());
                    }
                }
                RcOp::Restitute { value, .. } => {
                    self.stack_disqualified.insert(value.index());
                    let mut st = self
                        .live
                        .get(value.index())
                        .copied()
                        .unwrap_or(LiveState::dynamic());
                    st.escaped = true;
                    st.exact_rc = 0;
                    st.card = StaticCard::Dynamic;
                    self.write_live(value, st);
                }
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "tracks exact refcount state transition for a scheduled RcOp::Drop"
    )]
    fn apply_drop(
        &mut self,
        rid: RegionId,
        v: ValueId,
        idx: usize,
        uniq_drop_mask: &mut u64,
        shared_drop_mask: &mut u64,
        in_par: bool,
        in_theta: bool,
    ) {
        let mut st = self
            .live
            .get(v.index())
            .copied()
            .unwrap_or(LiveState::dynamic());
        let outer_loop = self.is_outer_in_theta(v, rid, in_theta);
        if idx < 64 && !in_par && !outer_loop && st.is_provably_unique() {
            *uniq_drop_mask |= 1u64 << idx;
            st.local_handles = 0;
            st.exact_rc = 0;
            st.linearly_consumed_locally = true;
            if v.index() < self.branch_consumed.len() {
                self.branch_consumed[v.index()] = true;
            }
        } else if idx < 64 && !in_par && !outer_loop && st.is_provably_non_immortal_shared() {
            *shared_drop_mask |= 1u64 << idx;
            st.local_handles = st.local_handles.saturating_sub(1);
            st.exact_rc -= 1;
            st.card = if st.exact_rc == 1 {
                StaticCard::Unique
            } else {
                StaticCard::KnownShared
            };
            self.stack_disqualified.insert(v.index());
        } else {
            st.local_handles = st.local_handles.saturating_sub(1);
            st.exact_rc = 0;
            st.escaped = true;
            st.card = StaticCard::Dynamic;
            self.stack_disqualified.insert(v.index());
        }
        self.write_live(v, st);
    }

    fn apply_dup(&mut self, v: ValueId) {
        let mut st = self
            .live
            .get(v.index())
            .copied()
            .unwrap_or(LiveState::dynamic());
        self.stack_disqualified.insert(v.index());
        st.local_handles = st.local_handles.saturating_add(1);
        if !st.escaped && st.exact_rc >= 1 {
            st.exact_rc = st.exact_rc.saturating_add(1);
            st.card = StaticCard::KnownShared;
        } else {
            st.exact_rc = 0;
            st.card = StaticCard::KnownShared;
            st.escaped = true;
        }
        self.write_live(v, st);
    }

    pub(crate) fn widen_theta_cards(&self, body: RegionId, cards: &mut [StaticCard]) {
        if let Some(reg) = self.module.regions.get(body) {
            for (i, c) in cards.iter_mut().enumerate() {
                if reg
                    .params
                    .get(i)
                    .is_none_or(|&p| value_needs_rc(self.module, p))
                {
                    *c = StaticCard::Dynamic;
                }
            }
        }
    }

    pub(crate) fn run_theta_fixpoint(
        &mut self,
        body: RegionId,
        converged: &mut Vec<StaticCard>,
        touched: &mut Vec<usize>,
        in_par: bool,
        in_crypto: bool,
    ) -> Vec<StaticCard> {
        const MAX_EXACT_THETA_DEPTH: u32 = 3;
        let deep = self.theta_depth >= MAX_EXACT_THETA_DEPTH;
        if deep {
            self.widen_theta_cards(body, converged);
        }
        let max_iters = if deep { 1 } else { 3 };
        let mut pass2 = Vec::new();
        self.theta_depth += 1;
        for iter in 0..max_iters {
            if iter == 2 {
                self.widen_theta_cards(body, converged);
            }
            let mark = self.undo.len();
            pass2 = self.eval_region(body, converged, in_par, in_crypto, true);
            self.rollback(mark, touched, body);
            if deep || iter == 2 {
                break;
            }
            let next: Vec<StaticCard> = converged
                .iter()
                .enumerate()
                .map(|(i, &ic)| ic.join(pass2.get(1 + i).copied().unwrap_or(StaticCard::Dynamic)))
                .collect();
            if next == *converged {
                break;
            }
            *converged = next;
        }
        self.theta_depth -= 1;
        pass2
    }
}
