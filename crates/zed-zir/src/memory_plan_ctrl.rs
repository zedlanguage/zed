//! Control-flow (`Gamma`, `Theta`, `ElseHandle`, `ParFork`, `Apply`) output
//! evaluation and placement finalization backing [`crate::memory_plan_eval`].

#![forbid(unsafe_code)]

use zed_ds::Id;

use crate::ir::{ApplyTarget, IdSpan, NodeKind, RegionId, ValueId};
use crate::memory_plan::classify::{
    allows_branch_drop_stack_local, is_fresh_unique_node_output, is_stack_local_eligible_node,
    propagate_reuse_stack_disqualifications,
};
use crate::memory_plan::{StaticCard, StaticMemoryPlan, StaticMemoryPlanStats, StaticPlacement};
use crate::memory_plan_eval::Analyzer;
use crate::memory_plan_ops::{
    LiveState, record_call_site_cards, state_from_joined_card, vec_to_dense,
};
use crate::rc_borrow::value_needs_rc;

impl Analyzer<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches RVSDG node output evaluation with enclosing region and isolation flags"
    )]
    pub(crate) fn eval_node_outputs(
        &mut self,
        rid: RegionId,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[ValueId],
        in_cards: &[StaticCard],
        cow_slot0_unique: bool,
        in_par: bool,
        in_crypto: bool,
        in_theta: bool,
    ) {
        match kind {
            NodeKind::Const(_) => self.eval_const_outputs(outs),
            NodeKind::Prim(op) => {
                self.eval_prim_outputs(rid, op, ins, outs, cow_slot0_unique, in_par, in_crypto);
            }
            NodeKind::Lambda { body, .. } => {
                self.eval_lambda_outputs(rid, body, outs, in_par, in_crypto);
            }
            NodeKind::Apply { target } => self.eval_apply_outputs(target, in_cards, outs, in_par),
            NodeKind::Gamma { branches } => {
                let fwd = if in_cards.len() > 1 {
                    &in_cards[1..]
                } else {
                    &[]
                };
                self.eval_gamma_outputs(branches, fwd, outs, in_par, in_crypto, in_theta);
            }
            NodeKind::Theta { body } => {
                self.eval_theta_outputs(rid, body, ins, in_cards, outs, in_par, in_crypto);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                self.eval_else_outputs(
                    body,
                    arms,
                    default_arm,
                    in_cards,
                    outs,
                    in_par,
                    in_crypto,
                    in_theta,
                );
            }
            NodeKind::ParBool { branches, .. }
            | NodeKind::ParFork { branches, .. }
            | NodeKind::DagSchedule {
                chunks: branches, ..
            } => self.eval_par_outputs(branches, outs, in_crypto),
            NodeKind::PortCall { .. } | NodeKind::Return => self.set_outputs_dynamic(outs),
            NodeKind::LoadParam { index } => self.eval_load_param_outputs(rid, index, outs),
        }
    }

    fn eval_const_outputs(&mut self, outs: &[ValueId]) {
        for &ov in outs {
            if value_needs_rc(self.module, ov) {
                self.define_val(ov, LiveState::known_shared());
                self.stack_disqualified.insert(ov.index());
            } else {
                self.define_val(ov, LiveState::scalar());
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "evaluates primitive node outputs with input operands and isolation flags"
    )]
    fn eval_prim_outputs(
        &mut self,
        rid: RegionId,
        op: crate::ir::PrimOp,
        ins: &[ValueId],
        outs: &[ValueId],
        cow_slot0_unique: bool,
        in_par: bool,
        in_crypto: bool,
    ) {
        let kind = NodeKind::Prim(op);
        let fresh_uniq = !in_par && is_fresh_unique_node_output(self.module, kind, ins, outs);
        let fresh_stack =
            fresh_uniq && !in_crypto && is_stack_local_eligible_node(self.module, kind, ins, outs);
        for (idx, &ov) in outs.iter().enumerate() {
            if !value_needs_rc(self.module, ov) {
                self.define_val(ov, LiveState::scalar());
            } else if idx == 0 && (fresh_uniq || cow_slot0_unique) {
                self.define_val(ov, LiveState::unique(Some(rid), fresh_stack));
                if !fresh_stack {
                    self.stack_disqualified.insert(ov.index());
                }
            } else {
                self.define_val(ov, LiveState::dynamic());
                self.stack_disqualified.insert(ov.index());
            }
        }
    }

    fn eval_lambda_outputs(
        &mut self,
        rid: RegionId,
        body: RegionId,
        outs: &[ValueId],
        in_par: bool,
        in_crypto: bool,
    ) {
        let mark = self.undo.len();
        let pcount = self.module.regions.get(body).map_or(0, |r| r.params.len());
        let seeds = vec![StaticCard::Dynamic; pcount];
        let _ = self.eval_region(body, &seeds, in_par, in_crypto, false);
        let mut touched = Vec::new();
        self.rollback(mark, &mut touched, body);
        for &ov in outs {
            if value_needs_rc(self.module, ov) {
                let st = if in_par {
                    LiveState::dynamic()
                } else {
                    LiveState::unique(Some(rid), !in_crypto)
                };
                self.define_val(ov, st);
            }
        }
    }

    fn eval_par_outputs(&mut self, branches: IdSpan, outs: &[ValueId], in_crypto: bool) {
        if let Some(brs) = self
            .module
            .gamma_branches(branches)
            .map(<[RegionId]>::to_vec)
        {
            let mut touched = Vec::new();
            for br in brs {
                let mark = self.undo.len();
                let _ = self.eval_region(br, &[], true, in_crypto, false);
                self.rollback(mark, &mut touched, br);
            }
            self.demote_touched_outer(&touched, false);
        }
        self.set_outputs_dynamic(outs);
    }

    fn eval_load_param_outputs(&mut self, rid: RegionId, index: u32, outs: &[ValueId]) {
        let pvid = self
            .module
            .regions
            .get(rid)
            .and_then(|r| r.params.get(index as usize))
            .copied();
        for &ov in outs {
            if !value_needs_rc(self.module, ov) {
                self.define_val(ov, LiveState::scalar());
            } else if let Some(pv) = pvid {
                let pst = self
                    .live
                    .get(pv.index())
                    .copied()
                    .unwrap_or(LiveState::dynamic());
                let transfer_unique = outs.len() == 1 && pst.is_provably_unique();
                let mut consumed = pst;
                consumed.local_handles = consumed.local_handles.saturating_sub(1);
                consumed.escaped = true;
                consumed.exact_rc = 0;
                consumed.card = StaticCard::Dynamic;
                self.write_live(pv, consumed);
                self.stack_disqualified.insert(pv.index());
                let ov_st = if transfer_unique {
                    pst
                } else {
                    LiveState::dynamic()
                };
                self.define_val(ov, ov_st);
                self.stack_disqualified.insert(ov.index());
            } else {
                self.define_val(ov, LiveState::dynamic());
            }
        }
    }

    fn demote_touched_outer(&mut self, touched: &[usize], preserve_branch_stack: bool) {
        for &idx in touched {
            let Ok(raw) = u32::try_from(idx) else {
                continue;
            };
            let vid = ValueId(raw);
            let mut st = self.live.get(idx).copied().unwrap_or(LiveState::dynamic());
            let keep_stack = preserve_branch_stack
                && !self.stack_disqualified.contains(idx)
                && self.branch_consumed.get(idx).copied().unwrap_or(false)
                && allows_branch_drop_stack_local(self.module, vid);
            if keep_stack {
                st.local_handles = 0;
                st.exact_rc = 0;
                st.linearly_consumed_locally = true;
            } else {
                self.stack_disqualified.insert(idx);
                st.escaped = true;
                st.exact_rc = 0;
            }
            if st.card.is_unique() {
                st.card = StaticCard::Dynamic;
            }
            self.write_live(vid, st);
        }
    }

    fn set_outputs_dynamic(&mut self, outs: &[ValueId]) {
        for &ov in outs {
            if value_needs_rc(self.module, ov) {
                self.define_val(ov, LiveState::dynamic());
                self.stack_disqualified.insert(ov.index());
            } else {
                self.define_val(ov, LiveState::scalar());
            }
        }
    }

    fn eval_apply_outputs(
        &mut self,
        target: ApplyTarget,
        in_cards: &[StaticCard],
        outs: &[ValueId],
        in_par: bool,
    ) {
        if let ApplyTarget::Direct(fid) = target {
            record_call_site_cards(&mut self.observed_call_cards, fid, in_cards, in_par);
        }
        let callee_rets = match target {
            ApplyTarget::Direct(fid) if !in_par && !self.memoized_mask.contains(fid.index()) => {
                self.func_return_cards.get(fid.index()).cloned()
            }
            _ => None,
        };
        for (idx, &ov) in outs.iter().enumerate() {
            if !value_needs_rc(self.module, ov) {
                self.define_val(ov, LiveState::scalar());
            } else if callee_rets.as_deref().and_then(|r| r.get(idx)).copied()
                == Some(StaticCard::Unique)
            {
                self.define_val(ov, LiveState::unique(None, false));
                self.stack_disqualified.insert(ov.index());
            } else {
                self.define_val(ov, LiveState::dynamic());
                self.stack_disqualified.insert(ov.index());
            }
        }
    }

    fn eval_gamma_outputs(
        &mut self,
        branches: IdSpan,
        fwd: &[StaticCard],
        outs: &[ValueId],
        in_par: bool,
        in_crypto: bool,
        in_theta: bool,
    ) {
        let Some(br_list) = self
            .module
            .gamma_branches(branches)
            .map(<[RegionId]>::to_vec)
        else {
            self.set_outputs_dynamic(outs);
            return;
        };
        let mut joined = vec![StaticCard::Scalar; outs.len()];
        let mut touched = Vec::new();
        for (bi, br) in br_list.into_iter().enumerate() {
            let mark = self.undo.len();
            let res = self.eval_region(br, fwd, in_par, in_crypto, in_theta);
            self.rollback(mark, &mut touched, br);
            for (oi, slot) in joined.iter_mut().enumerate() {
                let c = res.get(oi).copied().unwrap_or(StaticCard::Dynamic);
                *slot = if bi == 0 { c } else { slot.join(c) };
            }
        }
        self.demote_touched_outer(&touched, !in_par);
        for (oi, &ov) in outs.iter().enumerate() {
            if !value_needs_rc(self.module, ov) {
                self.define_val(ov, LiveState::scalar());
            } else {
                let c = joined.get(oi).copied().unwrap_or(StaticCard::Dynamic);
                self.define_val(ov, state_from_joined_card(c, in_par));
                self.stack_disqualified.insert(ov.index());
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "runs monotone fixed point over Theta body preserving loop-carried Unique accumulators"
    )]
    fn eval_theta_outputs(
        &mut self,
        rid: RegionId,
        body: RegionId,
        ins: &[ValueId],
        in_cards: &[StaticCard],
        outs: &[ValueId],
        in_par: bool,
        in_crypto: bool,
    ) {
        let mut touched = Vec::new();
        let mut converged: Vec<StaticCard> = in_cards.to_vec();
        let mut pass2 = Vec::new();
        let max_iters = converged.len().saturating_mul(2).saturating_add(2);
        for _ in 0..max_iters {
            let mark = self.undo.len();
            pass2 = self.eval_region(body, &converged, in_par, in_crypto, true);
            self.rollback(mark, &mut touched, body);
            let next: Vec<StaticCard> = converged
                .iter()
                .enumerate()
                .map(|(i, &ic)| ic.join(pass2.get(1 + i).copied().unwrap_or(StaticCard::Dynamic)))
                .collect();
            if next == converged {
                break;
            }
            converged = next;
        }
        self.demote_touched_outer(&touched, false);
        for (i, &ov) in outs.iter().enumerate() {
            if !value_needs_rc(self.module, ov) {
                self.define_val(ov, LiveState::scalar());
            } else {
                let final_c = converged
                    .get(i)
                    .copied()
                    .unwrap_or(StaticCard::Dynamic)
                    .join(pass2.get(1 + i).copied().unwrap_or(StaticCard::Dynamic));
                let init_fresh = ins
                    .get(i)
                    .and_then(|v| self.live.get(v.index()))
                    .is_some_and(|s| s.fresh_alloc && s.origin_region == Some(rid));
                let st = if final_c.is_unique() && !in_par {
                    LiveState::unique(Some(rid), init_fresh && !in_crypto)
                } else {
                    state_from_joined_card(final_c, in_par)
                };
                self.define_val(ov, st);
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "evaluates ElseHandle body, failure arms, and optional default arm with undo rollback"
    )]
    fn eval_else_outputs(
        &mut self,
        body: RegionId,
        arms: IdSpan,
        default_arm: Option<RegionId>,
        in_cards: &[StaticCard],
        outs: &[ValueId],
        in_par: bool,
        in_crypto: bool,
        in_theta: bool,
    ) {
        let mut touched = Vec::new();
        let mark_b = self.undo.len();
        let mut joined = self.eval_region(body, in_cards, in_par, in_crypto, in_theta);
        self.rollback(mark_b, &mut touched, body);
        if let Some(handlers) = self
            .module
            .else_arms(arms)
            .map(|s| s.iter().map(|a| a.handler).collect::<Vec<_>>())
        {
            for hrid in handlers {
                let mark_h = self.undo.len();
                let hres = self.eval_region(hrid, &[], in_par, in_crypto, in_theta);
                self.rollback(mark_h, &mut touched, hrid);
                for (oi, slot) in joined.iter_mut().enumerate() {
                    *slot = slot.join(hres.get(oi).copied().unwrap_or(StaticCard::Dynamic));
                }
            }
        }
        if let Some(drid) = default_arm {
            let mark_d = self.undo.len();
            let dres = self.eval_region(drid, &[], in_par, in_crypto, in_theta);
            self.rollback(mark_d, &mut touched, drid);
            for (oi, slot) in joined.iter_mut().enumerate() {
                *slot = slot.join(dres.get(oi).copied().unwrap_or(StaticCard::Dynamic));
            }
        }
        self.demote_touched_outer(&touched, !in_par);
        for (oi, &ov) in outs.iter().enumerate() {
            if !value_needs_rc(self.module, ov) {
                self.define_val(ov, LiveState::scalar());
            } else {
                let c = joined.get(oi).copied().unwrap_or(StaticCard::Dynamic);
                self.define_val(ov, state_from_joined_card(c, in_par));
                self.stack_disqualified.insert(ov.index());
            }
        }
    }

    pub(crate) fn finalize_placements_and_build(mut self) -> StaticMemoryPlan {
        let mut stats = StaticMemoryPlanStats::default();
        for (idx, st) in self.live.iter().enumerate() {
            let Ok(raw) = u32::try_from(idx) else {
                continue;
            };
            let vid = ValueId(raw);
            if !value_needs_rc(self.module, vid) {
                self.value_card[idx] = StaticCard::Scalar;
                self.value_placement[idx] = StaticPlacement::Register;
                continue;
            }
            match self.value_card[idx] {
                StaticCard::Unique => stats.unique_values += 1,
                StaticCard::KnownShared => stats.known_shared_values += 1,
                StaticCard::Borrowed => stats.borrowed_values += 1,
                StaticCard::Scalar | StaticCard::Dynamic => {}
            }
            if st.fresh_alloc
                && !st.escaped
                && st.linearly_consumed_locally
                && !self.stack_disqualified.contains(idx)
                && let Some(enclosing_region) = st.origin_region
            {
                self.value_placement[idx] = StaticPlacement::StackLocal { enclosing_region };
                stats.stack_local_values += 1;
            } else {
                self.value_placement[idx] = StaticPlacement::Heap;
            }
        }
        propagate_reuse_stack_disqualifications(
            self.module,
            self.rc,
            &mut self.value_placement,
            &mut stats.stack_local_values,
        );
        tally_elision_stats(&self.node_elisions, &self.region_elisions, &mut stats);
        StaticMemoryPlan {
            value_card: vec_to_dense(self.value_card),
            value_placement: vec_to_dense(self.value_placement),
            node_elisions: vec_to_dense(self.node_elisions),
            region_elisions: vec_to_dense(self.region_elisions),
            func_return_cards: vec_to_dense(self.func_return_cards),
            func_param_seeds: vec_to_dense(self.func_param_seeds),
            stats,
        }
    }
}

fn tally_elision_stats(
    nodes: &[crate::memory_plan::NodeElisionPlan],
    regions: &[crate::memory_plan::RegionElisionPlan],
    stats: &mut StaticMemoryPlanStats,
) {
    for el in nodes {
        stats.elided_cow_checks += usize::from(el.elide_cow_check);
        stats.unconditional_reuses += usize::from(el.unconditional_reuse);
        stats.unconditional_dismantles += usize::from(el.unconditional_dismantle);
        stats.unique_drops +=
            (el.unique_pre_drop_mask.count_ones() + el.unique_post_drop_mask.count_ones()) as usize;
        stats.shared_drops +=
            (el.shared_pre_drop_mask.count_ones() + el.shared_post_drop_mask.count_ones()) as usize;
    }
    for re in regions {
        stats.unique_drops += (re.unique_entry_drop_mask.count_ones()
            + re.unique_exit_drop_mask.count_ones()) as usize;
        stats.shared_drops += (re.shared_entry_drop_mask.count_ones()
            + re.shared_exit_drop_mask.count_ones()) as usize;
    }
}
