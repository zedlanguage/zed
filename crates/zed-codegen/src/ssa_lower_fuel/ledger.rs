//! `O(V + sum |live|)` incremental Perceus RC ledger with region-exit undo log
//! for fueled early-exit cleanup (`R4-R3-U4`, `0` `unsafe`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use cranelift_codegen::ir::Value;
use zed_zir::{ModuleRcPlan, NodeId, NodeKind, OwnershipMode, RcOp, RegionId, ValueId, ZirModule};

use crate::abi_map::SsaVal;
use crate::tail_call::value_needs_rc;

pub(crate) type SimulatedDrops = (Vec<(ValueId, u32)>, Vec<(ValueId, u32)>);

/// Incremental RC ownership ledger maintained in lockstep with SSA lowering.
///
/// Inactive (zero cost) when lowering non-fueled functions. When active, every
/// ownership delta is recorded in `undo_log` so exiting a region (`Gamma` arm,
/// `Theta` body, `ElseHandle` arm) restores the exact parent ledger in `O(delta)`.
#[derive(Default)]
pub(crate) struct FuelRcLedger {
    active: bool,
    owned: BTreeMap<ValueId, u32>,
    undo_log: Vec<(ValueId, u32)>,
    guarded_skipped: Vec<(ValueId, u32)>,
    extra_owned_words: Vec<(Value, Value)>,
    scopes: Vec<(usize, usize, usize)>,
}

impl FuelRcLedger {
    #[must_use]
    pub(crate) fn new(active: bool) -> Self {
        Self {
            active,
            ..Self::default()
        }
    }

    pub(crate) fn push_scope(&mut self) {
        if self.active {
            self.scopes.push((
                self.undo_log.len(),
                self.guarded_skipped.len(),
                self.extra_owned_words.len(),
            ));
        }
    }

    pub(crate) fn pop_scope(&mut self) {
        if !self.active {
            return;
        }
        if let Some((u_len, g_len, w_len)) = self.scopes.pop() {
            while self.undo_log.len() > u_len {
                if let Some((vid, prev)) = self.undo_log.pop() {
                    if prev == 0 {
                        self.owned.remove(&vid);
                    } else {
                        self.owned.insert(vid, prev);
                    }
                }
            }
            self.guarded_skipped.truncate(g_len);
            self.extra_owned_words.truncate(w_len);
        }
    }

    /// Tracks an owned 16-byte `Word` temporary outside the `ValueId` map (such
    /// as completed `full_scan` `ParBool` branch results waiting for
    /// `zed_rt_par_bool_combine_full_scan`), avoiding any `ValueId` aliasing
    /// with forwarded outer parameters while guaranteeing early-exit cleanup.
    pub(crate) fn track_owned_word(&mut self, val: SsaVal) {
        if self.active
            && let SsaVal::Word(wt, wp) = val
        {
            self.extra_owned_words.push((wt, wp));
        }
    }

    /// Returns scoped owned `Word` temporaries live at an early `#fuelExhausted`
    /// exit point.
    #[must_use]
    pub(crate) fn extra_owned_words(&self) -> &[(Value, Value)] {
        &self.extra_owned_words
    }

    pub(crate) fn enter_region(&mut self, zir: &ZirModule, rc: &ModuleRcPlan, rid: RegionId) {
        if !self.active {
            return;
        }
        self.push_scope();
        if let Some((reg, rplan)) = zir.regions.get(rid).zip(rc.region(rid)) {
            for (&pvid, &mode) in reg.params.iter().zip(rplan.param_modes.iter()) {
                if mode == OwnershipMode::Owned && value_needs_rc(zir, pvid) {
                    self.inc(pvid);
                }
            }
            self.apply_rc_ops(rc, rid, &rplan.entry_ops);
        }
    }

    pub(crate) fn before_node(
        &mut self,
        zir: &ZirModule,
        rc: &ModuleRcPlan,
        rid: RegionId,
        nid: NodeId,
        consume_inputs: bool,
    ) {
        if !self.active {
            return;
        }
        if let Some(nops) = rc.node(nid) {
            self.apply_rc_ops(rc, rid, &nops.pre);
            if consume_inputs {
                self.consume_owned_inputs(zir, nid, &nops.input_modes, 0);
            }
        }
    }

    pub(crate) fn after_node(
        &mut self,
        zir: &ZirModule,
        rc: &ModuleRcPlan,
        rid: RegionId,
        nid: NodeId,
        inputs_consumed: bool,
    ) {
        if !self.active {
            return;
        }
        let Some((reg, nops)) = zir.regions.get(rid).zip(rc.node(nid)) else {
            return;
        };
        if !inputs_consumed {
            self.consume_owned_inputs(zir, nid, &nops.input_modes, 0);
        }
        let consumed_param = zir.nodes.get(nid).and_then(|n| match n.kind {
            NodeKind::LoadParam { index } => reg.params.get(index as usize).copied(),
            _ => None,
        });
        for mv in consumed_param
            .into_iter()
            .chain(rc.moved_outer_values(nid).iter().copied())
        {
            self.dec(mv);
        }
        for &ov in zir.node_outputs(nid).unwrap_or(&[]) {
            if value_needs_rc(zir, ov) {
                self.inc(ov);
            }
        }
        self.apply_rc_ops(rc, rid, &nops.post);
    }

    pub(crate) fn apply_rc_ops(&mut self, rc: &ModuleRcPlan, rid: RegionId, ops: &[RcOp]) {
        if !self.active {
            return;
        }
        for &op in ops {
            match op {
                RcOp::Dup(v) | RcOp::Restitute { value: v, .. } => self.inc(v),
                RcOp::Drop(v) => {
                    self.dec(v);
                    if let Some(&p_idx) = rc.callee_restitute().guarded_drops.get(&(rid, v)) {
                        self.guarded_skipped.push((v, p_idx));
                    }
                }
                RcOp::DropResidual { agg: v, .. } | RcOp::TryReuse { from: v, .. } => self.dec(v),
                RcOp::DismantleTake { .. } => {}
            }
        }
    }

    /// Snapshots all currently live owned RC values (`O(|live|)`) for an early
    /// `#fuelExhausted` exit; when `post_apply` is `Some((nid, skip_mask))`,
    /// temporarily applies `nid`'s owned input consumption (respecting
    /// `skip_mask`) inside a scoped rollback frame.
    pub(crate) fn snapshot_for_early_exit(
        &mut self,
        zir: &ZirModule,
        rc: &ModuleRcPlan,
        post_apply: Option<(NodeId, u64)>,
    ) -> SimulatedDrops {
        if let Some((nid, skip_mask)) = post_apply {
            self.push_scope();
            if let Some(nops) = rc.node(nid) {
                self.consume_owned_inputs(zir, nid, &nops.input_modes, skip_mask);
            }
            let live = self.owned.iter().map(|(&v, &c)| (v, c)).collect();
            let skipped = self.guarded_skipped.clone();
            self.pop_scope();
            (live, skipped)
        } else {
            (
                self.owned.iter().map(|(&v, &c)| (v, c)).collect(),
                self.guarded_skipped.clone(),
            )
        }
    }

    fn consume_owned_inputs(
        &mut self,
        zir: &ZirModule,
        nid: NodeId,
        input_modes: &[OwnershipMode],
        skip_mask: u64,
    ) {
        let inputs = zir.node_inputs(nid).unwrap_or(&[]);
        for (slot, (&inp, &mode)) in inputs.iter().zip(input_modes.iter()).enumerate() {
            let skipped = slot < 64 && (skip_mask & (1u64 << slot)) != 0;
            if !skipped && mode == OwnershipMode::Owned && value_needs_rc(zir, inp) {
                self.dec(inp);
            }
        }
    }

    fn set_count(&mut self, vid: ValueId, new_count: u32) {
        let prev = self.owned.get(&vid).copied().unwrap_or(0);
        if prev != new_count {
            self.undo_log.push((vid, prev));
            if new_count == 0 {
                self.owned.remove(&vid);
            } else {
                self.owned.insert(vid, new_count);
            }
        }
    }

    fn inc(&mut self, vid: ValueId) {
        let prev = self.owned.get(&vid).copied().unwrap_or(0);
        self.set_count(vid, prev + 1);
    }

    fn dec(&mut self, vid: ValueId) {
        if let Some(&prev) = self.owned.get(&vid) {
            self.set_count(vid, prev - 1);
        }
    }
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, ZirType, plan_module_rc};

    use super::*;

    #[test]
    fn ledger_load_param_scope_rollback_and_edge_paths() -> Result<(), Box<dyn std::error::Error>> {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let unk = EdgeFact::typed(ZirType::Unknown);
        let (fid, body, ps) = b.begin_function(
            interner.intern("load_p"),
            &[ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (lp_nid, lp_out) = b.emit_load_param(body, 0, unk, sp)?;
        b.set_region_results(body, &[lp_out])?;
        b.set_entry(fid);
        let zir = b.finish();
        let rc = plan_module_rc(&zir)?;

        let mut inactive = FuelRcLedger::new(false);
        let dummy_word = SsaVal::Word(Value::from_u32(1), Value::from_u32(2));
        inactive.push_scope();
        inactive.track_owned_word(dummy_word);
        assert!(inactive.extra_owned_words().is_empty());
        inactive.pop_scope();

        let mut l = FuelRcLedger::new(true);
        l.pop_scope();
        l.enter_region(&zir, &rc, RegionId(99));
        l.before_node(&zir, &rc, body, NodeId(99), false);
        l.after_node(&zir, &rc, RegionId(99), lp_nid, false);
        l.enter_region(&zir, &rc, body);
        l.track_owned_word(SsaVal::Unit);
        l.track_owned_word(dummy_word);
        assert_eq!(l.extra_owned_words().len(), 1);
        l.dec(ValueId(999));
        l.set_count(ps[0], 1);
        l.before_node(&zir, &rc, body, lp_nid, false);
        l.after_node(&zir, &rc, body, lp_nid, false);
        let (live, _) = l.snapshot_for_early_exit(&zir, &rc, Some((NodeId(99), 0)));
        assert_eq!(live, vec![(lp_out, 1)]);
        l.pop_scope();
        assert!(l.owned.is_empty());
        assert!(l.extra_owned_words().is_empty());
        Ok(())
    }
}
