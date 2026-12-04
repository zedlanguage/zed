//! Concrete non-state vs `State(_)` transfer validation and inherited
//! polymorphic-violation enforcement for [`super::summary::ParametricSolver`].

use zed_ds::Id;

use super::state_graph::{is_concrete_non_state, is_mixed_union_bridge, is_state_value_ty};
use super::summary::{ParametricSolver, PolySlotAssign, PortViolation, SlotClass};
use super::{MSG_BAD_IN, MSG_BAD_OUT, MSG_LAM_CAP, is_root_unit_const, port_err};
use crate::error::ZirError;
use crate::facts::ZirType;
use crate::ir::{ApplyTarget, NodeId, NodeKind, RegionId, ValueId};

impl ParametricSolver<'_> {
    pub(super) fn materialize_and_check_scc(
        &mut self,
        scc_idx: usize,
        comp: &[usize],
    ) -> Result<(), ZirError> {
        for &cid in comp {
            let reg_len = self.idx.callable_regions[cid].len();
            for ri in 0..reg_len {
                let rid = self.idx.callable_regions[cid][ri];
                let reg = &self.m.regions.as_slice()[rid.index()];
                for &pv in &reg.params {
                    let r = self.find(pv);
                    self.state[pv.index()] = self.cls_fixed_state[r];
                }
                for &nid in &reg.nodes {
                    for &ov in self.m.node_outputs(nid).unwrap_or(&[]) {
                        let r = self.find(ov);
                        self.state[ov.index()] = self.cls_fixed_state[r];
                    }
                }
            }
        }
        for &cid in comp {
            self.check_lambda_sig_types(cid)?;
            let reg_len = self.idx.callable_regions[cid].len();
            for ri in 0..reg_len {
                let rid = self.idx.callable_regions[cid][ri];
                self.check_region_state_types(scc_idx, rid)?;
            }
        }
        self.check_scc_inherited_violations(comp)
    }

    fn check_scc_inherited_violations(&mut self, comp: &[usize]) -> Result<(), ZirError> {
        for &cid in comp {
            let reg_len = self.idx.callable_regions[cid].len();
            for ri in 0..reg_len {
                let rid = self.idx.callable_regions[cid][ri];
                let reg = &self.m.regions.as_slice()[rid.index()];
                for &pv in &reg.params {
                    self.check_fixed_root_violation(pv)?;
                }
                for &nid in &reg.nodes {
                    for &ov in self.m.node_outputs(nid).unwrap_or(&[]) {
                        self.check_fixed_root_violation(ov)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn check_fixed_root_violation(&mut self, v: ValueId) -> Result<(), ZirError> {
        if self.state[v.index()] {
            let r = self.find(v);
            if let Some(viol) = self.cls_violation[r] {
                return Err(viol.into_err());
            }
        }
        Ok(())
    }

    fn check_lambda_sig_types(&self, cid: usize) -> Result<(), ZirError> {
        let info = self.idx.callables[cid];
        let Some(lam_nid) = info.owner_lambda else {
            return Ok(());
        };
        let Some(&lam_val) = self.m.node_outputs(lam_nid).and_then(|o| o.first()) else {
            return Ok(());
        };
        let Some(ZirType::Function { params, results }) = self.m.edge_fact(lam_val).map(|f| &f.ty)
        else {
            return Ok(());
        };
        let lam_reg = self.m.nodes.as_slice()[lam_nid.index()].region;
        let breg = &self.m.regions.as_slice()[info.body.index()];
        for (&pv, pty) in breg.params.iter().take(info.call_param_count).zip(params) {
            if self.state[pv.index()]
                && (self.is_bad_concrete_val(pv) || is_concrete_non_state(pty))
            {
                return Err(port_err(lam_reg, lam_nid, pv, MSG_BAD_IN));
            }
        }
        for (&rv, rty) in breg.results.iter().take(info.result_count).zip(results) {
            if self.state[rv.index()]
                && (self.is_bad_concrete_val(rv) || is_concrete_non_state(rty))
            {
                return Err(port_err(lam_reg, lam_nid, rv, MSG_BAD_OUT));
            }
        }
        Ok(())
    }

    fn is_bad_concrete_val(&self, v: ValueId) -> bool {
        !self.idx.is_lambda_capture_val(self.m, v)
            && self
                .m
                .edge_fact(v)
                .is_some_and(|f| is_concrete_non_state(&f.ty))
    }

    fn is_mixed_bridge_vals(&self, a: ValueId, b: ValueId) -> bool {
        self.m
            .edge_fact(a)
            .zip(self.m.edge_fact(b))
            .is_some_and(|(fa, fb)| is_mixed_union_bridge(&fa.ty, &fb.ty))
    }

    fn check_region_state_types(&self, scc_idx: usize, rid: RegionId) -> Result<(), ZirError> {
        let reg = &self.m.regions.as_slice()[rid.index()];
        for &nid in &reg.nodes {
            let ins = self.m.node_inputs(nid).unwrap_or(&[]);
            let outs = self.m.node_outputs(nid).unwrap_or(&[]);
            match self.m.nodes.as_slice()[nid.index()].kind {
                NodeKind::LoadParam { index } => {
                    if let (Some(&pv), Some(&ov)) = (reg.params.get(index as usize), outs.first())
                        && (self.state[pv.index()] || self.state[ov.index()])
                        && (self.is_bad_concrete_val(pv) || self.is_bad_concrete_val(ov))
                        && !self.is_mixed_bridge_vals(pv, ov)
                    {
                        return Err(port_err(rid, nid, ov, MSG_BAD_OUT));
                    }
                }
                NodeKind::Gamma { branches } => {
                    if let Some(&pred) = ins.first()
                        && self.state[pred.index()]
                    {
                        return Err(port_err(rid, nid, pred, MSG_BAD_IN));
                    }
                    for &br in self.m.gamma_branches(branches).unwrap_or(&[]) {
                        self.check_child_state_types(rid, nid, br, &ins[1..], outs, (0, 0, false))?;
                    }
                }
                NodeKind::Theta { body } => {
                    let breg = &self.m.regions.as_slice()[body.index()];
                    if let Some(&cond) = breg.results.first()
                        && self.state[cond.index()]
                    {
                        return Err(port_err(rid, nid, cond, MSG_BAD_OUT));
                    }
                    self.check_child_state_types(rid, nid, body, ins, outs, (0, 1, true))?;
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    self.check_child_state_types(rid, nid, body, ins, outs, (0, 0, false))?;
                    let arms = self.m.else_arms(arms).unwrap_or(&[]);
                    for hr in arms.iter().map(|a| a.handler).chain(default_arm) {
                        self.check_child_state_types(rid, nid, hr, ins, outs, (1, 0, false))?;
                    }
                }
                NodeKind::Apply { target } => {
                    self.check_apply_state_types(scc_idx, rid, nid, target, ins, outs)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn check_child_state_types(
        &self,
        rid: RegionId,
        nid: NodeId,
        child: RegionId,
        fwd: &[ValueId],
        outs: &[ValueId],
        cfg: (usize, usize, bool),
    ) -> Result<(), ZirError> {
        let (p_off, r_off, back) = cfg;
        let creg = &self.m.regions.as_slice()[child.index()];
        for (i, &fv) in fwd.iter().enumerate() {
            if let Some(&pv) = creg.params.get(p_off + i)
                && (self.state[fv.index()] || self.state[pv.index()])
                && (self.is_bad_concrete_val(fv) || self.is_bad_concrete_val(pv))
                && !self.is_mixed_bridge_vals(fv, pv)
            {
                if back
                    && is_root_unit_const(self.m, fv)
                    && self
                        .m
                        .edge_fact(pv)
                        .is_some_and(|f| f.ty == ZirType::Unknown)
                {
                    continue;
                }
                return Err(port_err(rid, nid, fv, MSG_BAD_IN));
            }
        }
        for (j, &rv) in creg.results.get(r_off..).unwrap_or(&[]).iter().enumerate() {
            if let Some(&ov) = outs.get(j)
                && (self.state[rv.index()] || self.state[ov.index()])
                && (self.is_bad_concrete_val(rv) || self.is_bad_concrete_val(ov))
                && !self.is_mixed_bridge_vals(rv, ov)
            {
                let bad = if self.is_bad_concrete_val(ov) { ov } else { rv };
                return Err(port_err(rid, nid, bad, MSG_BAD_OUT));
            }
            if back
                && let Some(&pv) = creg.params.get(j)
                && (self.state[rv.index()] || self.state[pv.index()])
                && (self.is_bad_concrete_val(rv) || self.is_bad_concrete_val(pv))
                && !self.is_mixed_bridge_vals(rv, pv)
            {
                return Err(port_err(rid, nid, rv, MSG_BAD_OUT));
            }
        }
        Ok(())
    }

    fn check_apply_state_types(
        &self,
        scc_idx: usize,
        rid: RegionId,
        nid: NodeId,
        target: ApplyTarget,
        ins: &[ValueId],
        outs: &[ValueId],
    ) -> Result<(), ZirError> {
        let args = if matches!(target, ApplyTarget::Indirect) {
            ins.get(1..).unwrap_or(&[])
        } else {
            ins
        };
        if let Some(callee_cid) = self.idx.resolve_apply_callable(self.m, target, ins) {
            if self.idx.sccs.component_of[callee_cid] as usize == scc_idx {
                self.check_apply_same_scc(rid, nid, callee_cid, args, outs)?;
            } else {
                self.check_apply_summary(rid, nid, callee_cid, args, outs)?;
            }
        }
        if matches!(target, ApplyTarget::Indirect)
            && let Some(&callee_val) = ins.first()
            && let Some(ZirType::Function { params, results }) =
                self.m.edge_fact(callee_val).map(|f| &f.ty)
        {
            self.check_apply_fn_sig(rid, nid, args, outs, params, results)?;
        }
        Ok(())
    }

    fn check_apply_same_scc(
        &self,
        rid: RegionId,
        nid: NodeId,
        callee_cid: usize,
        args: &[ValueId],
        outs: &[ValueId],
    ) -> Result<(), ZirError> {
        let cinfo = self.idx.callables[callee_cid];
        let creg = &self.m.regions.as_slice()[cinfo.body.index()];
        for (&arg, &pv) in args
            .iter()
            .zip(creg.params.iter().take(cinfo.call_param_count))
        {
            if (self.state[arg.index()] || self.state[pv.index()])
                && (self.is_bad_concrete_val(arg) || self.is_bad_concrete_val(pv))
            {
                return Err(port_err(rid, nid, arg, MSG_BAD_IN));
            }
        }
        for (&rv, &ov) in creg.results.iter().take(cinfo.result_count).zip(outs) {
            if (self.state[rv.index()] || self.state[ov.index()])
                && (self.is_bad_concrete_val(rv) || self.is_bad_concrete_val(ov))
            {
                let bad = if self.is_bad_concrete_val(ov) { ov } else { rv };
                return Err(port_err(rid, nid, bad, MSG_BAD_OUT));
            }
        }
        Ok(())
    }

    fn check_apply_summary(
        &self,
        rid: RegionId,
        nid: NodeId,
        callee_cid: usize,
        args: &[ValueId],
        outs: &[ValueId],
    ) -> Result<(), ZirError> {
        let sum = &self.summaries[callee_cid];
        let poly_viols = &self.scc_poly_violations[self.idx.sccs.component_of[callee_cid] as usize];
        for (&arg, &slot) in args.iter().zip(&sum.param_slots) {
            if (self.state[arg.index()] && slot == SlotClass::ConcreteNonState)
                || (slot == SlotClass::FixedState && self.is_bad_concrete_val(arg))
                || (self.state[arg.index()] && self.is_bad_concrete_val(arg))
            {
                return Err(port_err(rid, nid, arg, MSG_BAD_IN));
            }
            if let SlotClass::Poly(k) = slot
                && self.state[arg.index()]
                && let Some(viol) = poly_viols[k as usize]
            {
                return Err(viol.into_err());
            }
        }
        for (&ov, &slot) in outs.iter().zip(&sum.result_slots) {
            if (self.state[ov.index()] && slot == SlotClass::ConcreteNonState)
                || (slot == SlotClass::FixedState && self.is_bad_concrete_val(ov))
                || (self.state[ov.index()] && self.is_bad_concrete_val(ov))
            {
                return Err(port_err(rid, nid, ov, MSG_BAD_OUT));
            }
            if let SlotClass::Poly(k) = slot
                && self.state[ov.index()]
                && let Some(viol) = poly_viols[k as usize]
            {
                return Err(viol.into_err());
            }
        }
        Ok(())
    }

    fn check_apply_fn_sig(
        &self,
        rid: RegionId,
        nid: NodeId,
        args: &[ValueId],
        outs: &[ValueId],
        params: &[ZirType],
        results: &[ZirType],
    ) -> Result<(), ZirError> {
        for (&arg, pty) in args.iter().zip(params) {
            if (self.state[arg.index()] || is_state_value_ty(pty))
                && (self.is_bad_concrete_val(arg) || is_concrete_non_state(pty))
            {
                return Err(port_err(rid, nid, arg, MSG_BAD_IN));
            }
        }
        for (&ov, rty) in outs.iter().zip(results) {
            if (self.state[ov.index()] || is_state_value_ty(rty))
                && (self.is_bad_concrete_val(ov) || is_concrete_non_state(rty))
            {
                return Err(port_err(rid, nid, ov, MSG_BAD_OUT));
            }
        }
        Ok(())
    }

    pub(super) fn assign_poly_slots(&mut self, comp: &[usize]) -> PolySlotAssign {
        self.stamp += 1;
        let cur_stamp = self.stamp;
        let mut poly_violations: Vec<Option<PortViolation>> = Vec::new();
        let mut slot_maps = Vec::with_capacity(comp.len());
        for &cid in comp {
            let info = self.idx.callables[cid];
            let reg = &self.m.regions.as_slice()[info.body.index()];
            let p_slots: Vec<SlotClass> = reg
                .params
                .iter()
                .take(info.call_param_count)
                .map(|&v| self.classify_interface_val(v, cur_stamp, &mut poly_violations))
                .collect();
            let r_slots: Vec<SlotClass> = reg
                .results
                .iter()
                .take(info.result_count)
                .map(|&v| self.classify_interface_val(v, cur_stamp, &mut poly_violations))
                .collect();
            slot_maps.push((p_slots, r_slots));
        }
        self.mark_scc_poly_values(comp, cur_stamp, &mut poly_violations);
        PolySlotAssign {
            violations: poly_violations,
            slots: slot_maps,
        }
    }

    fn mark_scc_poly_values(
        &mut self,
        comp: &[usize],
        cur_stamp: u64,
        poly_violations: &mut [Option<PortViolation>],
    ) {
        for &cid in comp {
            let reg_len = self.idx.callable_regions[cid].len();
            for ri in 0..reg_len {
                let rid = self.idx.callable_regions[cid][ri];
                let reg = &self.m.regions.as_slice()[rid.index()];
                for &pv in &reg.params {
                    let r = self.find(pv);
                    if self.root_poly[r].0 == cur_stamp {
                        self.val_poly_slot[pv.index()] = self.root_poly[r].1;
                    }
                }
                for &nid in &reg.nodes {
                    for &ov in self.m.node_outputs(nid).unwrap_or(&[]) {
                        let r = self.find(ov);
                        if self.root_poly[r].0 == cur_stamp {
                            self.val_poly_slot[ov.index()] = self.root_poly[r].1;
                        }
                    }
                }
            }
            let info = self.idx.callables[cid];
            if let Some(lam_nid) = info.owner_lambda {
                let lam_reg = self.m.nodes.as_slice()[lam_nid.index()].region;
                let breg = &self.m.regions.as_slice()[info.body.index()];
                for &cap_pv in breg.params.get(info.call_param_count..).unwrap_or(&[]) {
                    let pk = self.val_poly_slot[cap_pv.index()];
                    if pk != u32::MAX && poly_violations[pk as usize].is_none() {
                        poly_violations[pk as usize] = Some(PortViolation {
                            region: lam_reg,
                            node: lam_nid,
                            value: cap_pv,
                            reason: MSG_LAM_CAP,
                        });
                    }
                }
            }
        }
    }

    fn classify_interface_val(
        &mut self,
        v: ValueId,
        cur_stamp: u64,
        poly_violations: &mut Vec<Option<PortViolation>>,
    ) -> SlotClass {
        let r = self.find(v);
        if self.cls_fixed_state[r] {
            return SlotClass::FixedState;
        }
        if self.cls_concrete_non_state[r] {
            return SlotClass::ConcreteNonState;
        }
        if self.root_poly[r].0 == cur_stamp {
            return SlotClass::Poly(self.root_poly[r].1);
        }
        let k = u32::try_from(poly_violations.len()).unwrap_or(u32::MAX);
        self.root_poly[r] = (cur_stamp, k);
        poly_violations.push(self.cls_violation[r]);
        SlotClass::Poly(k)
    }
}
