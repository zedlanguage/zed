//! Concrete non-state vs `State(_)` transfer validation and inherited
//! polymorphic-violation enforcement for [`super::summary::ParametricSolver`].

use zed_ds::Id;

use super::state_graph::{is_concrete_non_state, is_state_value_ty};
use super::summary::{ParametricSolver, SlotClass};
use super::type_check::{fn_state_types_compatible, fn_type_has_state, state_slot_type_mismatch};
use super::{
    MSG_BAD_IN, MSG_BAD_OUT, MSG_ESC_LAM_SIG, MSG_GAMMA_PRED, MSG_OPAQUE_FN_STATE,
    is_root_unit_const, port_err,
};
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
            self.check_fn_sig_slot(lam_reg, lam_nid, pv, Some(pty), false, MSG_BAD_IN)?;
            if self.state[pv.index()] && !is_state_value_ty(pty) {
                return Err(port_err(lam_reg, lam_nid, pv, MSG_BAD_IN));
            }
        }
        for (&rv, rty) in breg.results.iter().take(info.result_count).zip(results) {
            self.check_fn_sig_slot(lam_reg, lam_nid, rv, Some(rty), false, MSG_BAD_OUT)?;
            if self.state[rv.index()] && !is_state_value_ty(rty) {
                return Err(port_err(lam_reg, lam_nid, rv, MSG_BAD_OUT));
            }
        }
        Ok(())
    }

    fn is_slot_ty_mismatch(&self, val: ValueId, slot: ValueId) -> bool {
        if self.idx.is_lambda_capture_val(self.m, val) && self.state[val.index()] {
            return false;
        }
        let vt = self.m.edge_fact(val).map(|f| &f.ty);
        self.m
            .edge_fact(slot)
            .is_some_and(|sf| state_slot_type_mismatch(vt, &sf.ty))
    }

    fn check_fn_state_transfer(
        &self,
        rid: RegionId,
        nid: NodeId,
        src: ValueId,
        dst: ValueId,
    ) -> Result<(), ZirError> {
        let sa = self.m.edge_fact(src).map(|f| &f.ty);
        let sb = self.m.edge_fact(dst).map(|f| &f.ty);
        if sa.is_some_and(fn_type_has_state) || sb.is_some_and(fn_type_has_state) {
            let ok = sa
                .zip(sb)
                .is_some_and(|(ta, tb)| fn_state_types_compatible(ta, tb));
            if !ok {
                return Err(port_err(rid, nid, src, MSG_ESC_LAM_SIG));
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

    fn check_region_state_types(&self, scc_idx: usize, rid: RegionId) -> Result<(), ZirError> {
        let reg = &self.m.regions.as_slice()[rid.index()];
        for &nid in &reg.nodes {
            let ins = self.m.node_inputs(nid).unwrap_or(&[]);
            let outs = self.m.node_outputs(nid).unwrap_or(&[]);
            match self.m.nodes.as_slice()[nid.index()].kind {
                NodeKind::LoadParam { index } => {
                    if let (Some(&pv), Some(&ov)) = (reg.params.get(index as usize), outs.first()) {
                        if ((self.state[pv.index()] || self.state[ov.index()])
                            && (self.is_bad_concrete_val(pv) || self.is_bad_concrete_val(ov)))
                            || self.is_slot_ty_mismatch(pv, ov)
                            || self.is_slot_ty_mismatch(ov, pv)
                        {
                            return Err(port_err(rid, nid, ov, MSG_BAD_OUT));
                        }
                        self.check_fn_state_transfer(rid, nid, pv, ov)?;
                    }
                }
                NodeKind::Gamma { branches } => {
                    if let Some(&pred) = ins.first()
                        && self.state[pred.index()]
                    {
                        return Err(port_err(rid, nid, pred, MSG_GAMMA_PRED));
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
                NodeKind::Lambda {
                    body, param_count, ..
                } => {
                    let breg = &self.m.regions.as_slice()[body.index()];
                    for (&cap, &pv) in ins
                        .iter()
                        .zip(breg.params.iter().skip(param_count as usize))
                    {
                        self.check_fn_state_transfer(rid, nid, cap, pv)?;
                    }
                }
                NodeKind::Prim(_) | NodeKind::PortCall { .. } | NodeKind::Const(_) => {
                    for &v in ins.iter().chain(outs) {
                        if self
                            .m
                            .edge_fact(v)
                            .is_some_and(|f| fn_type_has_state(&f.ty))
                        {
                            return Err(port_err(rid, nid, v, MSG_ESC_LAM_SIG));
                        }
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
            if let Some(&pv) = creg.params.get(p_off + i) {
                self.check_fn_state_transfer(rid, nid, fv, pv)?;
                let skip_theta_unit = back
                    && is_root_unit_const(self.m, fv)
                    && self
                        .m
                        .edge_fact(pv)
                        .is_some_and(|f| f.ty == ZirType::Unknown);
                if !skip_theta_unit
                    && (((self.state[fv.index()] || self.state[pv.index()])
                        && (self.is_bad_concrete_val(fv) || self.is_bad_concrete_val(pv)))
                        || self.is_slot_ty_mismatch(fv, pv))
                {
                    return Err(port_err(rid, nid, fv, MSG_BAD_IN));
                }
            }
        }
        for (j, &rv) in creg.results.get(r_off..).unwrap_or(&[]).iter().enumerate() {
            if let Some(&ov) = outs.get(j) {
                self.check_fn_state_transfer(rid, nid, rv, ov)?;
                if ((self.state[rv.index()] || self.state[ov.index()])
                    && (self.is_bad_concrete_val(rv) || self.is_bad_concrete_val(ov)))
                    || self.is_slot_ty_mismatch(rv, ov)
                {
                    let bad = if self.is_bad_concrete_val(ov) { ov } else { rv };
                    return Err(port_err(rid, nid, bad, MSG_BAD_OUT));
                }
            }
            if back && let Some(&pv) = creg.params.get(j) {
                self.check_fn_state_transfer(rid, nid, rv, pv)?;
                if ((self.state[rv.index()] || self.state[pv.index()])
                    && (self.is_bad_concrete_val(rv) || self.is_bad_concrete_val(pv)))
                    || self.is_slot_ty_mismatch(rv, pv)
                {
                    return Err(port_err(rid, nid, rv, MSG_BAD_OUT));
                }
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
            if matches!(target, ApplyTarget::Indirect)
                && let Some(&callee_val) = ins.first()
                && let Some(ZirType::Function { params, results }) =
                    self.m.edge_fact(callee_val).map(|f| &f.ty)
            {
                self.check_apply_fn_sig(rid, nid, args, outs, params, results, false)?;
            }
        } else if matches!(target, ApplyTarget::Indirect) {
            let mut fn_sig = None;
            if let Some(&cv) = ins.first() {
                if self.state[cv.index()] {
                    return Err(port_err(rid, nid, cv, MSG_OPAQUE_FN_STATE));
                }
                if let Some(f) = self.m.edge_fact(cv) {
                    if let ZirType::Function { params, results } = &f.ty {
                        fn_sig = Some((params.as_slice(), results.as_slice()));
                    } else if fn_type_has_state(&f.ty) {
                        return Err(port_err(rid, nid, cv, MSG_OPAQUE_FN_STATE));
                    }
                }
            }
            let (params, results) = fn_sig.unwrap_or((&[], &[]));
            self.check_apply_fn_sig(rid, nid, args, outs, params, results, true)?;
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
            self.check_fn_state_transfer(rid, nid, arg, pv)?;
            if ((self.state[arg.index()] || self.state[pv.index()])
                && (self.is_bad_concrete_val(arg) || self.is_bad_concrete_val(pv)))
                || self.is_slot_ty_mismatch(arg, pv)
            {
                return Err(port_err(rid, nid, arg, MSG_BAD_IN));
            }
        }
        for (&rv, &ov) in creg.results.iter().take(cinfo.result_count).zip(outs) {
            self.check_fn_state_transfer(rid, nid, rv, ov)?;
            if ((self.state[rv.index()] || self.state[ov.index()])
                && (self.is_bad_concrete_val(rv) || self.is_bad_concrete_val(ov)))
                || self.is_slot_ty_mismatch(rv, ov)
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
        let cinfo = self.idx.callables[callee_cid];
        let creg = &self.m.regions.as_slice()[cinfo.body.index()];
        let sum = &self.summaries[callee_cid];
        let poly_viols = &self.scc_poly_violations[self.idx.sccs.component_of[callee_cid] as usize];
        for ((&arg, &pv), &slot) in args
            .iter()
            .zip(creg.params.iter().take(cinfo.call_param_count))
            .zip(&sum.param_slots)
        {
            self.check_fn_state_transfer(rid, nid, arg, pv)?;
            if (self.state[arg.index()] && slot == SlotClass::ConcreteNonState)
                || (matches!(slot, SlotClass::FixedState(_)) && self.is_bad_concrete_val(arg))
                || (self.state[arg.index()] && self.is_bad_concrete_val(arg))
                || self.is_slot_ty_mismatch(arg, pv)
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
        for ((&rv, &ov), &slot) in creg
            .results
            .iter()
            .take(cinfo.result_count)
            .zip(outs)
            .zip(&sum.result_slots)
        {
            self.check_fn_state_transfer(rid, nid, rv, ov)?;
            if (self.state[ov.index()] && slot == SlotClass::ConcreteNonState)
                || (matches!(slot, SlotClass::FixedState(_)) && self.is_bad_concrete_val(ov))
                || (self.state[ov.index()] && self.is_bad_concrete_val(ov))
                || self.is_slot_ty_mismatch(rv, ov)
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

    #[expect(
        clippy::too_many_arguments,
        reason = "checks indirect Apply arg/out state positions against callee Function signature"
    )]
    fn check_apply_fn_sig(
        &self,
        rid: RegionId,
        nid: NodeId,
        args: &[ValueId],
        outs: &[ValueId],
        params: &[ZirType],
        results: &[ZirType],
        opaque: bool,
    ) -> Result<(), ZirError> {
        for (i, &arg) in args.iter().enumerate() {
            self.check_fn_sig_slot(rid, nid, arg, params.get(i), opaque, MSG_BAD_IN)?;
        }
        for (j, &ov) in outs.iter().enumerate() {
            self.check_fn_sig_slot(rid, nid, ov, results.get(j), opaque, MSG_BAD_OUT)?;
        }
        Ok(())
    }

    fn check_fn_sig_slot(
        &self,
        rid: RegionId,
        nid: NodeId,
        val: ValueId,
        slot_ty: Option<&ZirType>,
        opaque: bool,
        bad_msg: &'static str,
    ) -> Result<(), ZirError> {
        let decl_state = slot_ty.is_some_and(is_state_value_ty);
        if opaque && self.state[val.index()] && !decl_state {
            return Err(port_err(rid, nid, val, MSG_OPAQUE_FN_STATE));
        }
        let val_ty = self.m.edge_fact(val).map(|f| &f.ty);
        if (self.state[val.index()] || decl_state)
            && (self.is_bad_concrete_val(val)
                || slot_ty.is_some_and(is_concrete_non_state)
                || slot_ty.is_some_and(|st| state_slot_type_mismatch(val_ty, st)))
        {
            return Err(port_err(rid, nid, val, bad_msg));
        }
        if let Some(st) = slot_ty {
            if (fn_type_has_state(st) || val_ty.is_some_and(fn_type_has_state))
                && !val_ty.is_some_and(|vt| fn_state_types_compatible(vt, st))
            {
                return Err(port_err(rid, nid, val, MSG_ESC_LAM_SIG));
            }
        } else if val_ty.is_some_and(fn_type_has_state) {
            return Err(port_err(rid, nid, val, MSG_ESC_LAM_SIG));
        }
        Ok(())
    }
}
