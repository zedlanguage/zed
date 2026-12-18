//! Per-node soundness verification helpers for [`crate::share_verify`].

use zed_ds::Id;

use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, PortOp, PrimOp, RegionId, ValueId};
use crate::rc_borrow::value_needs_rc;
use crate::share::ShareError;
use crate::share_analyze::{else_catch_hub, else_handler_regions};
use crate::share_prim::{prim_slot_aliases, value_may_hold_payload_atom};
use crate::share_verify::VerifyCtx;

impl VerifyCtx<'_> {
    pub(crate) fn verify_node(
        &self,
        nid: NodeId,
        rid: RegionId,
        kind: NodeKind,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) -> Result<(), ShareError> {
        match kind {
            NodeKind::Prim(op) => self.verify_prim(nid, rid, op, inputs, outputs),
            NodeKind::LoadParam { index } => {
                if let Some(&param) = self
                    .module
                    .regions
                    .get(rid)
                    .and_then(|r| r.params.get(index as usize))
                    && let Some(&out) = outputs.first()
                {
                    self.require_ctrl_eq(nid, rid, param, out)?;
                }
                Ok(())
            }
            NodeKind::Lambda {
                body, param_count, ..
            } => self.verify_lambda(nid, rid, body, param_count as usize, inputs, outputs),
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } => self.verify_direct_apply(nid, fid, inputs, outputs),
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } => self.verify_indirect_apply(nid, inputs, outputs),
            NodeKind::Gamma { branches } => self.verify_gamma(nid, rid, branches, inputs, outputs),
            NodeKind::ParBool {
                full_scan,
                branches,
                ..
            } => self.verify_par_bool(nid, rid, full_scan, branches, inputs, outputs),
            NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
                crate::par_fork_io::try_for_each_par_boundary_val(
                    self.module,
                    kind,
                    inputs,
                    outputs,
                    |v, role| self.require_shared(rid, Some(nid), v, role),
                )?;
                crate::par_fork_io::try_for_each_par_or_dag_io_edge(
                    self.module,
                    kind,
                    inputs,
                    outputs,
                    |a, b| self.require_ctrl_eq(nid, rid, a, b),
                )
            }
            NodeKind::Theta { body } => self.verify_theta(nid, rid, body, inputs, outputs),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.verify_else_handle(nid, rid, body, arms, default_arm, inputs, outputs),
            NodeKind::PortCall { op, .. } => self.verify_port_call(nid, rid, op, inputs, outputs),
            NodeKind::Const(_) | NodeKind::Return => Ok(()),
        }
    }

    fn verify_prim(
        &self,
        nid: NodeId,
        rid: RegionId,
        op: PrimOp,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) -> Result<(), ShareError> {
        for &out in outputs.iter().take(1) {
            for (slot, &inp) in inputs.iter().enumerate() {
                if prim_slot_aliases(self.module, op, inputs, out, slot)
                    && self.mode(inp) != self.mode(out)
                {
                    return Err(ShareError::ContainerShareMismatch {
                        node: nid,
                        slot,
                        input: inp,
                        output: out,
                    });
                }
            }
            if matches!(op, PrimOp::AtomWrap(_))
                && let Some(eh_nid) = self.meta.enclosing_else.get(rid.index()).copied().flatten()
                && let Some(hub) = else_catch_hub(self.module, eh_nid)
                && self.mode(out) != self.mode(hub)
            {
                return Err(ShareError::ControlFlowShareMismatch {
                    node: eh_nid,
                    region: rid,
                    lhs: out,
                    rhs: hub,
                });
            }
        }
        Ok(())
    }

    fn verify_lambda(
        &self,
        nid: NodeId,
        rid: RegionId,
        body: RegionId,
        param_count: usize,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) -> Result<(), ShareError> {
        if let (Some(&lam_val), Some(breg)) = (outputs.first(), self.module.regions.get(body)) {
            if let Some(parent_idx) = self.meta.region_lambda.get(rid.index()).copied().flatten()
                && let Some(parent_val) = self
                    .meta
                    .lambdas
                    .get(parent_idx as usize)
                    .and_then(|p| p.val)
                && self.mode(parent_val).is_shared()
                && self.mode(lam_val).is_local()
            {
                return Err(ShareError::ClosureShareMismatch {
                    node: nid,
                    lhs: parent_val,
                    rhs: lam_val,
                    reason: "shared enclosing lambda contains Local nested lambda",
                });
            }
            if self.roots.parallel_regions.contains(&body) {
                self.require_shared(body, Some(nid), lam_val, "lambda with parallel body")?;
            }
            for &fp in breg.params.iter().take(param_count) {
                if value_needs_rc(self.module, fp) && self.mode(lam_val) != self.mode(fp) {
                    return Err(ShareError::ClosureShareMismatch {
                        node: nid,
                        lhs: lam_val,
                        rhs: fp,
                        reason: "lambda closure and formal parameter share modes disagree",
                    });
                }
            }
            for (j, &cap) in inputs.iter().enumerate() {
                if value_needs_rc(self.module, cap)
                    && self.mode(lam_val).is_shared()
                    && self.mode(cap).is_local()
                {
                    return Err(ShareError::ClosureShareMismatch {
                        node: nid,
                        lhs: lam_val,
                        rhs: cap,
                        reason: "shared lambda captures Local value",
                    });
                }
                if let Some(&cap_param) = breg.params.get(param_count + j)
                    && self.mode(cap) != self.mode(cap_param)
                {
                    return Err(ShareError::ClosureShareMismatch {
                        node: nid,
                        lhs: cap,
                        rhs: cap_param,
                        reason: "lambda capture input and body param share modes disagree",
                    });
                }
            }
            for &res in &breg.results {
                if value_needs_rc(self.module, res) && self.mode(lam_val) != self.mode(res) {
                    return Err(ShareError::ClosureShareMismatch {
                        node: nid,
                        lhs: lam_val,
                        rhs: res,
                        reason: "lambda closure and result share modes disagree",
                    });
                }
            }
        }
        Ok(())
    }

    fn verify_direct_apply(
        &self,
        nid: NodeId,
        fid: FuncId,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) -> Result<(), ShareError> {
        if let Some(fbody) = self
            .module
            .funcs
            .get(fid)
            .and_then(|f| self.module.regions.get(f.body))
        {
            for (&arg, &param) in inputs.iter().zip(&fbody.params) {
                if self.mode(arg) != self.mode(param) {
                    return Err(ShareError::CallShareMismatch {
                        node: nid,
                        callee: fid,
                        caller_val: arg,
                        callee_val: param,
                    });
                }
            }
            for (&out, &res) in outputs.iter().zip(&fbody.results) {
                if self.mode(out) != self.mode(res) {
                    return Err(ShareError::CallShareMismatch {
                        node: nid,
                        callee: fid,
                        caller_val: out,
                        callee_val: res,
                    });
                }
            }
        }
        Ok(())
    }

    fn verify_indirect_apply(
        &self,
        nid: NodeId,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) -> Result<(), ShareError> {
        for &callee in inputs.iter().take(1) {
            let cm = self.mode(callee);
            for &arg in inputs.iter().skip(1) {
                if value_needs_rc(self.module, arg) && self.mode(arg) != cm {
                    return Err(ShareError::ClosureShareMismatch {
                        node: nid,
                        lhs: callee,
                        rhs: arg,
                        reason: "indirect apply callee and argument share modes disagree",
                    });
                }
            }
            for &out in outputs {
                if value_needs_rc(self.module, out) && self.mode(out) != cm {
                    return Err(ShareError::ClosureShareMismatch {
                        node: nid,
                        lhs: callee,
                        rhs: out,
                        reason: "indirect apply callee and result share modes disagree",
                    });
                }
            }
        }
        Ok(())
    }

    fn verify_gamma(
        &self,
        nid: NodeId,
        rid: RegionId,
        branches: crate::ir::IdSpan,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) -> Result<(), ShareError> {
        if let Some(&sel) = inputs.first()
            && value_may_hold_payload_atom(self.module, sel)
        {
            for &out in outputs {
                self.require_ctrl_eq(nid, rid, sel, out)?;
            }
        }
        let fwd = inputs.get(1..).unwrap_or(&[]);
        for &br in self.module.gamma_branches(branches).unwrap_or(&[]) {
            if let Some(breg) = self.module.regions.get(br) {
                for (&f_val, &bp) in fwd.iter().zip(&breg.params) {
                    self.require_ctrl_eq(nid, rid, f_val, bp)?;
                }
                for (&out, &bres) in outputs.iter().zip(&breg.results) {
                    self.require_ctrl_eq(nid, rid, out, bres)?;
                }
            }
        }
        Ok(())
    }

    fn verify_par_bool(
        &self,
        nid: NodeId,
        rid: RegionId,
        full_scan: bool,
        branches: crate::ir::IdSpan,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) -> Result<(), ShareError> {
        if !full_scan {
            for &inp in inputs {
                self.require_shared(rid, Some(nid), inp, "ParBool captured input")?;
            }
            for &out in outputs {
                self.require_shared(rid, Some(nid), out, "ParBool parallel output")?;
            }
        }
        for &br in self.module.par_bool_branches(branches).unwrap_or(&[]) {
            if let Some(breg) = self.module.regions.get(br) {
                for (&inp, &bp) in inputs.iter().zip(&breg.params) {
                    self.require_ctrl_eq(nid, rid, inp, bp)?;
                }
                for (&out, &bres) in outputs.iter().zip(&breg.results) {
                    self.require_ctrl_eq(nid, rid, out, bres)?;
                }
            }
        }
        Ok(())
    }

    fn verify_theta(
        &self,
        nid: NodeId,
        rid: RegionId,
        body: RegionId,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) -> Result<(), ShareError> {
        if let Some(breg) = self.module.regions.get(body) {
            if let Some(&cond) = breg.results.first()
                && value_may_hold_payload_atom(self.module, cond)
            {
                for &out in outputs {
                    self.require_ctrl_eq(nid, rid, cond, out)?;
                }
            }
            let nexts = breg.results.get(1..).unwrap_or(&[]);
            for ((&init, &param), (&next, &out)) in inputs
                .iter()
                .zip(&breg.params)
                .zip(nexts.iter().zip(outputs))
            {
                self.require_ctrl_eq(nid, rid, init, param)?;
                self.require_ctrl_eq(nid, rid, param, next)?;
                self.require_ctrl_eq(nid, rid, next, out)?;
            }
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "ElseHandle verification checks node, region, body, arms, default arm, inputs, and outputs"
    )]
    fn verify_else_handle(
        &self,
        nid: NodeId,
        rid: RegionId,
        body: RegionId,
        arms: crate::ir::IdSpan,
        default_arm: Option<RegionId>,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) -> Result<(), ShareError> {
        if let Some(breg) = self.module.regions.get(body) {
            for (&inp, &bp) in inputs.iter().zip(&breg.params) {
                self.require_ctrl_eq(nid, rid, inp, bp)?;
            }
            for (&out, &bres) in outputs.iter().zip(&breg.results) {
                self.require_ctrl_eq(nid, rid, out, bres)?;
            }
        }
        let hub = else_catch_hub(self.module, nid);
        if let Some(h0) = hub {
            if self.roots.parallel_nodes.contains(&nid)
                || self.roots.parallel_regions.contains(&body)
            {
                self.require_shared(rid, Some(nid), h0, "parallel ElseHandle catch parameter")?;
            }
            if default_arm.is_none()
                && let Some(outer_eh) = self.meta.enclosing_else.get(rid.index()).copied().flatten()
                && let Some(outer_hub) = else_catch_hub(self.module, outer_eh)
            {
                self.require_ctrl_eq(nid, rid, h0, outer_hub)?;
            }
            if let Some(breg) = self.module.regions.get(body) {
                for &bres in &breg.results {
                    self.require_ctrl_eq(nid, rid, bres, h0)?;
                }
            }
        }
        for handler in else_handler_regions(self.module, arms, default_arm) {
            if let Some(hreg) = self.module.regions.get(handler) {
                if let (Some(h0), Some(&catch_p)) = (hub, hreg.params.first()) {
                    self.require_ctrl_eq(nid, rid, h0, catch_p)?;
                }
                for (&inp, &hp) in inputs.iter().zip(hreg.params.iter().skip(1)) {
                    self.require_ctrl_eq(nid, rid, inp, hp)?;
                }
                for (&out, &hres) in outputs.iter().zip(&hreg.results) {
                    self.require_ctrl_eq(nid, rid, out, hres)?;
                }
            }
        }
        Ok(())
    }

    fn verify_port_call(
        &self,
        nid: NodeId,
        rid: RegionId,
        op: PortOp,
        inputs: &[ValueId],
        outputs: &[ValueId],
    ) -> Result<(), ShareError> {
        if !self.roots.ports_share_values {
            return Ok(());
        }
        match op {
            PortOp::Read => {
                for &val in outputs.iter().take(1) {
                    self.require_shared(rid, Some(nid), val, "PortCall::Read output")?;
                }
            }
            PortOp::Push => {
                for &val in inputs.iter().skip(1).take(1) {
                    self.require_shared(rid, Some(nid), val, "PortCall::Push payload")?;
                }
            }
            PortOp::Sync => {
                for &v in inputs.iter().skip(1) {
                    self.require_shared(rid, Some(nid), v, "PortCall::Sync argument")?;
                }
                for &v in outputs.iter().skip(1) {
                    self.require_shared(rid, Some(nid), v, "PortCall::Sync result")?;
                }
            }
        }
        Ok(())
    }
}
