//! Leaf node rewriting, `LoadParam` dead-parameter remapping, single-semantic
//! `zed-kernel` constant folding, and sound integer/boolean algebraic identity
//! simplifications for [`MixEngine`].

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_num::Int;
use zed_span::Span;
use zed_zir::hash::hash_const;
use zed_zir::{ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, Purity, ValueId, ZirError, ZirType};

use crate::mix::engine::{MixEngine, MixRegionWork, NODE_ARENA_BYTES};
use crate::mix::eval_kernel::{KernelPrimOutcome, eval_static_prim_via_kernel, is_const_int};

/// Canonical operand key for region-local pure primitive CSE during `mix`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum CseOperand {
    Val(ValueId),
    Const(Digest),
}

impl MixEngine<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "leaf node dispatch threads region frame, node id, kind, operands, facts, and span"
    )]
    pub(crate) fn step_leaf_node(
        &mut self,
        rw: &mut MixRegionWork,
        nid: NodeId,
        kind: NodeKind,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> bool {
        match kind {
            NodeKind::Const(cid) => {
                if let Some(cval) = self.src.const_val(cid).cloned() {
                    if let Some(impure_fact) =
                        out_facts.first().filter(|f| f.purity == Purity::Impure)
                    {
                        let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
                        let res =
                            self.builder
                                .emit_const(rw.dst_region, cval, impure_fact.clone(), span);
                        let (_, new_out) = self.latch_zir(res, (NodeId(0), ValueId(0)));
                        self.bind_node_outs(old_outs, &[new_out]);
                    } else {
                        self.record_const_val(old_outs[0], cval);
                    }
                } else {
                    self.latch_zir(
                        Err::<(), _>(ZirError::ConstOutOfBounds {
                            constant: cid,
                            count: self.src.consts.len(),
                        }),
                        (),
                    );
                }
                false
            }
            NodeKind::LoadParam { index } => {
                self.step_load_param(rw, index, old_outs, out_facts, span);
                false
            }
            NodeKind::Return => {
                if !rw.spliced {
                    rw.return_span = Some(span);
                }
                false
            }
            NodeKind::Prim(op) => self.step_prim(rw, nid, op, old_ins, old_outs, out_facts, span),
            NodeKind::Apply { target } => {
                self.step_apply(rw, nid, target, old_ins, old_outs, out_facts, span)
            }
            NodeKind::PortCall { port, op } => {
                let new_ins = self.materialize_vals(old_ins, rw.dst_region, span);
                let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
                let res =
                    self.builder
                        .emit_port_call(rw.dst_region, port, op, &new_ins, out_facts, span);
                let (_, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
                self.bind_node_outs(old_outs, &outs);
                false
            }
            _ => false,
        }
    }

    fn step_load_param(
        &mut self,
        rw: &MixRegionWork,
        index: u32,
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let pvid = self
            .src
            .regions
            .get(rw.src_region)
            .and_then(|r| r.params.get(index as usize))
            .copied();
        if let Some(pv) = pvid
            && !self.is_security_isolated(pv)
        {
            if let Some(cval) = self.get_const(pv).cloned() {
                self.record_const_val(old_outs[0], cval);
                return;
            }
            if let Some(cm_id) = self.get_const_map_id(pv) {
                self.bind_const_map_id(old_outs[0], None, cm_id);
                return;
            }
        }
        if rw.spliced {
            let fallback = rw.spliced_params.get(index as usize).copied().flatten();
            let mapped = pvid.and_then(|pv| self.get_val(pv)).or(fallback);
            if let Some(mv) = mapped {
                self.bind_entry(old_outs[0], Some(mv), None);
            }
            return;
        }
        let mapped_idx = if rw.is_fn_root
            && let Some(remap) = rw.param_remap.as_ref()
        {
            match remap.get(index as usize).copied().flatten() {
                Some(ni) => ni,
                None => return,
            }
        } else {
            index
        };
        let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
        let res =
            self.builder
                .emit_load_param(rw.dst_region, mapped_idx, out_facts[0].clone(), span);
        let (_, new_out) = self.latch_zir(res, (NodeId(0), ValueId(0)));
        self.bind_entry(old_outs[0], Some(new_out), None);
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "prim rewrite threads region frame, node id, op, operands, facts, and span"
    )]
    fn step_prim(
        &mut self,
        rw: &mut MixRegionWork,
        nid: NodeId,
        op: PrimOp,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> bool {
        let isolated = self.is_node_security_isolated(nid, old_ins);
        let is_impure = out_facts
            .first()
            .is_some_and(|f| f.purity == Purity::Impure);
        if !isolated && !is_impure && !self.budget.limit_hit {
            if let Some(trick) = self.bta.trick_for_consumer(nid).cloned()
                && self.config.enable_jones_trick
                && self.get_const(trick.value).is_none()
                && self.start_prim_trick(rw, nid, op, old_ins, old_outs, out_facts, span, trick)
            {
                return true;
            }
            if self.try_fold_map_prim(op, old_ins, old_outs) {
                return false;
            }
            if let Some(folded) = self.try_fold_prim_all_const(op, old_ins) {
                self.stats.folded_values += 1;
                self.record_const_val(old_outs[0], folded);
                return false;
            }
            if self.try_fold_prim_algebraic(rw, op, old_ins, old_outs, span) {
                return false;
            }
        }
        let cse_key = (!isolated && out_facts.first().is_some_and(|f| f.purity == Purity::Pure))
            .then(|| self.build_pure_cse_key(op, old_ins))
            .flatten();
        if let Some(ref key) = cse_key
            && let Some(&existing) = rw.pure_cse.get(key)
        {
            self.bind_entry(old_outs[0], Some(existing), None);
            self.stats.folded_values += 1;
            return false;
        }
        let new_ins = self.materialize_vals(old_ins, rw.dst_region, span);
        let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
        let res = self
            .builder
            .emit_prim(rw.dst_region, op, &new_ins, out_facts[0].clone(), span);
        let (new_nid, new_out) = self.latch_zir(res, (NodeId(0), ValueId(0)));
        if matches!(
            op,
            PrimOp::Reindex | PrimOp::Group | PrimOp::Discard | PrimOp::Classes
        ) && let Some(info) = self.src.remaps.iter().find(|r| r.node == nid)
        {
            let mut cloned = info.clone();
            cloned.node = new_nid;
            let r = self.builder.attach_remap(cloned);
            self.latch_zir(r, ());
        }
        if let Some(key) = cse_key {
            rw.pure_cse.insert(key, new_out);
        }
        self.bind_entry(old_outs[0], Some(new_out), None);
        false
    }

    fn build_pure_cse_key(
        &self,
        op: PrimOp,
        old_ins: &[ValueId],
    ) -> Option<(PrimOp, Vec<CseOperand>)> {
        let eligible = matches!(
            op,
            PrimOp::Add
                | PrimOp::Sub
                | PrimOp::Mul
                | PrimOp::Neg
                | PrimOp::And
                | PrimOp::Or
                | PrimOp::Not
                | PrimOp::Eq
                | PrimOp::Ne
                | PrimOp::Lt
                | PrimOp::Le
                | PrimOp::Gt
                | PrimOp::Ge
        );
        if !eligible {
            return None;
        }
        let mut ops = Vec::with_capacity(old_ins.len());
        for &v in old_ins {
            if let Some(cv) = self.get_const(v) {
                let mut h = Hasher::new(Domain::Zir);
                hash_const(&mut h, cv, self.interner);
                ops.push(CseOperand::Const(h.finish()));
            } else {
                let nv = self.get_val(v)?;
                ops.push(CseOperand::Val(nv));
            }
        }
        Some((op, ops))
    }

    fn try_fold_prim_all_const(&mut self, op: PrimOp, old_ins: &[ValueId]) -> Option<ConstVal> {
        let mut cvals = Vec::with_capacity(old_ins.len());
        for &v in old_ins {
            cvals.push(self.get_const(v)?.clone());
        }
        match eval_static_prim_via_kernel(
            op,
            &cvals,
            self.interner,
            self.budget.remaining_work(),
            self.budget.remaining_mem(),
        ) {
            KernelPrimOutcome::Evaluated { value, work, bytes } => {
                let _ = self.budget.charge_work(work);
                let _ = self.budget.charge_mem(bytes);
                (!self.budget.limit_hit).then_some(value)
            }
            KernelPrimOutcome::WorkLimitExceeded => {
                let _ = self
                    .budget
                    .charge_work(self.budget.remaining_work().saturating_add(1));
                None
            }
            KernelPrimOutcome::MemoryLimitExceeded => {
                let _ = self
                    .budget
                    .charge_mem(self.budget.remaining_mem().saturating_add(1));
                None
            }
            KernelPrimOutcome::Residualize => None,
        }
    }

    fn try_fold_prim_algebraic(
        &mut self,
        rw: &MixRegionWork,
        op: PrimOp,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        span: Span,
    ) -> bool {
        if old_ins.len() != 2 {
            return false;
        }
        let (a, b) = (old_ins[0], old_ins[1]);
        let ty_a = self.src.edge_fact(a).map(|f| &f.ty);
        let ty_b = self.src.edge_fact(b).map(|f| &f.ty);
        let ca = self.get_const(a).cloned();
        let cb = self.get_const(b).cloned();
        if ty_a == Some(&ZirType::Int) && ty_b == Some(&ZirType::Int) {
            return self.fold_int_identity(
                rw,
                op,
                a,
                b,
                ca.as_ref(),
                cb.as_ref(),
                old_outs[0],
                span,
            );
        }
        if ty_a == Some(&ZirType::Bool) && ty_b == Some(&ZirType::Bool) {
            return self.fold_bool_identity(
                rw,
                op,
                a,
                b,
                ca.as_ref(),
                cb.as_ref(),
                old_outs[0],
                span,
            );
        }
        false
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "integer algebraic identity check compares op, operands, constants, and output"
    )]
    fn fold_int_identity(
        &mut self,
        rw: &MixRegionWork,
        op: PrimOp,
        a: ValueId,
        b: ValueId,
        ca: Option<&ConstVal>,
        cb: Option<&ConstVal>,
        out: ValueId,
        span: Span,
    ) -> bool {
        let same_ssa = a == b || (self.get_val(a).is_some() && self.get_val(a) == self.get_val(b));
        match op {
            PrimOp::Add if cb.is_some_and(|c| is_const_int(c, 0)) => {
                self.forward_identity_val(rw, a, out, span)
            }
            PrimOp::Add if ca.is_some_and(|c| is_const_int(c, 0)) => {
                self.forward_identity_val(rw, b, out, span)
            }
            PrimOp::Sub if cb.is_some_and(|c| is_const_int(c, 0)) => {
                self.forward_identity_val(rw, a, out, span)
            }
            PrimOp::Sub if same_ssa && self.is_definitely_total_non_atom(a) => {
                self.record_const_val(out, ConstVal::Int(Int::from(0)));
                self.stats.folded_values += 1;
                true
            }
            PrimOp::Mul if cb.is_some_and(|c| is_const_int(c, 1)) => {
                self.forward_identity_val(rw, a, out, span)
            }
            PrimOp::Mul if ca.is_some_and(|c| is_const_int(c, 1)) => {
                self.forward_identity_val(rw, b, out, span)
            }
            PrimOp::Mul
                if (ca.is_some_and(|c| is_const_int(c, 0))
                    && self.is_definitely_total_non_atom(b))
                    || (cb.is_some_and(|c| is_const_int(c, 0))
                        && self.is_definitely_total_non_atom(a)) =>
            {
                self.record_const_val(out, ConstVal::Int(Int::from(0)));
                self.stats.folded_values += 1;
                true
            }
            PrimOp::Div if cb.is_some_and(|c| is_const_int(c, 1)) => {
                self.forward_identity_val(rw, a, out, span)
            }
            _ => false,
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "boolean algebraic identity check compares op, operands, constants, and output"
    )]
    fn fold_bool_identity(
        &mut self,
        rw: &MixRegionWork,
        op: PrimOp,
        a: ValueId,
        b: ValueId,
        ca: Option<&ConstVal>,
        cb: Option<&ConstVal>,
        out: ValueId,
        span: Span,
    ) -> bool {
        match (op, ca, cb) {
            (PrimOp::And, _, Some(ConstVal::Bool(true)))
            | (PrimOp::Or, _, Some(ConstVal::Bool(false))) => {
                self.forward_identity_val(rw, a, out, span)
            }
            (PrimOp::And, Some(ConstVal::Bool(true)), _)
            | (PrimOp::Or, Some(ConstVal::Bool(false)), _) => {
                self.forward_identity_val(rw, b, out, span)
            }
            (PrimOp::And, Some(ConstVal::Bool(false)), _)
                if self.is_definitely_total_non_atom(b) =>
            {
                self.record_const_val(out, ConstVal::Bool(false));
                self.stats.folded_values += 1;
                true
            }
            (PrimOp::And, _, Some(ConstVal::Bool(false)))
                if self.is_definitely_total_non_atom(a) =>
            {
                self.record_const_val(out, ConstVal::Bool(false));
                self.stats.folded_values += 1;
                true
            }
            (PrimOp::Or, Some(ConstVal::Bool(true)), _) if self.is_definitely_total_non_atom(b) => {
                self.record_const_val(out, ConstVal::Bool(true));
                self.stats.folded_values += 1;
                true
            }
            (PrimOp::Or, _, Some(ConstVal::Bool(true))) if self.is_definitely_total_non_atom(a) => {
                self.record_const_val(out, ConstVal::Bool(true));
                self.stats.folded_values += 1;
                true
            }
            _ => false,
        }
    }

    fn forward_identity_val(
        &mut self,
        rw: &MixRegionWork,
        src: ValueId,
        out: ValueId,
        span: Span,
    ) -> bool {
        let v = self.materialize_val(src, rw.dst_region, span);
        self.bind_entry(out, Some(v), None);
        self.stats.folded_values += 1;
        true
    }
}
