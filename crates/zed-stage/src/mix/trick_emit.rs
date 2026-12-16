//! Jones's Trick (`design/05-02 §3.5`) finite-domain specialization dispatch
//! emission for [`MixEngine`].
//!
//! Promotes a `Dynamic` value `x` with admitted finite domain `{v_0, ..., v_{k-1}}`
//! into a binary `Gamma(x == v_i)` dispatch chain where arm `i` binds
//! `x := Static(v_i)` and specializes the consumer (`Gamma`, `Apply`, or `Prim`),
//! strictly respecting `StageLimits(W, M)` and `@cryptosafe`/`#untrusted` isolation.

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, IdSpan, NodeId, PrimOp, RegionId, RegionKind, ValueId,
    ZirType,
};

use crate::bta::FiniteDomainTrick;
use crate::mix::engine::{MixEngine, MixRegionWork, MixWorkItem, NODE_ARENA_BYTES};
use crate::mix::structured::{StructuredFinish, static_gamma_branch_index};
use crate::residual::{const_to_edge_fact, folded_const_edge_fact};

/// Consumer operation specialized inside each arm of a Jones's Trick dispatch.
pub(crate) enum TrickTarget {
    Gamma {
        branches: IdSpan,
        old_ins: Vec<ValueId>,
        old_outs: Vec<ValueId>,
        out_facts: Vec<EdgeFact>,
    },
    Apply {
        old_nid: NodeId,
        callee: FuncId,
        old_ins: Vec<ValueId>,
        old_outs: Vec<ValueId>,
        out_facts: Vec<EdgeFact>,
    },
    Prim {
        op: PrimOp,
        old_ins: Vec<ValueId>,
        old_outs: Vec<ValueId>,
        out_facts: Vec<EdgeFact>,
    },
}

/// Iterative arm-specialization payload pushed onto [`MixEngine::stack`].
pub(crate) struct TrickChainState {
    pub(crate) arm_region: RegionId,
    pub(crate) func_id: FuncId,
    pub(crate) promoted_val: ValueId,
    pub(crate) domain_const: ConstVal,
    pub(crate) target: TrickTarget,
    pub(crate) set_region_results: bool,
    pub(crate) span: Span,
}

impl MixEngine<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "Jones's Trick gamma dispatch captures frame, node, branches, operands, facts, span, and trick"
    )]
    pub(crate) fn start_gamma_trick(
        &mut self,
        rw: &mut MixRegionWork,
        _old_nid: NodeId,
        branches: IdSpan,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
        trick: FiniteDomainTrick,
    ) {
        if !self.admit_trick_budget(rw.func_id, &trick) {
            let br_ids = self.src.gamma_branches(branches).unwrap_or(&[]).to_vec();
            self.emit_residual_gamma(
                rw,
                &br_ids,
                old_ins[0],
                &old_ins[1..],
                old_outs,
                out_facts,
                span,
            );
            return;
        }
        let dst_region = rw.dst_region;
        let func_id = rw.func_id;
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        self.stack.push(MixWorkItem::Region(parent));
        self.emit_trick_dispatch(
            dst_region,
            func_id,
            trick,
            old_outs,
            out_facts,
            span,
            || TrickTarget::Gamma {
                branches,
                old_ins: old_ins.to_vec(),
                old_outs: old_outs.to_vec(),
                out_facts: out_facts.to_vec(),
            },
        );
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Jones's Trick apply dispatch captures frame, node, callee, operands, facts, span, and trick"
    )]
    pub(crate) fn start_apply_trick(
        &mut self,
        rw: &mut MixRegionWork,
        old_nid: NodeId,
        callee: FuncId,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
        trick: FiniteDomainTrick,
    ) -> bool {
        if self.is_func_cryptosafe(callee) || !self.admit_trick_budget(rw.func_id, &trick) {
            return false;
        }
        let dst_region = rw.dst_region;
        let func_id = rw.func_id;
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        self.stack.push(MixWorkItem::Region(parent));
        self.emit_trick_dispatch(
            dst_region,
            func_id,
            trick,
            old_outs,
            out_facts,
            span,
            || TrickTarget::Apply {
                old_nid,
                callee,
                old_ins: old_ins.to_vec(),
                old_outs: old_outs.to_vec(),
                out_facts: out_facts.to_vec(),
            },
        );
        true
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Jones's Trick prim dispatch captures frame, node, op, operands, facts, span, and trick"
    )]
    pub(crate) fn start_prim_trick(
        &mut self,
        rw: &mut MixRegionWork,
        _old_nid: NodeId,
        op: PrimOp,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
        trick: FiniteDomainTrick,
    ) -> bool {
        if !self.admit_trick_budget(rw.func_id, &trick) {
            return false;
        }
        let dst_region = rw.dst_region;
        let func_id = rw.func_id;
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        self.stack.push(MixWorkItem::Region(parent));
        self.emit_trick_dispatch(
            dst_region,
            func_id,
            trick,
            old_outs,
            out_facts,
            span,
            || TrickTarget::Prim {
                op,
                old_ins: old_ins.to_vec(),
                old_outs: old_outs.to_vec(),
                out_facts: out_facts.to_vec(),
            },
        );
        true
    }

    fn is_func_cryptosafe(&self, fid: FuncId) -> bool {
        self.seeds.cryptosafe_funcs.contains(&fid) || self.src.is_cryptosafe_func(fid)
    }

    fn admit_trick_budget(&mut self, func_id: FuncId, trick: &FiniteDomainTrick) -> bool {
        if trick.domain_values.is_empty()
            || self.is_func_cryptosafe(func_id)
            || self.is_security_isolated(trick.value)
        {
            return false;
        }
        if !self.budget.charge_work(trick.estimated_work) {
            return false;
        }
        if !self.budget.charge_mem(trick.estimated_bytes) {
            return false;
        }
        self.stats.tricks_applied += 1;
        true
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "trick dispatch builder threads target region, func, trick metadata, outputs, facts, span, and factory"
    )]
    fn emit_trick_dispatch(
        &mut self,
        dst_region: RegionId,
        func_id: FuncId,
        trick: FiniteDomainTrick,
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
        make_target: impl Fn() -> TrickTarget,
    ) {
        if trick.domain_values.len() == 1 {
            let val = trick.domain_values[0].clone();
            self.stack.push(MixWorkItem::Trick(TrickChainState {
                arm_region: dst_region,
                func_id,
                promoted_val: trick.value,
                domain_const: val,
                target: make_target(),
                set_region_results: false,
                span,
            }));
            return;
        }
        let scrut_ssa = self.materialize_val(trick.value, dst_region, span);
        let mut arm_tasks: Vec<(RegionId, ConstVal)> =
            Vec::with_capacity(trick.domain_values.len());
        let mut cur_region = dst_region;
        let last_idx = trick.domain_values.len() - 1;

        for (idx, val) in trick.domain_values.iter().enumerate() {
            if idx == last_idx {
                arm_tasks.push((cur_region, val.clone()));
                break;
            }
            let cond = self.emit_domain_eq_test(cur_region, scrut_ssa, val, span);
            let rf = self.builder.create_region(RegionKind::GammaBranch, &[]);
            let (false_br, _) = self.latch_zir(rf, (RegionId(0), Vec::new()));
            let rt = self.builder.create_region(RegionKind::GammaBranch, &[]);
            let (true_br, _) = self.latch_zir(rt, (RegionId(0), Vec::new()));
            let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
            let rg = self.builder.emit_gamma(
                cur_region,
                cond,
                &[],
                &[false_br, true_br],
                out_facts,
                span,
            );
            let (_, gamma_outs) = self.latch_zir(rg, (NodeId(0), Vec::new()));
            if idx == 0 {
                self.bind_node_outs(old_outs, &gamma_outs);
            } else {
                let sr = self.builder.set_region_results(cur_region, &gamma_outs);
                self.latch_zir(sr, ());
            }
            arm_tasks.push((true_br, val.clone()));
            cur_region = false_br;
        }

        for (arm_region, val) in arm_tasks.into_iter().rev() {
            self.stack.push(MixWorkItem::Trick(TrickChainState {
                arm_region,
                func_id,
                promoted_val: trick.value,
                domain_const: val,
                target: make_target(),
                set_region_results: true,
                span,
            }));
        }
    }

    fn emit_domain_eq_test(
        &mut self,
        region: RegionId,
        scrut: ValueId,
        val: &ConstVal,
        span: Span,
    ) -> ValueId {
        let bool_fact = EdgeFact::typed(ZirType::Bool);
        if let ConstVal::Atom(sym) = val {
            let r = self
                .builder
                .emit_prim(region, PrimOp::AtomIs(*sym), &[scrut], bool_fact, span);
            let (_, out) = self.latch_zir(r, (NodeId(0), ValueId(0)));
            return out;
        }
        let c_fact = const_to_edge_fact(val);
        let rc = self.builder.emit_const(region, val.clone(), c_fact, span);
        let (_, c_val) = self.latch_zir(rc, (NodeId(0), ValueId(0)));
        let req = self
            .builder
            .emit_prim(region, PrimOp::Eq, &[scrut, c_val], bool_fact, span);
        let (_, eq_out) = self.latch_zir(req, (NodeId(0), ValueId(0)));
        eq_out
    }

    pub(crate) fn step_trick_chain(&mut self, st: TrickChainState) {
        let mark = self.undo_mark();
        self.bind_const(st.promoted_val, Some(st.domain_const));
        if st.set_region_results {
            self.stack.push(MixWorkItem::RewindScope(mark));
        }
        match st.target {
            TrickTarget::Gamma {
                branches,
                old_ins,
                old_outs,
                out_facts,
            } => self.step_trick_gamma_arm(
                st.arm_region,
                st.func_id,
                branches,
                &old_ins,
                &old_outs,
                &out_facts,
                st.set_region_results,
                st.span,
            ),
            TrickTarget::Apply {
                old_nid,
                callee,
                old_ins,
                old_outs,
                out_facts,
            } => {
                if st.set_region_results {
                    self.stack
                        .push(MixWorkItem::Finish(StructuredFinish::FinishRegionOuts {
                            dst_region: st.arm_region,
                            old_outs: old_outs.clone(),
                            span: st.span,
                        }));
                }
                let mut arm_rw =
                    MixRegionWork::normal(st.arm_region, st.arm_region, st.func_id, Vec::new());
                arm_rw.spliced = true;
                let _ = self.step_apply(
                    &mut arm_rw,
                    old_nid,
                    ApplyTarget::Direct(callee),
                    &old_ins,
                    &old_outs,
                    &out_facts,
                    st.span,
                );
            }
            TrickTarget::Prim {
                op,
                old_ins,
                old_outs,
                out_facts,
            } => {
                self.emit_trick_prim_arm(
                    st.arm_region,
                    op,
                    &old_ins,
                    &old_outs,
                    &out_facts,
                    st.set_region_results,
                    st.span,
                );
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "gamma trick arm splices or residualizes one finite-domain dispatch branch"
    )]
    fn step_trick_gamma_arm(
        &mut self,
        arm_region: RegionId,
        func_id: FuncId,
        branches: IdSpan,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        set_region_results: bool,
        span: Span,
    ) {
        if set_region_results {
            self.stack
                .push(MixWorkItem::Finish(StructuredFinish::FinishRegionOuts {
                    dst_region: arm_region,
                    old_outs: old_outs.to_vec(),
                    span,
                }));
        }
        let br_ids = self.src.gamma_branches(branches).unwrap_or(&[]).to_vec();
        let mut arm_rw = MixRegionWork::normal(arm_region, arm_region, func_id, Vec::new());
        arm_rw.spliced = true;
        if let Some(sel) = self.get_const(old_ins[0]).cloned()
            && let Some(taken) = static_gamma_branch_index(&sel, br_ids.len())
        {
            self.splice_gamma_arm(&mut arm_rw, &br_ids, taken, &old_ins[1..], old_outs, span);
        } else {
            self.emit_residual_gamma(
                &mut arm_rw,
                &br_ids,
                old_ins[0],
                &old_ins[1..],
                old_outs,
                out_facts,
                span,
            );
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "prim trick arm evaluates or residualizes the promoted prim inside one dispatch branch"
    )]
    fn emit_trick_prim_arm(
        &mut self,
        arm_region: RegionId,
        op: PrimOp,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        set_region_results: bool,
        span: Span,
    ) {
        let mut cvals = Vec::with_capacity(old_ins.len());
        let mut all_const = true;
        for &v in old_ins {
            if let Some(c) = self.get_const(v).cloned() {
                cvals.push(c);
            } else {
                all_const = false;
                break;
            }
        }
        let mut out_val = None;
        if all_const
            && let crate::mix::eval_kernel::KernelPrimOutcome::Evaluated { value, work, bytes } =
                crate::mix::eval_kernel::eval_static_prim_via_kernel(
                    op,
                    &cvals,
                    self.interner,
                    self.budget.remaining_work(),
                    self.budget.remaining_mem(),
                )
        {
            let _ = self.budget.charge_work(work);
            let _ = self.budget.charge_mem(bytes);
            if !self.budget.limit_hit {
                self.stats.folded_values += 1;
                if set_region_results {
                    let fact = folded_const_edge_fact(&value, self.src.edge_fact(old_outs[0]));
                    let rc = self.builder.emit_const(arm_region, value, fact, span);
                    let (_, nv) = self.latch_zir(rc, (NodeId(0), ValueId(0)));
                    out_val = Some(nv);
                } else {
                    self.record_const_val(old_outs[0], value);
                    return;
                }
            }
        }
        let final_out = out_val.unwrap_or_else(|| {
            let new_ins = self.materialize_vals(old_ins, arm_region, span);
            let rp = self
                .builder
                .emit_prim(arm_region, op, &new_ins, out_facts[0].clone(), span);
            let (_, nv) = self.latch_zir(rp, (NodeId(0), ValueId(0)));
            nv
        });
        if set_region_results {
            let sr = self.builder.set_region_results(arm_region, &[final_out]);
            self.latch_zir(sr, ());
        } else {
            self.bind_entry(old_outs[0], Some(final_out), None);
        }
    }
}
