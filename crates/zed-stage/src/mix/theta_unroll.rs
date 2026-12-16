//! Strictly iterative static `Theta` loop unrolling (enabling 1st Futamura
//! projection eliminating interpreter dispatch loops) and clean tail-fallback
//! residualization under `StageLimits(W, M)`.

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, FuncId, NodeId, RegionId, RegionKind, ValueId};

use crate::mix::engine::{MixEngine, MixRegionWork, MixWorkItem};
use crate::mix::structured::{GammaFinish, StructuredFinish, ThetaFinish};
use crate::residual::const_to_edge_fact;
use crate::residual_topo::param_specs_for;

pub(crate) struct ThetaUnrollState {
    pub(crate) dst_region: RegionId,
    pub(crate) func_id: FuncId,
    pub(crate) body: RegionId,
    pub(crate) old_outs: Vec<ValueId>,
    pub(crate) out_facts: Vec<EdgeFact>,
    pub(crate) span: Span,
    pub(crate) iter_mark: usize,
}

impl MixEngine<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "theta rewrite threads frame, node id, body, carried inputs, outs, facts, and span"
    )]
    pub(crate) fn step_theta(
        &mut self,
        rw: &mut MixRegionWork,
        nid: NodeId,
        body: RegionId,
        old_carried: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let can_unroll = self.config.enable_theta_unroll
            && !self.budget.limit_hit
            && !self.is_node_security_isolated(nid, old_carried)
            && !self.seeds.cryptosafe_funcs.contains(&rw.func_id)
            && !self.src.cryptosafe_funcs.contains(&rw.func_id)
            && self.bta.node_bta(nid).is_some_and(|nb| nb.is_pure)
            && old_carried.iter().any(|&v| self.get_const(v).is_some())
            && self.src.regions.get(body).is_some_and(|r| {
                r.params.len() == old_carried.len() && r.results.len() == 1 + old_carried.len()
            });
        if can_unroll {
            self.start_theta_unroll(rw, body, old_carried, old_outs, out_facts, span);
            return;
        }
        let new_carried = self.materialize_vals(old_carried, rw.dst_region, span);
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        let dst_region = parent.dst_region;
        let func_id = parent.func_id;
        self.stack.push(MixWorkItem::Region(parent));
        self.push_residual_theta(
            dst_region,
            func_id,
            body,
            new_carried,
            old_outs,
            out_facts,
            span,
        );
    }

    fn start_theta_unroll(
        &mut self,
        rw: &mut MixRegionWork,
        body: RegionId,
        old_carried: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let dst_region = rw.dst_region;
        let func_id = rw.func_id;
        let mut init_vals = Vec::with_capacity(old_carried.len());
        let mut init_consts = Vec::with_capacity(old_carried.len());
        for &ov in old_carried {
            let c = (!self.is_security_isolated(ov))
                .then(|| self.get_const(ov).cloned())
                .flatten();
            let v = if c.is_some() {
                None
            } else {
                Some(self.materialize_val(ov, dst_region, span))
            };
            init_vals.push(v);
            init_consts.push(c);
        }
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        self.stack.push(MixWorkItem::Region(parent));
        self.push_theta_unroll_iter(
            dst_region,
            func_id,
            body,
            init_vals,
            init_consts,
            old_outs.to_vec(),
            out_facts.to_vec(),
            span,
        );
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "theta unroll iteration binds carried vals/consts and pushes spliced body plus continuation"
    )]
    fn push_theta_unroll_iter(
        &mut self,
        dst_region: RegionId,
        func_id: FuncId,
        body: RegionId,
        carried_vals: Vec<Option<ValueId>>,
        carried_consts: Vec<Option<ConstVal>>,
        old_outs: Vec<ValueId>,
        out_facts: Vec<EdgeFact>,
        span: Span,
    ) {
        let iter_mark = self.undo_mark();
        let params = self
            .src
            .regions
            .get(body)
            .map(|r| r.params.clone())
            .unwrap_or_default();
        for ((&pvid, &v), c) in params.iter().zip(carried_vals.iter()).zip(carried_consts) {
            self.bind_entry(pvid, v, c);
        }
        self.stack
            .push(MixWorkItem::Finish(StructuredFinish::ThetaUnroll(
                ThetaUnrollState {
                    dst_region,
                    func_id,
                    body,
                    old_outs,
                    out_facts,
                    span,
                    iter_mark,
                },
            )));
        let nodes = self.topo_nodes(body);
        self.stack.push(MixWorkItem::Region(MixRegionWork {
            src_region: body,
            dst_region,
            func_id,
            nodes,
            cursor: 0,
            spliced: true,
            spliced_params: carried_vals,
            splice_outputs: None,
            is_fn_root: false,
            param_remap: None,
            return_span: None,
            pure_cse: zed_hash::FastHashMap::default(),
        }));
    }

    pub(crate) fn finish_theta_unroll(&mut self, st: ThetaUnrollState) {
        let Some((cont_vid, cont_const, cont_ssa, next_vals, next_consts)) =
            self.snapshot_theta_iter_exit(&st)
        else {
            self.rewind_to(st.iter_mark);
            return;
        };
        self.rewind_to(st.iter_mark);

        match cont_const {
            Some(ConstVal::Bool(false)) => {
                self.stats.loops_unrolled += 1;
                for ((&oo, v), c) in st.old_outs.iter().zip(next_vals).zip(next_consts) {
                    if let Some(cv) = c {
                        self.record_const_val(oo, cv);
                    } else {
                        self.bind_entry(oo, v, None);
                    }
                }
            }
            Some(ConstVal::Bool(true)) if !self.budget.limit_hit && self.budget.charge_work(1) => {
                self.push_theta_unroll_iter(
                    st.dst_region,
                    st.func_id,
                    st.body,
                    next_vals,
                    next_consts,
                    st.old_outs,
                    st.out_facts,
                    st.span,
                );
            }
            Some(ConstVal::Bool(true)) => {
                let mat =
                    self.materialize_carried_vec(st.dst_region, &next_vals, &next_consts, st.span);
                self.push_residual_theta(
                    st.dst_region,
                    st.func_id,
                    st.body,
                    mat,
                    &st.old_outs,
                    &st.out_facts,
                    st.span,
                );
            }
            _ => {
                let mat =
                    self.materialize_carried_vec(st.dst_region, &next_vals, &next_consts, st.span);
                let pred = match cont_ssa {
                    Some(p) => p,
                    None => self.materialize_val(cont_vid, st.dst_region, st.span),
                };
                self.emit_theta_tail_fallback(st, pred, mat);
            }
        }
    }

    #[expect(
        clippy::type_complexity,
        reason = "theta iteration snapshot returns continue value, optional const/SSA, and carried value/const vectors"
    )]
    fn snapshot_theta_iter_exit(
        &mut self,
        st: &ThetaUnrollState,
    ) -> Option<(
        ValueId,
        Option<ConstVal>,
        Option<ValueId>,
        Vec<Option<ValueId>>,
        Vec<Option<ConstVal>>,
    )> {
        let results = self.src.regions.get(st.body)?.results.clone();
        let (&cont_vid, next_vids) = results.split_first()?;
        let cont_const = (!self.is_security_isolated(cont_vid))
            .then(|| self.get_const(cont_vid).cloned())
            .flatten();
        let cont_ssa = (!matches!(cont_const, Some(ConstVal::Bool(_))))
            .then(|| self.materialize_val(cont_vid, st.dst_region, st.span));
        let mut next_vals = Vec::with_capacity(next_vids.len());
        let mut next_consts = Vec::with_capacity(next_vids.len());
        for &nv in next_vids {
            let c = (!self.is_security_isolated(nv))
                .then(|| self.get_const(nv).cloned())
                .flatten();
            let v = if c.is_some() {
                None
            } else {
                Some(self.materialize_val(nv, st.dst_region, st.span))
            };
            next_vals.push(v);
            next_consts.push(c);
        }
        Some((cont_vid, cont_const, cont_ssa, next_vals, next_consts))
    }

    fn materialize_carried_vec(
        &mut self,
        dst_region: RegionId,
        vals: &[Option<ValueId>],
        consts: &[Option<ConstVal>],
        span: Span,
    ) -> Vec<ValueId> {
        let mut out = Vec::with_capacity(vals.len());
        for (v_opt, c_opt) in vals.iter().zip(consts.iter()) {
            if let Some(c) = c_opt {
                let fact = const_to_edge_fact(c);
                let res = self.builder.emit_const(dst_region, c.clone(), fact, span);
                let (_, nv) = self.latch_zir(res, (NodeId(0), ValueId(0)));
                out.push(nv);
            } else {
                out.push(v_opt.unwrap_or(ValueId(0)));
            }
        }
        out
    }

    fn emit_theta_tail_fallback(
        &mut self,
        st: ThetaUnrollState,
        pred: ValueId,
        next_carried: Vec<ValueId>,
    ) {
        let specs = self
            .src
            .regions
            .get(st.body)
            .map(|r| param_specs_for(self.src, &r.params))
            .unwrap_or_default();
        let res_f = self.builder.create_region(RegionKind::GammaBranch, &specs);
        let (false_br, false_params) = self.latch_zir(res_f, (RegionId(0), Vec::new()));
        let mut false_outs = Vec::with_capacity(false_params.len());
        for (i, sp) in specs.iter().enumerate() {
            let idx = u32::try_from(i).unwrap_or(u32::MAX);
            let lr = self
                .builder
                .emit_load_param(false_br, idx, sp.fact.clone(), st.span);
            let (_, lv) = self.latch_zir(lr, (NodeId(0), ValueId(0)));
            false_outs.push(lv);
        }
        let srf = self.builder.set_region_results(false_br, &false_outs);
        self.latch_zir(srf, ());

        let res_t = self.builder.create_region(RegionKind::GammaBranch, &specs);
        let (true_br, true_params) = self.latch_zir(res_t, (RegionId(0), Vec::new()));
        let mut true_carried = Vec::with_capacity(true_params.len());
        for (i, sp) in specs.iter().enumerate() {
            let idx = u32::try_from(i).unwrap_or(u32::MAX);
            let lr = self
                .builder
                .emit_load_param(true_br, idx, sp.fact.clone(), st.span);
            let (_, lv) = self.latch_zir(lr, (NodeId(0), ValueId(0)));
            true_carried.push(lv);
        }
        self.stack
            .push(MixWorkItem::Finish(StructuredFinish::Gamma(GammaFinish {
                dst_region: st.dst_region,
                new_pred: pred,
                new_fwd: next_carried,
                new_branches: vec![false_br, true_br],
                old_outs: st.old_outs.clone(),
                out_facts: st.out_facts.clone(),
                span: st.span,
            })));
        let mark = self.undo_mark();
        self.stack.push(MixWorkItem::RewindScope(mark));
        self.stack
            .push(MixWorkItem::Finish(StructuredFinish::FinishRegionOuts {
                dst_region: true_br,
                old_outs: st.old_outs.clone(),
                span: st.span,
            }));
        self.push_residual_theta(
            true_br,
            st.func_id,
            st.body,
            true_carried,
            &st.old_outs,
            &st.out_facts,
            st.span,
        );
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "residual theta emission threads dst region, func, body, carried args, outs, facts, and span"
    )]
    pub(crate) fn push_residual_theta(
        &mut self,
        dst_region: RegionId,
        func_id: FuncId,
        body: RegionId,
        new_carried: Vec<ValueId>,
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let new_body = self.create_mapped_region(RegionKind::ThetaBody, body, &[], false);
        self.stack
            .push(MixWorkItem::Finish(StructuredFinish::Theta(ThetaFinish {
                dst_region,
                new_body,
                new_carried,
                old_outs: old_outs.to_vec(),
                out_facts: out_facts.to_vec(),
                span,
            })));
        let nodes = self.topo_nodes(body);
        self.stack.push(MixWorkItem::Region(MixRegionWork::normal(
            body, new_body, func_id, nodes,
        )));
    }
}
