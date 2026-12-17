//! Recursive direct-call specialization, active-stack knot-tying,
//! loop-invariant-preserving parameter widening under `D_spec`, clone cap
//! `K_spec` canonical fallback, per-callee fan-out profitability gating,
//! and two-level [`MixResidualCache`] integration.

#![forbid(unsafe_code)]

pub(crate) mod fanout_gate;

use zed_ds::Id;
use zed_span::Span;
use zed_zir::{ApplyTarget, EdgeFact, FuncId, NodeId, RegionId, ValueId};

pub(crate) use self::fanout_gate::{ActiveSpecFrame, SpecFanoutGate, SpecFuncFinish};
use crate::memo::{CacheInsertRequest, MixL1Key};
use crate::mix::engine::{MixEngine, MixRegionWork, MixWorkItem, NODE_ARENA_BYTES};
use crate::mix::local_hash::{extract_pure_const_body, hash_specialized_body, project_spec_params};
use crate::mix::loop_guard::widen_mix_self_varying_loop_args;
use crate::mix::structured_par::spec_signatures_compatible;
use crate::residual_topo::find_region_return_span;
use crate::spec::SpecArg;

impl MixEngine<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "call-site specialization threads frame, node id, target, operands, facts, and span"
    )]
    pub(crate) fn step_apply(
        &mut self,
        rw: &mut MixRegionWork,
        nid: NodeId,
        target: ApplyTarget,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> bool {
        let isolated = self.is_node_security_isolated(nid, old_ins);
        if let ApplyTarget::Direct(callee) = target {
            if !isolated
                && !self.budget.limit_hit
                && self.config.enable_jones_trick
                && let Some(trick) = self.bta.trick_for_consumer(nid).cloned()
                && self.get_const(trick.value).is_none()
                && self
                    .start_apply_trick(rw, nid, callee, old_ins, old_outs, out_facts, span, trick)
            {
                return true;
            }
            if !isolated && !self.budget.limit_hit && self.should_specialize_call(callee, old_ins) {
                return self.specialize_direct_call(rw, callee, old_ins, old_outs, out_facts, span);
            }
            self.emit_base_apply(rw.dst_region, callee, old_ins, old_outs, out_facts, span);
            return false;
        }
        self.emit_plain_apply(rw.dst_region, target, old_ins, old_outs, out_facts, span);
        false
    }

    fn should_specialize_call(&self, callee: FuncId, old_ins: &[ValueId]) -> bool {
        if self.seeds.cryptosafe_funcs.contains(&callee)
            || self.src.cryptosafe_funcs.contains(&callee)
        {
            return false;
        }
        let Some(fsum) = self.bta.func_summary(callee) else {
            return false;
        };
        if !fsum.is_pure_static_callable || fsum.introduces_secret || fsum.introduces_untrusted {
            return false;
        }
        old_ins
            .iter()
            .any(|&v| !self.is_security_isolated(v) && self.get_const(v).is_some())
    }

    fn specialize_direct_call(
        &mut self,
        rw: &mut MixRegionWork,
        callee: FuncId,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> bool {
        let mut raw_args = self.build_call_spec_args(old_ins);
        widen_mix_self_varying_loop_args(self.src, callee, &mut raw_args);
        let mut args = self.apply_recursive_widening(callee, raw_args);
        if args.iter().all(SpecArg::is_dynamic) {
            self.emit_base_apply(rw.dst_region, callee, old_ins, old_outs, out_facts, span);
            return false;
        }
        let mask = self.seeds.spec_masks.get(&callee);
        let def = self.seeds.func_defs.get(&callee).copied();
        let l1_key = MixL1Key::compute(
            callee,
            def,
            mask,
            &args,
            self.l1_context_digest,
            self.config.limits,
            self.interner,
        );
        if self.try_reuse_active_or_cached(
            rw.dst_region,
            l1_key,
            old_ins,
            old_outs,
            out_facts,
            span,
        ) {
            return false;
        }
        if self.clone_counts.get(callee.index()).copied().unwrap_or(0)
            >= self.config.max_spec_clones
        {
            self.emit_base_apply(rw.dst_region, callee, old_ins, old_outs, out_facts, span);
            return false;
        }
        if let Some(m) = mask {
            args = m.project(&args);
        }
        let src_m = self.fanout_gate.source_metrics(self.src, callee);
        let has_cm = old_ins.iter().any(|&v| self.get_const_map_id(v).is_some());
        let always_allowed =
            fanout_gate::is_always_allowed_spec(callee, src_m, &args, self.seeds, has_cm);
        let static_mask = fanout_gate::static_param_mask(&args);
        if self
            .fanout_gate
            .should_skip_prespawn(callee, static_mask, always_allowed)
        {
            self.emit_base_apply(rw.dst_region, callee, old_ins, old_outs, out_facts, span);
            return false;
        }
        self.spawn_specialized_callee(
            rw,
            callee,
            l1_key,
            &args,
            old_ins,
            old_outs,
            out_facts,
            span,
            (static_mask, always_allowed),
        )
    }

    fn try_reuse_active_or_cached(
        &mut self,
        dst_region: RegionId,
        l1_key: MixL1Key,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> bool {
        if let Some(active) = self
            .active_specs
            .iter()
            .find(|f| f.l1_key == l1_key)
            .cloned()
        {
            self.stats.recursive_knots_tied += 1;
            self.emit_projected_call(
                dst_region,
                active.emitted_fid,
                &active.surviving_params,
                old_ins,
                old_outs,
                out_facts,
                span,
            );
            return true;
        }
        if let Some((emitted_fid, surviving, folded)) = self.local_specs.get(&l1_key).cloned() {
            let _ = self.cache.lookup_l1(&l1_key);
            if let Some(cval) = folded {
                if let Some(&o) = old_outs.first() {
                    self.stats.folded_values += 1;
                    self.record_const_val(o, cval);
                }
                return true;
            }
            self.emit_projected_call(
                dst_region,
                emitted_fid,
                &surviving,
                old_ins,
                old_outs,
                out_facts,
                span,
            );
            return true;
        }
        if let Some(hit) = self.cache.lookup_l1(&l1_key)
            && let Some(cval) = hit.folded_const.clone()
        {
            if let Some(&o) = old_outs.first() {
                self.stats.folded_values += 1;
                self.record_const_val(o, cval);
            }
            return true;
        }
        false
    }

    fn build_call_spec_args(&self, old_ins: &[ValueId]) -> Vec<SpecArg> {
        old_ins
            .iter()
            .map(|&v| {
                if !self.is_security_isolated(v)
                    && let Some(c) = self.get_const(v)
                {
                    SpecArg::Const(c.clone())
                } else {
                    SpecArg::Dynamic
                }
            })
            .collect()
    }

    fn apply_recursive_widening(&mut self, callee: FuncId, args: Vec<SpecArg>) -> Vec<SpecArg> {
        let same_callee: Vec<&ActiveSpecFrame> = self
            .active_specs
            .iter()
            .filter(|f| f.callee == callee)
            .collect();
        if same_callee.is_empty()
            || same_callee.iter().any(|f| f.args == args)
            || same_callee.len() < self.config.max_spec_depth
        {
            return args;
        }
        self.stats.widened_calls += 1;
        let first = &same_callee[0].args;
        args.into_iter()
            .enumerate()
            .map(|(i, a)| {
                if first.get(i).is_some_and(|prev| *prev == a) {
                    a
                } else {
                    SpecArg::Dynamic
                }
            })
            .collect()
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "spawning specialized callee threads frame, callee, L1 key, args, ops, facts, span, gate"
    )]
    fn spawn_specialized_callee(
        &mut self,
        rw: &mut MixRegionWork,
        callee: FuncId,
        l1_key: MixL1Key,
        args: &[SpecArg],
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
        gate_info: (u64, bool),
    ) -> bool {
        let Some(fdef) = self.src.funcs.get(callee).copied() else {
            return false;
        };
        let Some(old_body_reg) = self.src.regions.get(fdef.body) else {
            return false;
        };
        let old_params = old_body_reg.params.clone();
        let ret_span = find_region_return_span(self.src, old_body_reg);

        let (specs, surviving_params, param_remap, static_binds) =
            project_spec_params(self.src, &old_params, args);
        let clone_idx = self.clone_counts[callee.index()];
        self.clone_counts[callee.index()] += 1;
        let base_name = self.interner.resolve(fdef.name).unwrap_or("fn").to_owned();
        let spec_name = self
            .interner
            .intern(&format!("{base_name}__mix_{clone_idx}"));
        let _ = self.budget.charge_mem(NODE_ARENA_BYTES.saturating_mul(2));
        let fn_res = self
            .builder
            .begin_function(spec_name, &specs, false, fdef.span);
        let (emitted_fid, emitted_body, new_params) =
            self.latch_zir(fn_res, (FuncId(0), RegionId(0), Vec::new()));
        self.stats.specialized_funcs += 1;

        let caller_region = rw.dst_region;
        let parent = std::mem::replace(rw, MixRegionWork::empty());
        self.stack.push(MixWorkItem::Region(parent));

        let scope_mark = self.undo_mark();
        for (idx, &old_p) in old_params.iter().enumerate() {
            let mapped = param_remap[idx].and_then(|ni| new_params.get(ni as usize).copied());
            self.bind_entry(old_p, mapped, None);
        }
        for (vid, cval) in static_binds {
            self.bind_const(vid, Some(cval));
        }

        self.active_specs.push(ActiveSpecFrame {
            callee,
            l1_key,
            args: args.to_vec(),
            surviving_params: surviving_params.clone(),
            emitted_fid,
        });
        self.stack.push(MixWorkItem::FinishSpecFunc(SpecFuncFinish {
            caller_region,
            callee_old_fid: callee,
            emitted_fid,
            emitted_body,
            l1_key,
            surviving_params,
            old_ins: old_ins.to_vec(),
            old_outs: old_outs.to_vec(),
            out_facts: out_facts.to_vec(),
            span,
            scope_mark,
            static_mask: gate_info.0,
            always_allowed: gate_info.1,
        }));
        let nodes = self.topo_nodes(fdef.body);
        let mut work = MixRegionWork::normal(fdef.body, emitted_body, callee, nodes);
        work.is_fn_root = true;
        work.param_remap = Some(param_remap);
        work.return_span = ret_span;
        self.stack.push(MixWorkItem::Region(work));
        true
    }

    pub(crate) fn finish_spec_func(&mut self, fin: SpecFuncFinish) {
        let _ = self.active_specs.pop();
        self.rewind_to(fin.scope_mark);

        let is_pure = self
            .bta
            .func_summary(fin.callee_old_fid)
            .is_some_and(|s| s.is_pure_static_callable);
        let folded_const = is_pure
            .then(|| extract_pure_const_body(self.builder.module(), fin.emitted_body))
            .flatten();
        if !self.fanout_gate.decide_post_fold(
            self.src,
            self.builder.module(),
            fin.callee_old_fid,
            fin.emitted_body,
            (fin.static_mask, fin.always_allowed),
            folded_const.is_some(),
        ) {
            self.stats.specialized_funcs = self.stats.specialized_funcs.saturating_sub(1);
            self.emit_base_apply(
                fin.caller_region,
                fin.callee_old_fid,
                &fin.old_ins,
                &fin.old_outs,
                &fin.out_facts,
                fin.span,
            );
            return;
        }
        let canon_hash = hash_specialized_body(
            self.builder.module(),
            fin.emitted_fid,
            fin.emitted_body,
            self.bta.digest(),
            &fin.surviving_params,
            self.interner,
        );
        let est_bytes = self
            .builder
            .module()
            .regions
            .get(fin.emitted_body)
            .map_or(1, |r| r.nodes.len().max(1))
            .saturating_mul(NODE_ARENA_BYTES);

        let canonical_target = self
            .local_l2
            .get(&canon_hash)
            .filter(|(fid, sp)| {
                sp.as_slice() == fin.surviving_params.as_slice()
                    && spec_signatures_compatible(self.builder.module(), *fid, fin.emitted_body)
            })
            .map_or(fin.emitted_fid, |&(fid, _)| fid);
        self.local_l2
            .entry(canon_hash)
            .or_insert_with(|| (canonical_target, fin.surviving_params.clone()));

        let _ = self.cache.insert(CacheInsertRequest {
            key: fin.l1_key,
            canonical_hash: canon_hash,
            specialized_func: canonical_target,
            surviving_params: fin.surviving_params.clone(),
            folded_const: folded_const.clone(),
            estimated_bytes: est_bytes,
        });
        self.local_specs.insert(
            fin.l1_key,
            (
                canonical_target,
                fin.surviving_params.clone(),
                folded_const.clone(),
            ),
        );

        if let Some(cval) = folded_const {
            if let Some(&o) = fin.old_outs.first() {
                self.stats.folded_values += 1;
                self.record_const_val(o, cval);
            }
            return;
        }
        self.emit_projected_call(
            fin.caller_region,
            canonical_target,
            &fin.surviving_params,
            &fin.old_ins,
            &fin.old_outs,
            &fin.out_facts,
            fin.span,
        );
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "projected call emission threads region, target, slots, ins, outs, facts, span"
    )]
    fn emit_projected_call(
        &mut self,
        dst_region: RegionId,
        target_fid: FuncId,
        surviving_params: &[usize],
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let mut projected = Vec::with_capacity(surviving_params.len());
        for &idx in surviving_params {
            if let Some(&iv) = old_ins.get(idx) {
                projected.push(self.materialize_val(iv, dst_region, span));
            }
        }
        let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
        let res = self.builder.emit_apply(
            dst_region,
            ApplyTarget::Direct(target_fid),
            &projected,
            out_facts,
            span,
        );
        let (_, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
        self.bind_node_outs(old_outs, &outs);
    }

    fn emit_base_apply(
        &mut self,
        dst_region: RegionId,
        callee: FuncId,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let base = self
            .base_fids
            .get(callee.index())
            .copied()
            .unwrap_or(callee);
        self.emit_plain_apply(
            dst_region,
            ApplyTarget::Direct(base),
            old_ins,
            old_outs,
            out_facts,
            span,
        );
    }

    fn emit_plain_apply(
        &mut self,
        dst_region: RegionId,
        target: ApplyTarget,
        old_ins: &[ValueId],
        old_outs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) {
        let new_ins = self.materialize_vals(old_ins, dst_region, span);
        let _ = self.budget.charge_mem(NODE_ARENA_BYTES);
        let res = self
            .builder
            .emit_apply(dst_region, target, &new_ins, out_facts, span);
        let (_, outs) = self.latch_zir(res, (NodeId(0), Vec::new()));
        self.bind_node_outs(old_outs, &outs);
    }
}
